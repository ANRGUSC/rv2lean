"""Regenerate the TS-D local OFF command image from the pinned ELF/app pair.

By default verify both tables and print a JSON report. With --emit-lean,
write the reconstructed command table to standard output. Only --compare-build
allows a different pair with matching windows and literals. The kernel checks the checkpoint equalities separately.
"""
import argparse
from io import BytesIO
import json
from pathlib import Path

from elftools.common.exceptions import ELFError
from elftools.elf.elffile import ELFFile
from firmware import Symbols, require
from firmware_preflight import digest, preflight
from firmware_tasmota import (APP_SHA256, ELF_SHA256, IMAGE as RELAY, ROOT,
                              check as check_relay, packets)
from idf import inspect

IMAGE = ROOT / "benchmarks/firmware-c3/TasmotaOffImage.lean"
DRIVER_IMAGE = ROOT / "benchmarks/firmware-c3/TasmotaOffDriverImage.lean"
# DecodeCommand's epilogue and dispatch are already in TasmotaImage.
RANGES = {
    "_Z8XdrvCallj": [(0x4207ae66, 0x4207af08)],
    "_Z12XdrvXsnsCallj": [(0x4200df72, 0x4200df8e)],
    "_Z23_SendDeviceGroupMessagei19DevGroupMessageTypez": [(0x420106a2, 0x4201073a)],
    "_Z24DomoticzUpdatePowerStateh": [(0x42029f6a, 0x42029f98)],
    "_Z13SetPulseTimerjj": [(0x4200e348, 0x4200e392)],
    "_Z14ExecuteCommandPKcj": [(0x42006ef0, 0x42006ff0)],
    "_Z14CommandHandlerPcS_j": [(0x42006ad2, 0x42006ef0)],
    "_Z13DecodeCommandPKcPKPFvvEPKh": [(0x42001456, 0x420014c6), (0x420014de, 0x420014fc)],
    "_Z14GetTextIndexedPcjjPKc": [(0x420013ac, 0x420013ee)],
    "_Z14GetCommandCodePcjPKcS1_": [(0x420013ee, 0x42001456)],
    "_Z14GetStateNumberPKc": [(0x42001532, 0x42001566)],
    "isspace": [(0x42152c38, 0x42152c4a)],
    "isalpha": [(0x42152c2a, 0x42152c38)],
    "toupper": [(0x42152c5a, 0x42152c68)],
    "strcasecmp": [(0x4214d1d2, 0x4214d208)],
    "atoi": [(0x4214d09a, 0x4214d0a2)],
    "strtol": [(0x4214f59a, 0x4214f69a)],
    "memcpy": [(0x4038ab20, 0x4038abf2)],
    "strcmp": [(0x4038ae6a, 0x4038af80)],
    "strncmp": [(0x4038afdc, 0x4038b04e)],
}
# Addresses at which the replay calls a model. ROM symbols are absolute.
CALLS = {
    "_Z8XsnsCallj": 0x4207af08,
    "strlen": 0x40000374, "strrchr": 0x40000408, "strstr": 0x40000378,
    "strlcpy": 0x400003f0, "memset": 0x40000354,
    "_Z12SettingsTextj": 0x4200068a, "_Z18GetFallbackTopic_PPcPKc": 0x4201110e,
    "_Z10Response_PPKcz": 0x4200172a, "malloc": 0x4038aaa2, "free": 0x4038aaaa,
    "_Z16EscapeJSONStringPKc": 0x420ad076, "snprintf": 0x4214f478,
    "_ZN6String10invalidateEv": 0x420b654a, "_Z6AddLogjPKcz": 0x42002040,
    "millis": 0x420b7ef6, "_Z12ResponseDatav": 0x4200167a,
    "_Z14ResponseLengthv": 0x4200169a,
}
DROM = {
    0x3c177010: bytes.fromhex(
        "58fa01427a0b0242a00f02421a700242deb602423ac60242acb0024248a50242"
        "52f9024218370342a60e034272680342864e0342a42f0342c6310342745e0342"
        "2c79034250b90342c0e00342a2d10342948103429ab2034244870342ec500442"
        "debf0442440a0542840e0542bacd044212170542aa1e05428423054228dd0442"
        "ace00442e26705422080054208a405429e860542c4c1054236c80542d0a90542"
        "1e6e0342"
    ),
    0x3c170158: b"OFF|", 0x3c1701f4: b"\x00",
    0x3c170598: b"|WifiNoSleep|Upgrade|Upload|OtaUrl|SerialLog|Restart|Backlog|Delay|Power|",
    0x3c170a10: b"\x01\x7f", 0x3c1e79c0: bytes(4), 0x3c1e80b8: b"_1\0\0",
    0x3c1e80ac: b"SERIALSEND\0", 0x3c1ffdb0: b"?\x00\x00\x00",
}


def literals(regions):
    for addr, data in DROM.items():
        matches = [buf[addr-base:addr-base+len(data)] for base, size, writable, buf in regions
                   if not writable and base <= addr and addr + len(data) <= base + size]
        require(matches == [data], f"OFF literal mismatch at {addr:#x}")


DRIVER_IDS = (1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 16, 17, 20, 21, 24, 26, 27, 29,
              34, 35, 38, 50, 52, 59, 60, 62, 63, 66, 67, 68, 71, 73, 75, 82, 86, 87, 88, 91, 121)

SENSOR_IDS = (1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 26, 31, 34,
              37, 39, 40, 42, 43, 45, 51, 52, 55, 56, 58, 59, 64, 66, 67, 74, 85, 92, 95, 98, 103,
              105, 109, 119, 127)

# Extended TS-D windows for compiled driver/sensor scans (all 41 Xdrv + all 48 Xsns),
# Athom V3 GPIO provisioning (TemplateGpios + GpioInit), GPIO hardware boundary
# (digitalWrite -> perimanGetPinBus -> gpio_set_level), Power0/SetAllPower, ShowSource,
# and override contrast paths (PowerLock, POWER_ALL_ALWAYS_ON). Disjoint from
# TasmotaImage and TasmotaOffImage.
DRIVER_RANGES = {
    "_Z10I2cEnabledj": [(0x4207a6f6, 0x4207a736)],
    "_Z10ShowSourcej.part.0": [(0x4207b252, 0x4207b288)],
    "_Z11SetAllPowerjj": [(0x4200ec00, 0x4200ecae)],
    "_Z11XsnsEnabledjj": [(0x4207a5f8, 0x4207a63c)],
    "_Z12ResponseDatav": [(0x4200167a, 0x4200169a)],
    "_Z13TemplateGpiosP4MYIO": [(0x420019ac, 0x420019e2), (0x420019ea, 0x42001a0e)],
    "_Z14ResponseLengthv": [(0x4200169a, 0x420016a6)],
    "_Z14SetDevicePowerjj": [(0x4200e79e, 0x4200e7b2)],
    "_Z19ExecuteCommandPowerjjj": [(0x4200fd66, 0x4200fd76)],
    "_Z24MqttPublishAllPowerStatev": [(0x4201d35a, 0x4201d38a)],
    "_Z5setupv": [
        (0x42005ad0, 0x42005b0e), (0x42005b12, 0x42005b6e), (0x42005b7c, 0x42005b86),
        (0x42006008, 0x4200600c), (0x42006012, 0x4200601a), (0x42006034, 0x42006046),
        (0x4200605e, 0x42006068), (0x42006076, 0x42006082), (0x42006094, 0x420060a6),
        (0x420060bc, 0x420060c6), (0x420060d4, 0x420060e2), (0x420060fc, 0x42006108),
        (0x42006120, 0x4200612c), (0x42006144, 0x4200616a), (0x42006182, 0x4200618e),
        (0x420061ac, 0x420061b6), (0x420061c8, 0x420061e6), (0x420061f4, 0x420061fe),
        (0x42006210, 0x4200621a), (0x42006224, 0x42006230),
    ],
    "_Z6Xdrv01j": [(0x4201fa58, 0x4201fa9e), (0x4201faac, 0x4201faf4)],
    "_Z6Xdrv02j": [(0x42020b7a, 0x42020b92), (0x42020bb4, 0x42020bc0)],
    "_Z6Xdrv03j": [(0x42020fa0, 0x42020fae), (0x42020fc6, 0x42020fd0), (0x42021068, 0x42021082), (0x420210c2, 0x420210ea)],
    "_Z6Xdrv04j": [(0x4202701a, 0x42027034), (0x420270de, 0x420270e8), (0x4202718a, 0x42027190), (0x420271ba, 0x420271be)],
    "_Z6Xdrv05j": [(0x4202b6de, 0x4202b70a), (0x4202bd78, 0x4202bd82)],
    "_Z6Xdrv07j": [(0x4202c63a, 0x4202c64c), (0x4202c65a, 0x4202c65e), (0x4202c728, 0x4202c732), (0x4202c9ec, 0x4202c9f8)],
    "_Z6Xdrv08j": [(0x4202b0ac, 0x4202b0bc), (0x4202b0d4, 0x4202b0e0), (0x4202b182, 0x4202b18c)],
    "_Z6Xdrv09j": [(0x4202a548, 0x4202a590)],
    "_Z6Xdrv10j": [(0x4202f952, 0x4202f97a), (0x4202f992, 0x4202f9b6), (0x4202fa6e, 0x4202fa88), (0x4202fc10, 0x4202fc24)],
    "_Z6Xdrv11j": [(0x42033718, 0x4203374e), (0x4203375c, 0x4203378c), (0x42033840, 0x4203384c), (0x420338a0, 0x420338a8)],
    "_Z6Xdrv12j": [(0x42030ea6, 0x42030ebe), (0x42030ed8, 0x42030ee4)],
    "_Z6Xdrv14j": [(0x42036872, 0x4203688a), (0x420368a0, 0x420368ac), (0x420368b4, 0x420368b8)],
    "_Z6Xdrv16j": [(0x42034e86, 0x42034eac), (0x42034f9a, 0x42034fbe), (0x42034fd0, 0x42034fe0), (0x42035004, 0x42035008)],
    "_Z6Xdrv17j": [(0x42032fa4, 0x42032fd0), (0x420331bc, 0x420331c6)],
    "_Z6Xdrv20j": [(0x420331c6, 0x420331e8), (0x42033246, 0x4203324a)],
    "_Z6Xdrv21j": [(0x42035e74, 0x42035ea4), (0x42035ec0, 0x42035ecc)],
    "_Z6Xdrv24j": [(0x4203792c, 0x42037944), (0x4203795c, 0x42037964), (0x42037974, 0x42037978)],
    "_Z6Xdrv26j": [(0x4203b950, 0x4203b966), (0x4203b974, 0x4203b98c)],
    "_Z6Xdrv27j": [(0x4203e0c0, 0x4203e0d4), (0x4203e724, 0x4203e728)],
    "_Z6Xdrv29j": [(0x4203d1a2, 0x4203d1b6), (0x4203d1c2, 0x4203d1de)],
    "_Z6Xdrv34j": [(0x42038194, 0x420381a8), (0x420381d8, 0x420381e4)],
    "_Z6Xdrv35j": [(0x4203b29a, 0x4203b2b8), (0x4203b2de, 0x4203b2e2), (0x4203b58c, 0x4203b596)],
    "_Z6Xdrv38j": [(0x42038744, 0x42038772)],
    "_Z6Xdrv50j": [(0x420450ec, 0x4204512e), (0x42045144, 0x42045150)],
    "_Z6Xdrv52j": [(0x4204bfde, 0x4204bff2), (0x4204c024, 0x4204c02c), (0x4204c03e, 0x4204c042)],
    "_Z6Xdrv59j": [(0x42050a44, 0x42050a54), (0x42050ade, 0x42050af4), (0x42050b0c, 0x42050b22)],
    "_Z6Xdrv60j": [(0x42050e84, 0x42050e94), (0x42050ea0, 0x42050eac), (0x42050fae, 0x42050fba)],
    "_Z6Xdrv62j": [(0x4204cdba, 0x4204cdd0)],
    "_Z6Xdrv63j": [(0x42051712, 0x42051722), (0x4205172e, 0x4205173a), (0x420517a6, 0x420517b6)],
    "_Z6Xdrv66j": [(0x42051eaa, 0x42051eb8), (0x42051ec4, 0x42051ece), (0x42051fb0, 0x42051fc2)],
    "_Z6Xdrv67j": [(0x42052384, 0x420523b6), (0x42052426, 0x42052434)],
    "_Z6Xdrv68j": [(0x4204dd28, 0x4204dd40), (0x4204e0a8, 0x4204e0ac)],
    "_Z6Xdrv71j": [(0x4204e0ac, 0x4204e0be), (0x4204e0cc, 0x4204e0d8), (0x4204e16e, 0x4204e178)],
    "_Z6Xdrv73j": [(0x420567e2, 0x420567f2), (0x4205680c, 0x42056818), (0x42056c56, 0x42056c62)],
    "_Z6Xdrv75j": [(0x42058020, 0x42058032), (0x42058034, 0x4205804e), (0x42058052, 0x42058058)],
    "_Z6Xdrv82j": [(0x4205a408, 0x4205a41c), (0x4205a428, 0x4205a43e)],
    "_Z6Xdrv86j": [(0x4205869e, 0x420586ae), (0x42058718, 0x42058724), (0x420588aa, 0x420588b6)],
    "_Z6Xdrv87j": [(0x4205c1c4, 0x4205c1d4), (0x4205c306, 0x4205c312), (0x4205c31c, 0x4205c32c)],
    "_Z6Xdrv88j": [(0x4205c836, 0x4205c846), (0x4205c93e, 0x4205c950), (0x4205c966, 0x4205c970)],
    "_Z6Xdrv91j": [(0x4205a9d0, 0x4205a9e4), (0x4205aa40, 0x4205aa4c), (0x4205ac26, 0x4205ac2e)],
    "_Z6Xsns01j": [(0x42068402, 0x4206841a), (0x42068436, 0x42068440), (0x4206850c, 0x4206851a)],
    "_Z6Xsns02j": [(0x42069308, 0x42069320), (0x42069336, 0x42069340), (0x42069410, 0x42069414), (0x4206951a, 0x42069526)],
    "_Z6Xsns03j": [(0x42022b80, 0x42022bb6), (0x42022bc8, 0x42022bfa)],
    "_Z6Xsns05j": [(0x420643d8, 0x420643f2), (0x42064408, 0x42064414)],
    "_Z6Xsns06j": [(0x42067090, 0x4206709e), (0x420670ba, 0x420670c6)],
    "_Z6Xsns07j": [(0x4206758e, 0x420675a0), (0x42067614, 0x4206761e)],
    "_Z6Xsns08j": [(0x420655ee, 0x42065604), (0x42065756, 0x42065762)],
    "_Z6Xsns09j": [(0x4206ce32, 0x4206ce46), (0x4206cede, 0x4206ceea)],
    "_Z6Xsns10j": [(0x4206acf6, 0x4206ad0a), (0x4206ad2c, 0x4206ad30), (0x4206adc6, 0x4206add0)],
    "_Z6Xsns11j": [(0x4206af64, 0x4206af76), (0x4206b02a, 0x4206b034)],
    "_Z6Xsns12j": [(0x4207063e, 0x42070652), (0x4207068a, 0x42070698)],
    "_Z6Xsns13j": [(0x4206b5bc, 0x4206b5e4), (0x4206b634, 0x4206b65a)],
    "_Z6Xsns14j": [(0x42070a9a, 0x42070aac), (0x42070afa, 0x42070b04)],
    "_Z6Xsns15j": [(0x42070bb4, 0x42070bc4), (0x42070bda, 0x42070be6)],
    "_Z6Xsns17j": [(0x420714e8, 0x420714fc), (0x42071502, 0x42071518)],
    "_Z6Xsns18j": [(0x4206bca6, 0x4206bcba), (0x4206bcd0, 0x4206bcdc)],
    "_Z6Xsns19j": [(0x4206c3d6, 0x4206c3ea), (0x4206c43c, 0x4206c448)],
    "_Z6Xsns20j": [(0x4206c77a, 0x4206c78a), (0x4206c7a0, 0x4206c7ac)],
    "_Z6Xsns21j": [(0x4206cc18, 0x4206cc2c), (0x4206ccc8, 0x4206ccd4)],
    "_Z6Xsns22j": [(0x420711b8, 0x420711d6), (0x420714d8, 0x420714e4)],
    "_Z6Xsns26j": [(0x4206bbee, 0x4206bc00), (0x4206bc28, 0x4206bc32)],
    "_Z6Xsns31j": [(0x42071af0, 0x42071b04), (0x42071b58, 0x42071b64)],
    "_Z6Xsns34j": [(0x42076eaa, 0x42076eba), (0x42076fa2, 0x42076fae), (0x42076fbe, 0x42076fc8)],
    "_Z6Xsns37j": [(0x420722c6, 0x420722d6), (0x42072358, 0x42072364), (0x42072374, 0x42072380)],
    "_Z6Xsns39j": [(0x420775ea, 0x420775f8), (0x420776c8, 0x420776dc)],
    "_Z6Xsns40j": [(0x42072ac0, 0x42072ad0), (0x42072c40, 0x42072c5a)],
    "_Z6Xsns42j": [(0x420747f6, 0x4207480a), (0x4207485e, 0x4207486a)],
    "_Z6Xsns43j": [(0x42077890, 0x420778a6), (0x420778c8, 0x420778d2)],
    "_Z6Xsns45j": [(0x42077bde, 0x42077bf4), (0x42077cea, 0x42077cf6)],
    "_Z6Xsns51j": [(0x42072da8, 0x42072dc4), (0x42072e34, 0x42072e40)],
    "_Z6Xsns52j": [(0x4207316c, 0x42073180), (0x42073192, 0x420731b0)],
    "_Z6Xsns55j": [(0x42074cc2, 0x42074cd6), (0x42074d14, 0x42074d1e)],
    "_Z6Xsns56j": [(0x42074d70, 0x42074d80), (0x42074d96, 0x42074da2)],
    "_Z6Xsns58j": [(0x4207524e, 0x42075262), (0x42075290, 0x4207529a)],
    "_Z6Xsns59j": [(0x42075486, 0x4207549c), (0x420754e2, 0x420754ee)],
    "_Z6Xsns64j": [(0x42073c90, 0x42073ca0), (0x42073d1a, 0x42073d30)],
    "_Z6Xsns66j": [(0x42073f1e, 0x42073f32), (0x42073f6e, 0x42073f78)],
    "_Z6Xsns67j": [(0x42078240, 0x42078256), (0x420782da, 0x420782e8)],
    "_Z6Xsns74j": [(0x42077fcc, 0x42077fda), (0x42078028, 0x4207803c)],
    "_Z6Xsns85j": [(0x4207579c, 0x420757b2), (0x4207580e, 0x4207581a)],
    "_Z6Xsns92j": [(0x4207626c, 0x42076284), (0x42076408, 0x42076414)],
    "_Z6Xsns95j": [(0x42076732, 0x42076742), (0x42076758, 0x42076764)],
    "_Z6Xsns98j": [(0x4207d8fa, 0x4207d912), (0x4207da58, 0x4207da64)],
    "_Z7Xdrv121j": [(0x42036e1e, 0x42036e44), (0x42036e5c, 0x42036e66), (0x42036e80, 0x42036e8a)],
    "_Z7Xsns103j": [(0x4206ea7a, 0x4206ea92), (0x4206edc0, 0x4206edcc)],
    "_Z7Xsns105j": [(0x4206a6f6, 0x4206a70a), (0x4206a716, 0x4206a728)],
    "_Z7Xsns109j": [(0x4206ee1e, 0x4206ee44), (0x4206ef22, 0x4206ef3c)],
    "_Z7Xsns119j": [(0x42070034, 0x4207004a), (0x42070064, 0x42070070)],
    "_Z7Xsns127j": [(0x4206b3ec, 0x4206b40a)],
    "_Z8XsnsCallj": [(0x4207af08, 0x4207af3a), (0x4207af44, 0x4207af52), (0x4207af5a, 0x4207af5c), (0x4207af60, 0x4207af72)],
    "_Z9CmndPowerv": [(0x420016fc, 0x4200172a)],
    "_ZNK6String6lengthEv": [(0x42000202, 0x42000218)],
    "digitalWrite": [(0x420b8916, 0x420b8928), (0x420b8b58, 0x420b8b62), (0x420b8b7e, 0x420b8b90)],
    "gpio_set_level": [(0x420c42f8, 0x420c4348)],
    "perimanGetPinBus": [(0x420b8656, 0x420b86a8)],
}

DRIVER_DROM = {
    0x3c17eb94: bytes(SENSOR_IDS),
    0x3c170158: (
        b"OFF|Off|FALSE|False|STOP|Stop|Celsius|DOWN|Close|"
        b"ON|On|TRUE|True|START|Start|Fahrenheit|User|"
        b"TOGGLE|Toggle|Admin|BLINK|Blink|BLINKOFF|BlinkOff|UP|Open|ALL\x00"
    ),
    0x3c1701f4: bytes([
        0, 0, 0, 0, 0, 0, 0, 0, 0,
        1, 1, 1, 1, 1, 1, 1, 1,
        2, 2, 2, 3, 3, 4, 4, 100, 100, 255,
    ]),
    0x3c177e04: (
        b"I|MQTT|Restart|Button|Switch|Backlog|Serial|WebGui|WebCommand|WebConsole|"
        b"PulseTimer|Timer|Rule|MaxPower|MaxEnergy|Overtemp|Light|Knx|Display|Wemo|"
        b"Hue|Retry|Remote|Shutter|Thermostat|Chat|TCL|Berry|File|SSerial|UsbConsole|"
        b"SO47|Sensor|Web|Telnet\x00"
    ),
}

DRIVER_BOUNDARIES = {
    "__lshrdi3": 0x40000830,
    "itoa": 0x40000448,
}


def driver_targets(symbols, table):
    require(len(table) == 4 * len(DRIVER_IDS), "wrong driver table size")
    for i, number in enumerate(DRIVER_IDS):
        name = f"Xdrv{number:02d}"
        addr, _ = symbols.select(f"_Z{len(name)}{name}j")
        require(addr == int.from_bytes(table[4*i:4*i+4], "little"),
                f"OFF driver target changed for {name}")


def sensor_targets(symbols, table):
    require(len(table) == 4 * len(SENSOR_IDS), "wrong sensor table size")
    for i, number in enumerate(SENSOR_IDS):
        name = f"Xsns{number:02d}"
        addr, _ = symbols.select(f"_Z{len(name)}{name}j")
        require(addr == int.from_bytes(table[4*i:4*i+4], "little"),
                f"OFF sensor target changed for {name}")


def _check_drom_map(regions, mapping):
    for addr, data in mapping.items():
        matches = [buf[addr-base:addr-base+len(data)] for base, size, writable, buf in regions
                   if not writable and base <= addr and addr + len(data) <= base + size]
        require(matches == [data], f"OFF literal mismatch at {addr:#x}")


# GPIO driver context -> _gpio_hal -> ESP32-C3 GPIO register block.
GPIO_CONTEXT, GPIO_HAL, GPIO_BASE = 0x3fc8d178, 0x3fc8cd10, 0x60004000


def check_gpio_data(regions):
    for addr, target in ((GPIO_CONTEXT, GPIO_HAL), (GPIO_HAL, GPIO_BASE)):
        matches = [buf[addr-base:addr-base+4] for base, size, writable, buf in regions
                   if writable and base <= addr and addr + 4 <= base + size]
        require(matches == [target.to_bytes(4, "little")],
                f"OFF GPIO pointer mismatch at {addr:#x}")


def extract_drivers(raw, binary, *, compare_build=False):
    hashes = (None, None) if compare_build else (ELF_SHA256, APP_SHA256)
    identity = preflight(raw, binary, *hashes)
    elf = ELFFile(BytesIO(raw))
    symbols = Symbols(elf)
    elf_ro = [(s["sh_addr"], s["sh_size"], False, s.data()) for s in elf.iter_sections()
              if s["sh_type"] == "SHT_PROGBITS" and s["sh_flags"] & 7 == 2]
    # Extract and verify 48-entry kXsnsFuncPtr table at 0x3c176f50 against ELF and BIN.
    xsns_matches = [buf[0x3c176f50-base:0x3c176f50-base+4*len(SENSOR_IDS)]
                    for base, size, writable, buf in elf_ro
                    if not writable and base <= 0x3c176f50 and 0x3c176f50 + 4*len(SENSOR_IDS) <= base + size]
    require(len(xsns_matches) == 1, "missing kXsnsFuncPtr table at 0x3c176f50")
    xsns_table = xsns_matches[0]
    sensor_targets(symbols, xsns_table)
    drom_all = {0x3c176f50: xsns_table, **DRIVER_DROM}
    _check_drom_map(elf_ro, drom_all)
    entry = int(identity["entry"], 16)
    section, = [s for s in identity["executable_sections"]
                if int(s["address"], 16) <= entry < int(s["address"], 16) + s["size"]]
    pos = section["elf_offset"] + entry - int(section["address"], 16)
    segments = inspect(binary, raw, entry, (entry, None, None, raw[pos:pos+2]), {})
    _check_drom_map(segments, drom_all)
    check_gpio_data(segments)
    check_gpio_data([(s["sh_addr"], s["sh_size"], True, s.data()) for s in elf.iter_sections()
                     if s["sh_type"] == "SHT_PROGBITS" and s["sh_flags"] & 7 == 3])
    for name, addr in DRIVER_BOUNDARIES.items():
        require(symbols.select(name)[0] == addr, f"OFF driver boundary changed for {name}")
    chunks = []
    for name, spans in DRIVER_RANGES.items():
        base, size = symbols.select(name)
        matches = [s for s in identity["executable_sections"]
                   if int(s["address"], 16) <= base and
                   base + size <= int(s["address"], 16) + s["size"]]
        require(len(matches) == 1, f"OFF driver code section mismatch for {name}")
        section, = matches
        offset = section["elf_offset"] + base - int(section["address"], 16)
        for lo, hi in spans:
            seq = packets(base, raw[offset:offset+size], lo, hi)
            for i in range(0, len(seq), 16):
                part = seq[i:i+16]
                chunks.append((part[0][0], part[-1][0] + len(part[-1][1]), name, part))
    return sorted(chunks), drom_all


def render_drivers(chunks, drom_all):
    lines = [
        "import TasmotaOffImage", "",
        "-- TS-D Tasmota v15.6.0, GPL-3.0. Generated by tools/firmware_off.py --emit-drivers.",
        "-- https://github.com/arendst/Tasmota/tree/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892",
        f"-- ELF {ELF_SHA256}", f"-- BIN {APP_SHA256}", "",
        "namespace TasmotaOff", "open RV2Lean", "",
        f"def linkedGpioContext : Nat := {GPIO_CONTEXT:#x}",
        f"def linkedGpioHal : Nat := {GPIO_HAL:#x}",
        f"def linkedGpioBase : Nat := {GPIO_BASE:#x}", "",
        "def driverDrom : List DataSegment := [",
    ]
    for addr in sorted(drom_all):
        buf = drom_all[addr]
        lines.append(f'  ⟨⟨{addr:#x}, {len(buf)}, false⟩, "{buf.hex()}"⟩,')
    xsns_tbl = drom_all[0x3c176f50]
    require(len(xsns_tbl) == 4 * len(SENSOR_IDS), "wrong sensor table size")
    lines += ["]", "", "def sensors : List Nat := ["]
    for i in range(0, len(xsns_tbl), 4):
        lines.append(f"  {int.from_bytes(xsns_tbl[i:i+4], 'little'):#x},")
    lines += ["]", ""]
    end = 0
    for k, (lo, hi, name, seq) in enumerate(chunks):
        require(end <= lo, f"overlapping driver code at {lo:#x}")
        end = hi
        lines += [f"-- {name}", f"private def dchunk{k} : C.Image := ⟨{lo:#x}, {lo:#x}, ["]
        for pc, buf in seq:
            fmt = ".half 0x%02x 0x%02x" if len(buf) == 2 else ".full (0x%02x, 0x%02x, 0x%02x, 0x%02x)"
            lines.append(f"  {fmt % tuple(buf)}, -- {pc:#x}")
        lines += ["]⟩", ""]

    def tree(first, last, prefix):
        if last == first + 1:
            lo, hi = chunks[first][:2]
            return [f"{prefix}if {lo:#x} ≤ pc && pc < {hi:#x} then some dchunk{first} else TasmotaOff.code pc"]
        mid = (first + last) // 2
        return ([f"{prefix}if pc < {chunks[mid][0]:#x} then"] + tree(first, mid, prefix+"  ") +
                [prefix+"else"] + tree(mid, last, prefix+"  "))

    lines += ["def fullCode (pc : Nat) : Option C.Image :="] + tree(0, len(chunks), "  ")
    return "\n".join(lines + ["", "end TasmotaOff", ""])


def extract(raw, binary, *, compare_build=False):
    hashes = (None, None) if compare_build else (ELF_SHA256, APP_SHA256)
    identity = preflight(raw, binary, *hashes)
    elf = ELFFile(BytesIO(raw))
    symbols = Symbols(elf)
    driver_targets(symbols, DROM[0x3c177010])
    literals([(s["sh_addr"], s["sh_size"], False, s.data()) for s in elf.iter_sections()
              if s["sh_type"] == "SHT_PROGBITS" and s["sh_flags"] & 7 == 2])
    entry = int(identity["entry"], 16)
    section, = [s for s in identity["executable_sections"]
                if int(s["address"], 16) <= entry < int(s["address"], 16) + s["size"]]
    pos = section["elf_offset"] + entry - int(section["address"], 16)
    literals(inspect(binary, raw, entry, (entry, None, None, raw[pos:pos+2]), {}))
    for name, addr in CALLS.items():
        require(symbols.select(name)[0] == addr, f"OFF call boundary changed for {name}")
    chunks = []
    for name, spans in RANGES.items():
        base, size = symbols.select(name)
        matches = [s for s in identity["executable_sections"]
                   if int(s["address"], 16) <= base and
                   base + size <= int(s["address"], 16) + s["size"]]
        require(len(matches) == 1, f"OFF code section mismatch for {name}")
        section, = matches
        offset = section["elf_offset"] + base - int(section["address"], 16)
        for lo, hi in spans:
            seq = packets(base, raw[offset:offset+size], lo, hi)
            for i in range(0, len(seq), 12):
                part = seq[i:i+12]
                chunks.append((part[0][0], part[-1][0] + len(part[-1][1]), name, part))
    return sorted(chunks)


def render(chunks):
    lines = ["import TasmotaImage", "",
             "-- TS-D Tasmota v15.6.0, GPL-3.0. Generated by tools/firmware_off.py.",
             "-- https://github.com/arendst/Tasmota/tree/db3ae7e0276fdc38b7aeb241a2a8e33d8ffd6892",
             f"-- ELF {ELF_SHA256}", f"-- BIN {APP_SHA256}", "",
             "namespace TasmotaOff", "open RV2Lean", "", "def drom : List DataSegment := ["]
    for addr, buf in DROM.items():
        lines.append(f'  ⟨⟨{addr:#x}, {len(buf)}, false⟩, "{buf.hex()}"⟩,')
    drivers = DROM[0x3c177010]
    require(len(drivers) == 41*4, "wrong driver table size")
    lines += ["]", "", "def drivers : List Nat := ["]
    for i in range(0, len(drivers), 4):
        lines.append(f"  {int.from_bytes(drivers[i:i+4], 'little'):#x},")
    lines += ["]", ""]
    end = 0
    for k, (lo, hi, name, seq) in enumerate(chunks):
        require(end <= lo, f"overlapping command code at {lo:#x}")
        end = hi
        lines += [f"-- {name}", f"private def chunk{k} : C.Image := ⟨{lo:#x}, {lo:#x}, ["]
        for pc, buf in seq:
            fmt = ".half 0x%02x 0x%02x" if len(buf) == 2 else ".full (0x%02x, 0x%02x, 0x%02x, 0x%02x)"
            lines.append(f"  {fmt % tuple(buf)}, -- {pc:#x}")
        lines += ["]⟩", ""]

    def tree(first, last, prefix):
        if last == first + 1:
            lo, hi = chunks[first][:2]
            return [f"{prefix}if {lo:#x} ≤ pc && pc < {hi:#x} then some chunk{first} else Tasmota.window pc"]
        mid = (first + last) // 2
        return ([f"{prefix}if pc < {chunks[mid][0]:#x} then"] + tree(first, mid, prefix+"  ") +
                [prefix+"else"] + tree(mid, last, prefix+"  "))

    lines += ["def code (pc : Nat) : Option C.Image :="] + tree(0, len(chunks), "  ")
    return "\n".join(lines+["", "end TasmotaOff", ""])


def check(raw, app, image, relay, driver_image=None, *, compare_build=False):
    original = check_relay(raw, app, relay, compare_build=compare_build)
    chunks = extract(raw, app, compare_build=compare_build)
    require(render(chunks).encode() == image, "OFF command image differs from TS-D")
    if driver_image is None:
        driver_image = DRIVER_IMAGE.read_bytes()
    dchunks, ddrom = extract_drivers(raw, app, compare_build=compare_build)
    require(render_drivers(dchunks, ddrom).encode() == driver_image,
            "OFF driver/GPIO image differs from TS-D")
    return {"elf_sha256": original["elf_sha256"], "app_sha256": original["app_sha256"],
            "gate": "TS-D-command-window-comparison" if compare_build else "TS-D-command-windows-and-literals",
            "same_pair": original["same_pair"], "application_guarantees_closed": 0,
            "table_sha256": digest(image), "driver_table_sha256": digest(driver_image),
            "relay_sha256": original["table_sha256"],
            "packets": sum(len(c[3]) for c in chunks),
            "driver_packets": sum(len(c[3]) for c in dchunks),
            "literals": len(DROM), "driver_literals": len(ddrom),
            "drivers": len(DRIVER_IDS), "sensors": len(SENSOR_IDS), "calls": len(CALLS)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument("app", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--compare-build", action="store_true",
                      help="compare windows and literals without requiring the original hashes")
    mode.add_argument("--emit-lean", action="store_true",
                        help="emit the regenerated command table instead of comparing it")
    mode.add_argument("--emit-drivers", action="store_true",
                      help="emit the regenerated driver/GPIO/provisioning table")
    args = parser.parse_args()
    try:
        raw = args.elf.read_bytes()
        binary = args.app.read_bytes()
        if args.emit_lean:
            check_relay(raw, binary, RELAY.read_bytes())
            print(render(extract(raw, binary)), end="")
        elif args.emit_drivers:
            check_relay(raw, binary, RELAY.read_bytes())
            dchunks, ddrom = extract_drivers(raw, binary)
            print(render_drivers(dchunks, ddrom), end="")
        else:
            report = check(raw, binary, IMAGE.read_bytes(), RELAY.read_bytes(),
                           DRIVER_IMAGE.read_bytes(), compare_build=args.compare_build)
            print(json.dumps(report, indent=2))
    except (OSError, ELFError, ValueError) as exc:
        parser.exit(2, f"OFF binding rejected: {exc}\n")

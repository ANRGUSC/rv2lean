"""Catch file/directory and case-only collisions in every tracked path."""
from pathlib import PurePosixPath
import subprocess
import unicodedata

paths = {}
for path in subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0"):
    if not path:
        continue
    item = PurePosixPath(path)
    for part in (item, *item.parents):
        key = unicodedata.normalize("NFC", str(part)).casefold()
        if paths.setdefault(key, part) != part:
            raise SystemExit(f"case-insensitive checkout conflict: {part}, {paths[key]}")

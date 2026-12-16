"""Run after frontier.sh, under lake env. Invalid variants must not seed successes."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/"tools"))
from parts import PrefixChecker


def main():
    code = (root/"build/Checkedscatter.lean").read_text()
    bad = code.replace("witnessRegs 1048576) = true","witnessRegs 1) = true",1)
    assert bad!=code
    with TemporaryDirectory() as parent:
        checker = PrefixChecker(["lean","-DwarningAsError=true","-j1"],root,parent,3000)
        rejected = checker.check(bad)
        assert rejected.returncode and "is false" in rejected.stdout
        n = len(checker.prefix)
        assert n>0
        accepted = checker.check(code)
        assert not accepted.returncode, accepted.stdout+accepted.stderr
        assert checker.hits==n
        # No terminal verdict reuse. An identical prefix and false suffix fail.
        assert checker.check(bad).returncode and checker.hits==2*n
        # A changed earlier declaration invalidates all later modules.
        changed = code.replace("def image :", "def imageBroken :",1)
        assert changed!=code and checker.check(changed).returncode
        assert not checker.prefix and checker.hits==2*n


if __name__=="__main__":
    main()

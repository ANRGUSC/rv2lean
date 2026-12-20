"""Installed console script. Cache the bundled Lean project outside site-packages."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def project():
    source = Path(__file__).resolve().parent
    files = [p for p in sorted(source.rglob("*")) if p.is_file() and
             "__pycache__" not in p.parts and p.suffix != ".pyc"]
    digest = hashlib.sha256()
    for p in files:
        digest.update(str(p.relative_to(source)).encode() + b"\0")
        digest.update(hashlib.sha256(p.read_bytes()).digest())
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home()/".cache"))/"rv2lean"
    path = cache/digest.hexdigest()
    if not path.exists():
        cache.mkdir(parents=True,exist_ok=True)
        with tempfile.TemporaryDirectory(dir=cache) as tmp:
            staging = Path(tmp)/"source"
            for p in files:
                target = staging/p.relative_to(source)
                target.parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(p,target)
            try:
                staging.rename(path)
            except OSError:
                if not path.is_dir():
                    raise
    return path


def main():
    return subprocess.call([sys.executable, str(project()/"tools/lift.py"), *sys.argv[1:]])


def firmware_preflight():
    """Run firmware artifact intake without building the Lean project."""
    return subprocess.call([sys.executable, str(project()/"tools/firmware_preflight.py"),
                            *sys.argv[1:]])

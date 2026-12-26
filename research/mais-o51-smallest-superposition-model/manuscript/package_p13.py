"""Package the P13 evidence snapshot and check a fresh extraction offline."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from check_p1 import ROOT, require

HERE = Path(__file__).resolve().parent
BUILD = HERE / "build"
METADATA = ("p13-inputs.json", "p13-history.tsv", "p13-replay.json",
            "check_p13.py", "replay_p13.py", "package_p13.py", "P13.md")
CATALOG = "manuscript/p13-release.json"


def validate(root):
    subprocess.run([sys.executable, "-B", "-X", "utf8", "manuscript/check_p13.py"],
                   cwd=root, check=True)


def package():
    validate(ROOT)
    inputs = json.loads((HERE/"p13-inputs.json").read_bytes())["files"]
    for name in METADATA:
        inputs["manuscript/"+name] = sha256((HERE/name).read_bytes()).hexdigest()
    catalog = (json.dumps(inputs, sort_keys=True, indent=2)+"\n").encode()
    if (ROOT / CATALOG).exists():
        require((ROOT / CATALOG).read_bytes() == catalog, "Release catalog mismatch")
    BUILD.mkdir(exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="pkg-", dir=BUILD))
    archive = work / "MAIS-O51-computation.zip"
    dest = work / "test"
    dest.mkdir()
    with ZipFile(archive, "x") as z:
        for name in sorted(inputs):
            content = (ROOT/name).read_bytes()
            require(sha256(content).hexdigest() == inputs[name], name)
            z.writestr(ZipInfo(name), content, compress_type=ZIP_DEFLATED)
        z.writestr(ZipInfo(CATALOG), catalog, compress_type=ZIP_DEFLATED)
    with ZipFile(archive) as z:
        require(sorted(z.namelist()) == sorted([*inputs, CATALOG]), "Archive membership")
        require(z.read(CATALOG) == catalog, "Archive catalog")
        for name in [*inputs, CATALOG]:
            require((dest/name).resolve().is_relative_to(dest), name)
            z.extract(name, dest)
    for name, digest in inputs.items():
        require(sha256((dest/name).read_bytes()).hexdigest() == digest, name)
    validate(dest)
    print(f"Verified {len(inputs)} entries in {archive}")
    print("Archive SHA-256", sha256(archive.read_bytes()).hexdigest())
    print("Manifest SHA-256", sha256(catalog).hexdigest())


if __name__ == "__main__":
    package()

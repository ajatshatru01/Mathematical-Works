"""Assemble RC2 from a successful build and the pinned P13 ZIP, without writing to Git."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

import fitz
from check_p1 import require

HERE = Path(__file__).resolve().parent
BUILD = HERE / "build"
VERSION = "v1.0-rc2"
OUT = HERE / ("release-"+VERSION)
P13 = "9be5aa576fa0054c8a78b0b5dd60879948711253d074f12dbc99b0f9ba22468a"
UNSAFE = re.compile(rb"(?i)(?:[a-z]:[\\/]+(?:users|program files|windows|temp)[\\/]|/(?:home|users|tmp)/|"
                    rb"gh[pousr]_[a-z0-9]{30}|github_pat_[a-z0-9_]{30}|-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY|"
                    rb"sk-[a-z0-9_-]{32}|AKIA[A-Z0-9]{16}|https?://[^/\s]+:[^/\s]+@)")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inspect(name, data):
    require(not UNSAFE.search(data), "Path or credential pattern in "+name)
    if name.endswith(".pdf"):
        with fitz.open(stream=data, filetype="pdf") as doc:
            plain = str(doc.metadata) + "".join(p.get_text()+str(p.get_links()) for p in doc)
            require(not UNSAFE.search(plain.encode()) and not doc.embfile_count(), name)


def emit(path, data):
    if path.exists():
        require(path.read_bytes() == data, "Existing file differs: "+path.name)
    else:
        with path.open("xb") as f:
            f.write(data)


def pack(stage):
    require(stage.resolve().parent == BUILD.resolve(), "Expected a build staging directory")
    tmp = Path(tempfile.mkdtemp(prefix="verify16-",dir=BUILD))
    print("Fresh extraction",tmp,flush=True)
    for sample in (b"C:/" + b"Users/example", b"-----BEGIN " + b"PRIVATE KEY-----", b"github_pat_" + b"a"*32):
        require(UNSAFE.search(sample), "Negative control")
    originals = {"main":"MAIS-O51-"+VERSION+".pdf","supplement":"MAIS-O51-supplement-"+VERSION+".pdf"}
    payload = {"README.md":(OUT/"README.md").read_bytes()}
    for doc, name in originals.items():
        data = (stage/(doc+".pdf")).read_bytes()
        require(data == (BUILD/(doc+".pdf")).read_bytes(), name)
        with fitz.open(stream=data,filetype="pdf") as pdf:
            require(len(pdf)==30 and VERSION in pdf.metadata["title"] and
                    all(VERSION in p.get_text()[:80] and "draft" not in p.get_text()[:80] for p in pdf), name)
        payload[name] = data
    source = "MAIS-O51-source-"+VERSION+".zip"
    evidence = "MAIS-O51-computation-"+VERSION+".zip"
    archive_path = OUT/evidence if (OUT/evidence).exists() else BUILD/"MAIS-O51-computation.zip"
    payload[evidence] = archive_path.read_bytes()
    require(digest(payload[evidence]) == P13, "Evidence archive changed")
    sources = {}
    for key in ["main.tex","supplement.tex","crossrefs.tex","references.bib","main.bbl","supplement.bbl"]:
        sources[key] = (stage/key).read_bytes()
    for folder in ("shared","sections","appendices","figures"):
        for path in sorted((HERE/folder).glob("*.pdf" if folder=="figures" else "*.tex")):
            key = path.relative_to(HERE).as_posix()
            sources[key] = (stage/key).read_bytes()
            require(sources[key] == path.read_bytes(), key)
    for key in ["make_figures.py","check_p11.py","check_p12.py","check_p15.py"]:
        sources[key] = (HERE/key).read_bytes()
    with ZipFile(tmp/source,"x") as z:
        for key, data in sorted(sources.items()):
            z.writestr(ZipInfo("manuscript/"+key),data,compress_type=ZIP_DEFLATED)
    payload[source] = (tmp/source).read_bytes()
    expected = json.loads((HERE/"p13-release.json").read_bytes())
    expected["manuscript/p13-release.json"] = "91883466d33dac6d036043e453886e99382c380bd8d453f797f2836d1d65eb46"
    expected.update({"manuscript/"+k:digest(v) for k,v in sources.items()})
    dest = tmp/"extract"
    dest.mkdir()
    seen = set()
    for archive in [archive_path,tmp/source]:
        with ZipFile(archive) as z:
            for key in z.namelist():
                target = dest/key
                require(key in expected and key not in seen and target.resolve().is_relative_to(dest),key)
                seen.add(key)
                data = z.read(key)
                require(digest(data)==expected[key],key)
                inspect(key,data)
                target.parent.mkdir(parents=True,exist_ok=True)
                emit(target,data)
    require(seen==expected.keys(),"Missing files")
    print(len(seen),"unique files scanned and verified",flush=True)
    m = dest/"manuscript"
    env = dict(os.environ,TECTONIC_CACHE_DIR=str(HERE/".tex-cache"), SOURCE_DATE_EPOCH="1798243200",
               FONTCONFIG_FILE=str(stage/"fonts.conf"))
    for doc,name in originals.items():
        subprocess.run(["tectonic","--only-cached",doc+".tex"],cwd=m,env=env,check=True,
                       stdout=(tmp/(doc+".log")).open("wb"),stderr=subprocess.STDOUT)
        with fitz.open(m/(doc+".pdf")) as new, fitz.open(stage/(doc+".pdf")) as old:
            require(len(new)==len(old) and all(a.get_pixmap().digest==b.get_pixmap().digest
                                               for a,b in zip(new,old)),name)
        print(doc,"30/30 rendered pages match",flush=True)
    for key,data in payload.items():
        if not key.endswith(".zip"):
            inspect(key,data)
    manifest = "".join(digest(data)+"  "+key+"\n" for key,data in sorted(payload.items()))
    payload["SHA256SUMS"] = manifest.encode()
    for key,data in payload.items():
        emit(OUT/key,data)
    print(manifest)


if __name__=="__main__":
    pack(Path(sys.argv[1]))

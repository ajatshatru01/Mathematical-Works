"""Build both MAIS-O51 volumes. Python 3.10+, Tectonic 0.17.0."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "build"
DOCS = {"main": ("sections", "sec"), "supplement": ("appendices", "app")}


def read(path):
    return path.read_text(encoding="utf-8")


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def prepare(work):
    macros = []
    expected = {}
    for name, (folder, prefix) in DOCS.items():
        source = ROOT / (name + ".tex")
        shutil.copy2(source, work)
        ids = re.findall(r"^\\input\{" + folder + r"/([a-z0-9-]+)\}", read(source), re.M)
        require(ids and len(ids) == len(set(ids)), f"Missing or repeated inputs in {name}")
        require(set(ids) == {p.stem for p in (ROOT / folder).glob("*.tex")},
                f"Unlisted or missing module in {folder}")
        expected[name] = {}
        for i, key in enumerate(ids, 1):
            number = str(i) if prefix == "sec" else chr(64 + i)
            label = prefix + ":" + key
            expected[name][label] = number
            macros.append(r"\expandafter\def\csname xref:" + label + r"\endcsname{" + number + "}")
    for folder in ("shared", "sections", "appendices", "figures"):
        if (ROOT / folder).is_dir():
            shutil.copytree(ROOT / folder, work / folder)
    # Plain BibTeX ignores URL fields. Add short links in the staged copy.
    bib = read(ROOT / "references.bib")
    linked, count = re.subn(
        r"(note = \{[^\n]+)\},\s+url = \{(https://[^{}]+)\}",
        lambda m: m[1] + r". \href{" + m[2] + r"}{Source}}", bib)
    require(count == bib.count("url = "), "Check URL fields in references.bib")
    (work / "references.bib").write_text(linked, encoding="utf-8")
    for path in work.rglob("*.tex"):
        for cmd, key in re.findall(r"\\(mainref|suppref)\{([^}]+)\}", read(path)):
            doc = "main" if cmd == "mainref" else "supplement"
            require(DOCS[doc][1] + ":" + key in expected[doc], f"{path.name}: unknown target {key}")
    macros += [r"\newcommand{\mainref}[1]{Section~\csname xref:sec:#1\endcsname\ of the paper}",
               r"\newcommand{\suppref}[1]{Appendix~\csname xref:app:#1\endcsname\ of the supplement}"]
    (work / "crossrefs.tex").write_text("\n".join(macros), encoding="ascii")
    return expected


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="allow missing TeX resource downloads")
    args = parser.parse_args()
    require(shutil.which("tectonic"), "Put tectonic on PATH first.")
    BUILD.mkdir(exist_ok=True)
    env = dict(os.environ, TECTONIC_CACHE_DIR=str(ROOT / ".tex-cache"),
               SOURCE_DATE_EPOCH="1798243200")
    work = Path(tempfile.mkdtemp(dir=BUILD, prefix="run-"))
    # All fonts are supplied by TeX. Avoid dependency on a system font catalog.
    (work / "fonts.conf").write_text("<fontconfig></fontconfig>", encoding="ascii")
    env["FONTCONFIG_FILE"] = str(work / "fonts.conf")
    print("Staging in", work, flush=True)
    expected = prepare(work)
    for name, labels in expected.items():
        print("Compiling", name, flush=True)
        cmd = ["tectonic", "--keep-logs", "--keep-intermediates"]
        if not args.fetch:
            cmd.append("--only-cached")
        result = subprocess.run(cmd + [name + ".tex"], cwd=work, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (work / (name + ".console")).write_bytes(result.stdout)
        console = result.stdout.decode("utf-8", "replace")
        require(not result.returncode, console[-2500:])
        log = read(work / (name + ".log"))
        aux = read(work / (name + ".aux"))
        issues = [line for line in (log + "\n" + console).splitlines()
                  if re.search(r"undefined (references|citations)|(?:Citation|Reference).*undefined|"
                               r"multiply defined|Overfull \\[hv]box|Missing character:|"
                               r"Warning--I didn't find|rerun to get cross-references", line, re.I)]
        require(not issues, "\n".join(issues[:12]))
        for key, number in labels.items():
            require(r"\newlabel{" + key + "}{{" + number + "}" in aux, "Wrong section label " + key)
        citations = {key for group in re.findall(r"\\citation\{([^}]+)\}", aux)
                     for key in group.split(",") if key != "*"}
        resolved = set(re.findall(r"\\bibcite\{([^}]+)\}", aux))
        require(citations and citations <= resolved, f"Unresolved citations {citations - resolved}")
        print(f"{len(labels)} section labels and {len(citations)} citations checked.")
    for name in DOCS:
        shutil.copy2(work / (name + ".pdf"), BUILD)
    print("Both PDFs ready in", BUILD)


if __name__ == "__main__":
    run()

"""Offline editorial regression checks on the compiled manuscript volumes. Run after build.py."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import re

import fitz
from check_p1 import require

HERE = Path(__file__).resolve().parent
BUILD = HERE / "build"
ROOT = HERE.parent


def source_checks():
    manifest = json.loads((HERE / "p13-release.json").read_bytes())
    # The independent P13 pin covers the catalog itself.
    manifest["manuscript/p13-release.json"] = "91883466d33dac6d036043e453886e99382c380bd8d453f797f2836d1d65eb46"
    paths = set()
    for folder in ("sections", "appendices", "shared"):
        for f in (HERE / folder).glob("*.tex"):
            tex = f.read_text(encoding="utf8").replace(r"\_", "_")
            for name in re.findall(r"[\w/-]+\.(?:json|py|tsv|md|txt)\b", tex):
                matches = [p for p in manifest if p == name or p.endswith("/"+name)]
                require(len(matches) == 1, name)
                paths.add(matches[0])
    for path in paths:
        require(sha256((ROOT / path).read_bytes()).hexdigest() == manifest[path], path)
    print(len(paths), "distinct explicitly named archive files matched their digests")


def bounds():
    def record(name):
        return json.loads((ROOT / "certificates" / (name+".json")).read_bytes())

    def rounding(box, value):
        a, b = map(Q, box)
        return value-Q(1, 2*10**9) < a <= b < value+Q(1, 2*10**9)

    events = record("certified-low-ray-output-v2")["events"]
    paper = (HERE / "sections/examples.tex").read_text(encoding="utf8")
    values = re.findall(r"0\.\d{9}\b", paper)
    require(len(values) == 3, values)
    previous = Q(0)
    for key, printed in zip("TAC", values):
        entry = events[key]
        box = entry["box"][entry["parameter_coordinate"]]
        require(previous < Q(box[0]) and rounding(box, Q(printed)), key)
        require(not rounding(box, Q(printed)+Q(1,10**9)), "Adjacent decimal accepted")
        previous = Q(box[1])
    q = Q(7,10)
    require(previous < (Q(99999,100000)-q)*(q/3-q*q/4)/2 == Q(3989867,240000000),
            "Near-equal ray bound")
    anchor = re.findall(r"\\frac\{(\d{23})\}\{10\^\{24\}\}", paper)
    require(len(anchor) == 2 and [Q(int(x),10**24) for x in anchor] ==
            list(map(Q,record("unequal-three-fifths-threshold")["enclosure"])), "Anchor")
    require(sum(record("target-milestone1-replay")["counts"].values()) == 35090, "Leaves")
    print("Both ray enclosures, half-case total and three adjacent-decimal controls passed")


def printed_examples(doc):
    """Check the typeset values, including digits at the ends of fractions."""
    loss = Q(15697,750000) + Q(9,10)*Q(194913189,4201750000)
    cost = loss + 2*Q(1,40)*Q(63,100)**2
    gap = Q(21,250) - cost

    def fraction(value):
        # PDF extraction places numerator immediately before denominator.
        return str(value.numerator) + str(value.denominator)

    def page(n):
        return "".join(doc[n-1].get_text().split()).replace("\N{MINUS SIGN}", "-")

    expected = {
        4: [fraction(gap)+">0.(2.3)"],
        13: ["dc/da=-t2/a2=-1.", fraction(loss)+".", fraction(cost)+",", fraction(gap)+">0."],
        21: ["5×5×4=100"],
        25: ["SIλRowsStronger"],
        26: ["10520508391/20971520000<Sx<21041016799/41943040000"],
        29: ["I=99999/100000", "177certifiedBernsteinleaves"],
    }
    for n, tokens in expected.items():
        for token in tokens:
            require(token in page(n), f"Printed example p.{n}: {token}")
    for n, codes in [(10, "---- ---+ --++ -+-+ -+++ ++++ ---- -+-- -+-+ ++-- ++-+ ++++"),
                     (14, "++-+ ++-- ++-+ ++++")]:
        require(re.findall(r"\[([+-]{4})\]",page(n)) == codes.split(), f"Sign codes p.{n}")


def pdf_checks():
    bib = dict(re.findall(r"@misc\{(\w+),[^@]*?url = \{(.*?)\}",
                          (HERE / "references.bib").read_text(encoding="utf8")))
    disclosures = []
    for volume, sections in (("main", {"2":6,"3":4,"4":6,"5":3,"6":8,"7":1,"8":2}),
                             ("supplement", {"A":2,"B":1})):
        with fitz.open(BUILD / (volume+".pdf")) as doc:
            require(doc.metadata["author"] == "Utsav Ojha", "PDF author")
            if volume == "main":
                printed_examples(doc)
            dest = doc.resolve_names()
            links, cites, internal = Counter(), set(), 0
            expected = {f"equation.{s}.{i}" for s,n in sections.items() for i in range(1,n+1)}
            require({k for k in dest if k.startswith("equation.")} == expected, "Numbering")
            for eq in expected:
                page = doc[dest[eq]["page"]]
                require("("+eq.split(".",1)[1]+")" in page.get_text(), eq)
            for p in doc:
                content = p.get_text()
                require("MAIS-O51" in content[:65] and "MAIS-051" not in content, "Identifier")
                require("??" not in content and "\ufffd" not in content, p.number)
                require(str(p.number+1) in content[:65].split(), "Folio "+str(p.number+1))
                for word in p.get_text("words"):
                    require(p.rect.contains(fitz.Rect(word[:4])), word)
                for link in p.get_links():
                    if link["kind"] == fitz.LINK_URI:
                        links[link["uri"]] += 1
                    else:
                        key = link.get("nameddest")
                        require(key in dest and 0 <= link["page"] == dest[key]["page"] < len(doc), link)
                        internal += 1
                        if key.startswith("cite."):
                            cites.add(key[5:])
            require(cites == {k[5:] for k in dest if k.startswith("cite.")}, "Bibliography")
            urls = Counter(bib[k] for k in cites)
            urls["https://github.com/ajatshatru01"] += 2
            require(links == urls, links)
            block = doc[-1].get_text().split("Contributions and reproducibility")[-1].split("References")[0]
            require("OpenAI Codex" in block and "Utsav Ojha" in block, "Disclosure")
            disclosures.append(block)
            print(volume, len(doc), "pages,", len(expected), "equations,", internal,
                  "internal links,", sum(links.values()), "external links,",len(cites),"cited works")
    require(disclosures[0] == disclosures[1], "Divergent disclosures")


if __name__ == "__main__":
    source_checks()
    bounds()
    pdf_checks()

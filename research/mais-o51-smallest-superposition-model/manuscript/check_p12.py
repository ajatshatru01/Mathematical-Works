"""Check the actual vector paths, labels and endpoint conventions after rendering."""
from pathlib import Path
import fitz
from check_p11 import require
from make_figures import events

ROOT = Path(__file__).resolve().parent


def markers(filename):
    with fitz.open(ROOT / "figures" / (filename + ".pdf")) as doc:
        result = []
        for path in doc[0].get_drawings():
            box = path["rect"]
            if path["type"] != "fs" or box.width < 5:
                continue  # Ignore the thin arrowheads at the two right edges.
            shape = {3:"interface", 4:"tie", 8:"included"}[len(path["items"])]
            if path["fill"] == (1,1,1):
                require(shape == "included", "Unexpected open polygon")
                shape = "open"
            result.append(((box.y0+box.y1)/2, (box.x0+box.x1)/2, shape))
        return sorted(result)


def compare(actual, expected):
    require(len(actual) == len(expected), "Wrong number of plotted endpoints")
    for (y,x,kind), (row,pos,symbol) in zip(actual, expected):
        require(abs(y-row)<.01 and abs(x-pos)<.01 and kind==symbol,
                f"Wrong plotted endpoint {x}, {y}, {kind}")


def check():
    cuts, first, (exchange, activation, cutoff) = events()
    # Left to right, rank 0 and rank 5 are the two excluded domain endpoints.
    positions = [137+294*s for s in [0,*cuts,1]]
    rows = [[(2,False),(5,False)], [(2,False),(3,False),(4,False),(5,False)],
            [(3,True),(4,True)], [(0,False),(1,False),(4,True),(5,False)],
            [(1,True),(3,False)]]
    expected = [(52+29*i, positions[j], "included" if closed else "open")
                for i,row in enumerate(rows) for j,closed in row]
    compare(markers("equal-slice"), expected)

    anchor = 95+334*first/.032
    t,a,c = [95+334*p/.015 for p in (exchange,activation,cutoff)]
    expected = [(49,95,"open"), (49,anchor,"tie"), (79,anchor,"tie"),
                (172,95,"open"), (172,t,"tie"), (196,t,"tie"),
                (196,a,"interface"), (196,c,"open"), (220,c,"included")]
    actual = markers("penalty-rays")
    compare(actual, expected)
    for bad in [actual[:-1], actual[:-2]+[(196,c,"tie"),actual[-1]],
                actual[:6]+[(196,t,"interface")]+actual[7:]]:
        try:
            compare(bad, expected)
        except ValueError:
            continue
        raise AssertionError("Damaged ray accepted")

    with fitz.open(ROOT / "build/main.pdf") as paper:
        text = "\n".join(page.get_text() for page in paper)
        for i in range(1,6):
            require(text.count(f"Figure {i}:") == 1, f"Caption {i}")
        for value in cuts:
            require(f"{value:.4f}" in text, "Missing sparsity label")
        for value in (first,exchange,activation,cutoff):
            require(f"{value:.7f}" in text, "Missing penalty label")
    print("14 slice and 9 ray markers, 8 labels and 5 captions passed. Three corruptions rejected.")


if __name__ == "__main__":
    check()

"""Regenerate the five vector figures, validating all endpoint data first."""
from fractions import Fraction as Q
from pathlib import Path
import json
import os

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "figures"
os.environ["MPLCONFIGDIR"] = str(ROOT / "build" / "mpl")
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Polygon, Rectangle
from check_p11 import regimes, require

mpl.rcParams.update({"pdf.fonttype": 42, "font.family": "DejaVu Sans",
                     "mathtext.fontset": "dejavusans", "font.size": 9})
INK, TEAL, RED = "#153455", "#00675F", "#963D1A"
GRAY, GRID, WASH = "#405267", "#BAC9D3", "#EFF4F7"
WIDTH = 442


def record(name):
    return json.loads((ROOT.parent / "certificates" / (name + ".json")).read_bytes())


def events():
    regimes()
    counts = record("milestone-8-9-reconciliation-v1")["equal_importance_counts"]
    require([row[1:] for row in counts] == [
        [[4], 8, 4], [[4], 4, 4], [[2, 6, 4], 4, 4],
        [[2], 6, 4], [[2], 10, 4], [[2, 6, 4], 8, 4]], "Equal slice")
    # Isolate the unique root in (0,1) of the dense boundary polynomial.
    def poly(x):
        return 144*x**6-360*x**5+129*x**4-12*x**3-26*x**2-4*x+1
    lo, hi = Q(0), Q(1)
    for _ in range(40):
        mid = (lo+hi)/2
        if poly(mid) > 0:
            lo = mid
        else:
            hi = mid
    require(poly(lo) > 0 > poly(hi), "Dense boundary bracket")
    source = (ROOT.parent / "results/milestone-4-complete.md").read_text(encoding="utf8")
    bounds = [(lo, hi)]
    for pair in ("0.29359,0.29361", "10520508391/20971520000,21041016799/41943040000",
                 "0.76338,0.76339"):
        require(pair in source, "Sparsity bracket changed")
        bounds.append(tuple(map(Q, pair.split(","))))
    rays = record("milestone-8-9-rays-v1")
    first = tuple(map(Q, rays["anchor"]["cuts"]["9/10"]))
    low = record("certified-low-ray-output-v2")
    require(low["parameters"] == {"S":"3/10", "I":"99999/100000"}, "Near-equal input")
    require(rays["anchor"]["counts"] == [2,4,2], "Coexistence counts")
    cells = low["ordered_cells"]
    require([c["winners"] for c in cells] == [
        ["high"], ["high","low"], ["low"], ["affine"], ["affine"], ["axis"], ["axis"]],
        "Orbit or interface assignment")
    require([c["configurations"] for c in cells] == [2,4,2,2,2,2,2], "Near-equal counts")
    second = []
    for key in "TAC":
        e = low["events"][key]
        second.append(tuple(map(Q, e["box"][e["parameter_coordinate"]])))
    # Position at midpoints only after bounding uncertainty in printed points.
    def places(intervals, end, digits):
        previous = Q(0)
        values = []
        for a, b in intervals:
            require(previous < a < b < end, "Endpoint order")
            require((b-a)*WIDTH/end < Q(1,100), "Bracket too wide for plot")
            require(round(a,digits) == round(b,digits), "Ambiguous displayed rounding")
            values.append(float((a+b)/2))
            previous = b
        return values
    return (places(bounds, Q(1), 4), places([first], Q("0.032"), 7)[0],
            places(second, Q("0.015"), 7))


def canvas(height):
    fig = plt.figure(figsize=(WIDTH/72, height/72))
    ax = fig.add_axes([0, 0, 1, 1], xlim=(0, WIDTH), ylim=(0, height))
    ax.set_axis_off()
    return ax


def label(ax, x, y, text, color=INK, size=9, align="center", bold=False):
    ax.text(x, y, text, color=color, ha=align, va="center", fontsize=size,
            fontweight="bold" if bold else "normal", zorder=6)


def line(ax, x, y, end, top, color=GRID, width=.8, style="-"):
    ax.plot([x,end], [y,top], color=color, lw=width, ls=style, solid_capstyle="round")


def mark(ax, x, y, color, shape="o", filled=True):
    ax.plot(x,y,marker=shape,ms=6,markeredgewidth=1.35,mec=color,
            mfc=color if filled else "white",zorder=5)


def arrow(ax, x, y, end, top, color=INK):
    ax.annotate("", xy=(end,top), xytext=(x,y),
                arrowprops=dict(arrowstyle="-|>", lw=1.2, color=color, shrinkA=0, shrinkB=0))


def save(ax, name):
    ax.figure.savefig(OUT/(name+".pdf"), metadata={"CreationDate":None, "ModDate":None,
                       "Title":"MAIS-O51 / " + name, "Creator":"make_figures.py"})
    plt.close(ax.figure)


def model():
    ax = canvas(101)
    for x, title in [(28,"Input"), (182,"Shared coordinate"), (364,"ReLU output")]:
        label(ax,x,91,title,GRAY,bold=True)
    ax.add_patch(FancyBboxPatch((122,34),120,27,boxstyle="round,pad=2,rounding_size=5",
                                fc=INK,ec=INK))
    label(ax,182,48,r"$h=w_1 X_1+w_2 X_2$","white",11)
    for i, y, dy, color in [(1,71,1,TEAL),(2,23,-1,RED)]:
        ax.add_patch(plt.Circle((28,y),13,fc="white",ec=color,lw=1.4))
        label(ax,28,y,rf"$X_{i}$",color,11)
        arrow(ax,42,y,119,48+dy*7,color)
        arrow(ax,245,48+dy*7,299,y,color)
        for x in [79,270]:
            label(ax,x,48+dy*25,rf"$w_{i}$",color,10)
        ax.add_patch(FancyBboxPatch((302,y-12),126,24,boxstyle="round,pad=1,rounding_size=4",
                                    fc=WASH,ec=color,lw=1))
        label(ax,365,y,rf"$\widehat X_{i}=(w_{i}h+b_{i})_+$",color,10)
    save(ax,"model")


def chambers():
    ax = canvas(146)
    for j,(name,code,h) in enumerate([("Mixed","++−−",.8),("Common","++−+",.3),
                                       ("Affine","++++",-.1)]):
        x,y,w = 34+148*j,25,87
        label(ax,x+w/2,136,name,bold=True,size=10)
        ax.add_patch(Rectangle((x,y),w,w,fc="#D9EEE9",ec="none"))
        if h>0:
            end = min(h/.6,1)
            pts = [(x,y+w),(x,y+w*(1-h)),(x+end*w,y+w*(1-h+.6*end)),(x+end*w,y+w)]
            ax.add_patch(Polygon(pts,fc="#FAE8DB",ec=RED,lw=.6,hatch="////"))
            line(ax,*pts[1],*pts[2],RED,1.4)
        ax.add_patch(Rectangle((x,y),w,w,fill=False,ec=INK,lw=1))
        for k,sgn in enumerate(code):
            label(ax,x+(w+16)*(k%2)-8,y+w*(k//2),sgn,INK,10,bold=True)
        label(ax,x+w/2,10,rf"$b/t={1-h:.1f}$",GRAY)
    save(ax,"chambers")


def alternatives():
    ax = canvas(110)
    for i,title in enumerate(["Axis only", "Continuous approach", "Coexistence"]):
        x=16+149*i
        label(ax,x+55,100,title,bold=True)
        arrow(ax,x,23,x,85,GRAY)
        arrow(ax,x,23,x+119,23,GRAY)
        label(ax,x-8,81,"$t$")
        label(ax,x+115,11,r"$\lambda$")
        cut = x if i==0 else x+76
        label(ax,cut+7 if i==0 else cut,10,"$C=0$" if i==0 else "$C$")
        if i:
            line(ax,cut,23,cut,82,GRID,.9,"--")
            end=23 if i==1 else 54
            line(ax,x,76,cut,end,RED,2)
            mark(ax,x,76,RED,filled=False)
            if i==2:
                mark(ax,cut,end,RED,"D")
        line(ax,cut,23,x+109,23,INK,2.2)
        mark(ax,cut,23,INK,"D" if i==2 else "o",i!=0)
    save(ax,"thresholds")

def segment(ax,x,y,end,color,left=True,right=True,style="-"):
    line(ax,x,y,end,y,color,2.1,style)
    for pos,included in [(x,left),(end,right)]:
        mark(ax,pos,y,color,filled=included)


def slice_plot(points):
    ax=canvas(186)
    left,right=137,431
    cuts=[left+(right-left)*v for v in points]
    s0,s2,sx,sb=cuts
    label(ax,3,172,"Sparsity  $S$",bold=True,align="left")
    for x,title,value in zip([left,*cuts,right],
                             ["0","$S_0$","$S_2$","$S_x$","$S_B$","1"],
                             [None,*points,None]):
        line(ax,x,12,x,148)
        label(ax,x,174,title,size=10)
        if value is not None:
            label(ax,x,159,f"{value:.4f}",GRAY,8)
    rows=[("Balanced near zero",TEAL),("Interior exchange",INK),
          ("Balanced at $C$",TEAL),("Unequal at $C$",RED),("Continuous at $C$",INK)]
    for i,(name,color) in enumerate(rows):
        y=134-i*29
        label(ax,3,y,name,color,9,"left")
        line(ax,left,y,right,y,WASH,3)
    segment(ax,s2,134,right,TEAL,False,False,"--")
    for a,b in [(s2,sx),(sb,right)]:
        segment(ax,a,105,b,INK,False,False)
    segment(ax,sx,76,sb,TEAL,True,True,"--")
    segment(ax,left,47,s0,RED,False,False,":")
    segment(ax,sb,47,right,RED,True,False,":")
    segment(ax,s0,18,sx,INK,True,False)
    save(ax,"equal-slice")


def rays(first, second):
    ax=canvas(258)
    left,right=95,429
    for i,(title,limit,step,base) in enumerate([
            ("A    S = 3/5     I = 9/10",.032,.005,156),
            ("B    S = 3/10     I = 99999/100000",.015,.003,15)]):
        dot=lambda v: left+(right-left)*v/limit
        label(ax,3,base+(92 if i==0 else 106),title,align="left",bold=True,size=9.5)
        for k in range(7 if i==0 else 6):
            x=dot(step*k)
            line(ax,x,base+11,x,base+(63 if i==0 else 79),GRID,.5)
            label(ax,x,base+1,"0" if k==0 else f"{step*k:.3f}",GRAY,8)
        label(ax,3,base+1,r"Penalty  $\lambda$",GRAY,8.5,"left")
        c=dot(first if i==0 else second[2])
        y=base+23
        label(ax,3,y,"First axis",INK,9,"left")
        line(ax,c,y,right-6,y,INK,2.1)
        arrow(ax,right-10,y,right+5,y)
        mark(ax,c,y,INK,"D" if i==0 else "o")
        line(ax,c,y,c,base+(67 if i==0 else 84),GRAY,.8,"--")
        label(ax,c,base+(77 if i==0 else 92),f"C  {first if i==0 else second[2]:.7f}",INK,8.5)
        if not i:
            label(ax,3,y+30,"Both features",RED,9,"left")
            line(ax,left,y+30,c,y+30,RED,2,":")
            mark(ax,left,y+30,RED,filled=False)
            mark(ax,c,y+30,RED,"D")
        else:
            t,a=map(dot,second[:2])
            label(ax,3,y+48,"Higher ratio",RED,9,"left")
            label(ax,3,y+24,"Lower ratio",RED,9,"left")
            line(ax,left,y+48,t,y+48,RED,2)
            mark(ax,left,y+48,RED,filled=False)
            line(ax,t,y+24,c,y+24,RED,2,":")
            line(ax,t,y+24,t,y+48,GRAY,.8,"--")
            for offset in [24,48]:
                mark(ax,t,y+offset,RED,"D")
            mark(ax,c,y+24,RED,filled=False)
            mark(ax,a,y+24,INK,"^")
            line(ax,a,y+30,a,base+82,GRAY,.8,"--")
            label(ax,t+1,base+92,"T",RED,9)
            label(ax,a+2,base+92,r"$\alpha$",INK,10)
            label(ax,201,base+106,f"T  {second[0]:.7f}      α  {second[1]:.7f}",GRAY,8.5,"left")
    line(ax,3,140,439,140)
    save(ax,"penalty-rays")


if __name__=="__main__":
    points, first, second = events()
    OUT.mkdir(exist_ok=True)
    model()
    chambers()
    alternatives()
    slice_plot(points)
    rays(first,second)
    print("Five vector figures. S boundaries", points, "Ray cuts", first, second)

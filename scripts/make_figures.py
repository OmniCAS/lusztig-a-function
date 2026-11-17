#!/usr/bin/env python3
"""Draws the A2 figures of the sharp-bound pages into public/figures/ (SVG, no dependencies).

The six chambers of A2 sit around a point in the cyclic order e, s, st, sts, ts, t. The wall
between neighbours x and xr is the root x·α_r:
  e|s = α_s,  s|st = s·α_t = α_s+α_t,  st|sts = st·α_s = α_t,
  sts|ts = sts·α_t = −α_s,  ts|t = ts·α_s = −(α_s+α_t),  t|e = α_t.
So each of the three walls is a line through the centre, cutting the hexagon into two halves.

Usage: python3 scripts/make_figures.py
"""
import math
from pathlib import Path

OUT = Path(__file__).resolve().parent.parent / "public" / "figures"

# Chamber -> (start angle, end angle) in degrees, counterclockwise; e is on top.
SECTORS = {"e": (60, 120), "s": (120, 180), "st": (180, 240), "sts": (240, 300), "ts": (300, 360), "t": (0, 60)}
# Wall -> the two angles of its line. Each line is the boundary between the chambers listed above.
WALLS = {"αₛ": (120, 300), "αₜ": (60, 240), "αₛ+αₜ": (0, 180)}

INK, GRID, FILL, SIMPLE, OTHER, CARD = "#1f2937", "#94a3b8", "#ccfbf1", "#2563eb", "#ea580c", "#ffffff"
MATH = 'font-family="Georgia, \'Times New Roman\', serif" font-style="italic"'
TEXT = 'font-family="Georgia, \'Times New Roman\', serif"'


def point(cx, cy, r, deg):
    a = math.radians(deg)
    return cx + r * math.cos(a), cy - r * math.sin(a)


def region(cx, cy, r, chambers):
    """Polygon of a union of consecutive sectors (sampled arc)."""
    angles = sorted({a for c in chambers for a in range(SECTORS[c][0], SECTORS[c][1] + 1)})
    # Sectors may wrap around 0; order the angles starting after the gap.
    gaps = [(b - a, i) for i, (a, b) in enumerate(zip(angles, angles[1:] + [angles[0] + 360]))]
    start = (max(gaps)[1] + 1) % len(angles)
    ordered = angles[start:] + [a + 360 for a in angles[:start]]
    pts = [(cx, cy)] + [point(cx, cy, r, a) for a in ordered]
    return " ".join(f"{x:.1f},{y:.1f}" for x, y in pts)


def hexagon(cx, cy, r, shaded, walls_style, labels=None, wall_labels=True, label_at=None):
    out = [f'<polygon points="{region(cx, cy, r, shaded)}" fill="{FILL}" stroke="none"/>']
    out.append(f'<circle cx="{cx}" cy="{cy}" r="{r}" fill="none" stroke="{GRID}" stroke-width="1"/>')
    for name, (a, b) in WALLS.items():
        x1, y1 = point(cx, cy, r, a)
        x2, y2 = point(cx, cy, r, b)
        out.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{GRID}" stroke-width="1"/>')
    for (angle, colour) in walls_style:  # thick boundary rays
        x, y = point(cx, cy, r, angle)
        out.append(f'<line x1="{cx}" y1="{cy}" x2="{x:.1f}" y2="{y:.1f}" stroke="{colour}" stroke-width="4" stroke-linecap="round"/>')
    if wall_labels:
        for name, (a, _) in WALLS.items():
            x, y = point(cx, cy, r + 16, a)
            anchor = "start" if math.cos(math.radians(a)) > 0.2 else "end" if math.cos(math.radians(a)) < -0.2 else "middle"
            out.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" text-anchor="{anchor}" font-size="14" fill="{GRID}" {MATH}>{name}</text>')
    for c, (a, b) in SECTORS.items():
        angle, frac = (label_at or {}).get(c, ((a + b) / 2, 0.62))
        x, y = point(cx, cy, r * frac, angle)
        text = (labels or {}).get(c, c)
        weight = ' font-weight="bold"' if c in shaded else ""
        out.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" text-anchor="middle" font-size="16" fill="{INK}"{weight} {MATH}>{text}</text>')
    return "\n".join(out)


def svg(width, height, body, title):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}" role="img">\n'
            f'<title>{title}</title>\n'
            f'<rect x="0.5" y="0.5" width="{width - 1}" height="{height - 1}" rx="10" fill="{CARD}" stroke="#e5e7eb"/>\n'
            f'{body}\n</svg>\n')


def cone_boundaries():
    """C(s) = {e,t,ts}: boundary is the whole line α_s. C(st) = {e,s}: boundary rays α_t and α_s+α_t."""
    left = hexagon(170, 165, 100, {"e", "t", "ts"}, [(120, SIMPLE), (300, SIMPLE)])
    right = hexagon(500, 165, 100, {"e", "s"}, [(60, SIMPLE), (180, OTHER)])
    captions = f'''
<text x="170" y="34" text-anchor="middle" font-size="16" fill="{INK}" {MATH}>C(s) = {{e, t, ts}}</text>
<text x="170" y="300" text-anchor="middle" font-size="15" fill="{SIMPLE}" {MATH}>∂C(s) = {{αₛ}}</text>
<text x="500" y="34" text-anchor="middle" font-size="16" fill="{INK}" {MATH}>C(st) = {{e, s}}</text>
<text x="500" y="300" text-anchor="middle" font-size="15" {MATH}><tspan fill="{INK}">∂C(st) = {{</tspan><tspan fill="{SIMPLE}">αₜ</tspan><tspan fill="{INK}">, </tspan><tspan fill="{OTHER}">αₛ+αₜ</tspan><tspan fill="{INK}">}}</tspan></text>'''
    return svg(670, 320, left + "\n" + right + captions, "A2: the cones C(s) and C(st) and their boundaries")


def short_argument():
    """The move of the short argument in C(s): d = ts touches α_s; the room is W; c = e touches α_s."""
    cx, cy, r = 200, 165, 100
    body = [hexagon(cx, cy, r, {"e", "t", "ts"}, [(120, SIMPLE), (300, SIMPLE)],
                    labels={"ts": "d = ts", "e": "c = e"}, wall_labels=True,
                    label_at={"e": (78, 0.6), "ts": (332, 0.66)})]
    # Where d and c touch the wall α_s.
    for angle in (120, 300):
        x, y = point(cx, cy, r * 0.9, angle)
        body.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="5" fill="{SIMPLE}"/>')
    # The path from d to c inside the room: through t.
    p0 = point(cx, cy, r * 0.5, 345)
    p1 = point(cx, cy, r * 0.62, 25)
    p2 = point(cx, cy, r * 0.42, 70)
    body.append(f'<defs><marker id="arrow" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">'
                f'<path d="M0,0 L10,5 L0,10 z" fill="{OTHER}"/></marker></defs>')
    body.append(f'<path d="M{p0[0]:.1f},{p0[1]:.1f} Q{p1[0] + 12:.1f},{p1[1]:.1f} {p2[0]:.1f},{p2[1]:.1f}" fill="none" stroke="{OTHER}" stroke-width="2.5" '
                f'stroke-dasharray="6 4" marker-end="url(#arrow)"/>')
    body.append(f'''
<text x="{cx}" y="34" text-anchor="middle" font-size="16" fill="{INK}" {MATH}>C = C(s),  ∂C = {{αₛ}}</text>
<text x="{cx}" y="300" text-anchor="middle" font-size="15" fill="{INK}" {MATH}>γ = d·αₜ = αₛ = c·αₛ</text>''')
    return svg(400, 320, "\n".join(body), "A2: the short argument moves d = ts to c = e, both against the wall α_s")


# Lusztig's reduction 14.4–14.14 (Hecke algebras with unequal parameters): each conclusion with the
# statements it is deduced from. P̃ (14.3) is an auxiliary statement that can fail for unequal
# parameters. All rows are proved in Lean and certified (green); they are implications, and their
# premises are not proved. ADDED lists premises that the Lean statement adds to the book's list: the
# argument of 14.13 uses P7, which the book does not list (drawn as a hollow dot).
REDUCTION = {
    "P4": ["P̃"], "P5": ["P1", "P3"], "P6": ["P2", "P3"], "P7": ["P2", "P3", "P4", "P5"], "P8": ["P7"],
    "P9": ["P̃", "P4", "P8"], "P10": ["P9"], "P11": ["P4", "P9", "P10"], "P12": ["P3", "P4", "P8"],
    "P13": ["P̃", "P2", "P3", "P4", "P6", "P7", "P8"], "P14": ["P6", "P13"],
}
ADDED = {"P13": ["P7"]}
ORDER = ["P4", "P5", "P6", "P7", "P8", "P9", "P10", "P11", "P12", "P13", "P14"]  # 14.4 ... 14.14
PREMISES = ["P1", "P2", "P3", "P̃", "P4", "P5", "P6", "P7", "P8", "P9", "P10", "P13"]
GREEN = "#15803d"
PROVED = set(ORDER)  # 14.4–14.14, all certified


def reduction():
    """A matrix: one row per conclusion (Lusztig 14.4–14.14), one column per premise."""
    left, top, cw, rh = 110, 62, 44, 30
    width, height = left + cw * len(PREMISES) + 24, top + rh * len(ORDER) + 20
    out = []
    for j, premise in enumerate(PREMISES):
        x = left + cw * j + cw / 2
        colour = OTHER if premise == "P̃" else INK
        if premise == "P̃":
            out.append(f'<rect x="{x - cw / 2 + 3:.1f}" y="{top - 34}" width="{cw - 6}" height="{rh * len(ORDER) + 34}" rx="6" fill="#fff7ed"/>')
        out.append(f'<text x="{x:.1f}" y="{top - 14}" text-anchor="middle" font-size="14" fill="{colour}" {TEXT}>{premise}</text>')
    for i, conclusion in enumerate(ORDER):
        y = top + rh * i + rh / 2
        colour = GREEN if conclusion in PROVED else INK
        if conclusion in PROVED:
            out.append(f'<rect x="8" y="{y - rh / 2 + 2:.1f}" width="{width - 16}" height="{rh - 4}" rx="6" fill="#f0fdf4"/>')
        out.append(f'<text x="18" y="{y + 5:.1f}" font-size="13" fill="{GRID}" {TEXT}>14.{4 + i}</text>')
        out.append(f'<text x="{left - 14}" y="{y + 5:.1f}" text-anchor="end" font-size="14" fill="{colour}" font-weight="bold" {TEXT}>{conclusion}</text>')
        out.append(f'<line x1="{left}" y1="{y + rh / 2:.1f}" x2="{width - 16}" y2="{y + rh / 2:.1f}" stroke="#eef2f7"/>')
        for j, premise in enumerate(PREMISES):
            x = left + cw * j + cw / 2
            if premise in REDUCTION[conclusion]:
                dot = OTHER if premise == "P̃" else GREEN if conclusion in PROVED else INK
                if premise in ADDED.get(conclusion, []):
                    out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="5.5" fill="#ffffff" stroke="{dot}" stroke-width="2.5"/>')
                else:
                    out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="6.5" fill="{dot}"/>')
            elif premise == conclusion:
                out.append(f'<text x="{x:.1f}" y="{y + 5:.1f}" text-anchor="middle" font-size="13" fill="{GRID}" {TEXT}>·</text>')
    out.append(f'<text x="{left - 14}" y="{top - 14}" text-anchor="end" font-size="13" fill="{GRID}" {TEXT}>⇐</text>')
    return svg(int(width), int(height), "\n".join(out), "Lusztig's reduction 14.4–14.14: each conclusion and the statements it uses")


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "a2-cone-boundaries.svg").write_text(cone_boundaries(), encoding="utf-8")
    (OUT / "a2-short-argument.svg").write_text(short_argument(), encoding="utf-8")
    (OUT / "p1-p15-reduction.svg").write_text(reduction(), encoding="utf-8")
    print("wrote", ", ".join(p.name for p in sorted(OUT.glob("*.svg"))))

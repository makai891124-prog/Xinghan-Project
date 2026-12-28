"""绘制书中插图与八点换色实验用的 SVG。"""

from html import escape as esc
from math import atan2, cos, hypot, pi, sin

ink = "#143449"
sea = "#006c63"
orange = "#b7502d"
amber = "#edb553"
red = "#b64235"
blue = "#325ea0"
muted = "#496475"
linec = "#88a8aa"
faint = "#ccdcda"
light = "#f4f8f6"
mint = "#d1ede1"
gold = "#ffe8b8"
ice = "#dce9f7"
peach = "#f8d6c7"
white = "#ffffff"
cream = "#fff7e6"
lilac = "#e8dff7"
colors = {"A": sea, "B": blue, "C": amber, "D": orange, "?": white, "": ink}
fills = {"A": mint, "B": ice, "C": gold, "D": peach}
FIG = {}
H = {}


def fmt(n):
    return (f"{n:.2f}").rstrip("0").rstrip(".") if isinstance(n, (float, int)) else str(n)


def pt(p):
    return ",".join(fmt(x) for x in p)


def mid(a, b, r=0.5):
    return tuple(v + (w - v) * r for v, w in zip(a, b))


def polar(x, y, r, t):
    return (x + r * cos(t), y + r * sin(t))


def reg(x, y, r, n=5, ang=-pi / 2):
    return [polar(x, y, r, ang + j * 2 * pi / n) for j in range(n)]


def shift(p, x=0, y=0):
    return (p[0] + x, p[1] + y)


def move(a, b, s):
    return mid(a, b, s / (hypot(b[0] - a[0], b[1] - a[1]) or 1))


def attrs(**kv):
    return " ".join(
        k.replace("_", "-") + '="' + esc(fmt(v), quote=True) + '"'
        for k, v in kv.items()
        if v is not None
    )


class C:
    def __init__(self, h, w=600):
        self.h = h
        self.w = w
        self.out = []

    def el(self, tag, **kw):
        self.out.append(f"<{tag} {attrs(**kw)}/>")

    def add(self, markup):
        self.out.append(markup)

    def L(self, a, b, col=ink, w=2, dash=None):
        self.el(
            "line",
            x1=a[0],
            y1=a[1],
            x2=b[0],
            y2=b[1],
            stroke=col,
            stroke_width=w,
            stroke_dasharray=dash,
        )

    def R(self, x, y, width, h, fill=white, col="none", w=1, r=0):
        self.el(
            "rect", x=x, y=y, width=width, height=h, rx=r, fill=fill, stroke=col, stroke_width=w
        )

    def D(self, x, y, r=4, fill=ink, col="none", w=1):
        self.el("circle", cx=x, cy=y, r=r, fill=fill, stroke=col, stroke_width=w)

    def P(self, ps, fill="none", col=ink, w=2, dash=None, close=True):
        self.el(
            "polygon" if close else "polyline",
            points=" ".join(map(pt, ps)),
            fill=fill,
            stroke=col,
            stroke_width=w,
            stroke_dasharray=dash,
        )

    def chain(self, ps, col=ink, w=2, dash=None):
        self.P(ps, "none", col, w, dash, False)

    def path(self, d, col=ink, w=2, fill="none", dash=None):
        self.el("path", d=d, fill=fill, stroke=col, stroke_width=w, stroke_dasharray=dash)

    def T(self, x, y, s, sz=17, col=ink, weight=500, a="middle", halo=False):
        at = attrs(
            x=x,
            y=y + sz * 0.342,
            text_anchor=a,
            font_size=sz,
            fill=col,
            font_weight=weight,
            stroke=light if halo else None,
            stroke_width=4 if halo else None,
            paint_order="stroke" if halo else None,
        )
        self.out.append(f"<text {at}>{esc(str(s))}</text>")

    def A(self, a, b, col=sea, w=2.2, k=8, start=0, end=0):
        p = move(a, b, start)
        q = move(b, a, end)
        t = atan2(q[1] - p[1], q[0] - p[0])
        self.L(p, polar(*q, k * 0.6, t + pi), col, w)
        self.P([q, polar(*q, k, t + pi - 0.48), polar(*q, k, t + pi + 0.48)], col, col, 1)

    def N(self, p, label="", cc="", r=14, sz=16):
        color = colors.get(cc, cc)
        tc = ink if color in (amber, white, light, mint, gold, peach, ice) else white
        self.D(*p, r, color, ink if color == white else white, 1.9)
        if label != "":
            self.T(*p, label, sz, tc, 700)

    def tag(self, x, y, label, fc=white, tc=ink, w=82, h=30, sz=16):
        self.R(x - w / 2, y - h / 2, w, h, fc, "none", 0, 5)
        self.T(x, y, label, sz, tc, 600)

    def brace(self, x0, x1, y, col=sea):
        self.chain([(x0, y - 6), (x0, y), (x1, y), (x1, y - 6)], col, 1.5)

    def link(self, ns, edges, col=ink, w=2):
        for i, j in edges:
            self.L(ns[i], ns[j], col, w)

    def grid(self, x, y, n, m, t, fill=white):
        self.R(x, y, n * t, m * t, fill)
        for i in range(n + 1):
            self.L((x + i * t, y), (x + i * t, y + m * t), faint, 1)
        for i in range(m + 1):
            self.L((x, y + i * t), (x + n * t, y + i * t), faint, 1)

    def div(self, x=300):
        self.L((x, 18), (x, self.h - 18), faint, 1.25)

    def svg(self, title=""):
        return (
            f'<svg viewBox="0 0 {self.w} {self.h}" xmlns="http://www.w3.org/2000/svg" role="img" aria-label="{esc(title, quote=True)}" style="font-family:Arial,Microsoft YaHei,Segoe UI Symbol,sans-serif;stroke-linecap:round;stroke-linejoin:round">'
            + "".join(self.out)
            + "</svg>"
        )

    def save(self, key):
        FIG[key] = self
        H[key] = self.h


def nodegraph(c, ps, es, labs=None, cc=None, r=15, sz=16):
    c.link(ps, es, ink, 2.5)
    for i, p in enumerate(ps):
        c.N(p, labs[i] if labs is not None else "", cc[i] if cc is not None else "", r, sz)


def pairArrow(c, y, x=300):
    c.A((x - 25, y), (x + 25, y), sea, 2.5, 10)


def tick(c, x, y, ok=True, k=8):
    if ok:
        c.chain([(x - k, y), (x - k * 0.32, y + k * 0.68), (x + k, y - k * 0.82)], sea, 3)
    else:
        c.L((x - k * 0.8, y - k * 0.8), (x + k * 0.8, y + k * 0.8), orange, 2.2)
        c.L((x - k * 0.8, y + k * 0.8), (x + k * 0.8, y - k * 0.8), orange, 2.2)


def triMap(c, x, y, s=1, labels=True):
    a, b, d = [(x + u * s, y + v * s) for u, v in [(0, -96), (-120, 104), (120, 104)]]
    e, f, g = [(x + u * s, y + v * s) for u, v in [(0, -16), (-40, 64), (40, 64)]]
    for ps, clr in zip(
        [[a, b, f, e], [a, e, g, d], [f, b, d, g], [e, f, g]], [mint, ice, gold, peach]
    ):
        c.P(ps, clr, ink, 2)
    if labels:
        for u, v, l in [(-41, 18, "甲"), (41, 18, "乙"), (0, 84, "丙"), (0, 34, "丁")]:
            c.T(x + u * s, y + v * s, l, 17, ink, 700)
    return (a, b, d, e, f, g)


def crossaxes(c, o, ends, col=muted):
    c.A((ends[0], o[1]), (ends[1], o[1]), col, 1.6, 7)
    c.A((o[0], ends[3]), (o[0], ends[2]), col, 1.6, 7)


def dotline(c, xs, y, cc=sea):
    c.L((min(xs), y), (max(xs), y), linec, 2)
    for i, x in enumerate(xs):
        c.D(x, y, 6.7, cc, white, 1.3)
        c.T(x, y + 22, str(i), 15, ink, 600)


def demoEight(src, row=0, step=0, h=278):
    c = C(h)
    pts = [
        (95, 78),
        (300, 27),
        (505, 78),
        (450, h - 31),
        (150, h - 31),
        (224, 98),
        (376, 98),
        (300, h * 0.65),
    ]
    es = [(i, (i + 1) % 5) for i in range(5)] + [
        (5, 6),
        (6, 7),
        (5, 7),
        (0, 5),
        (1, 5),
        (1, 6),
        (2, 6),
        (7, 0),
        (7, 2),
        (7, 3),
        (7, 4),
    ]
    c.P(pts[:5], white, faint, 2)
    c.P(pts[5:], mint, "none", 0)
    c.link(pts, es, muted, 2.4)
    rows = [["ABACDCDB", "CBACDADB", "CBDCDDAB"], ["ABACDDCB", "CBACDDCB", "CBDCDDCB"]]
    letters = rows[row][step] if src else "ABACD???"
    act = [[[], [0, 5], [2, 6, 5]], [[], [0], [2]]][row][step]
    for i, ((x, y), t, l) in enumerate(zip(pts, letters, "pqrstxyz")):
        if i in act:
            c.D(x, y, 24, gold, orange, 2)
        c.N((x, y), t, t, 18, 18)
        dx, dy = [(-33, -2), (33, 0), (33, -2), (34, 0), (-34, 0), (-21, -22), (21, -22), (29, 9)][
            i
        ]
        c.T(x + dx, y + dy, l, 19, ink, 700, halo=True)
    return c


# 第 1 章。每幅图的 save 参数对应文稿中 @ 后面的图名。
c = C(178)
for j, (name, labels) in enumerate([("一盏灯", ["①", "", "①"]), ("两盏灯", ["①", "", "②"])]):
    y = 62 + 70 * j
    c.T(72, y, name, 17, ink, 600)
    for i in range(3):
        x = 188 + i * 149
        if j == 0:
            c.T(x, 20, "第 " + "123"[i] + " 秒", 14, muted)
        lit = i != 1
        c.D(x, y, 23, gold if lit else "#e3ebea")
        c.D(x, y, 15, amber if lit else "#c1cfce", white, 1.5)
        if lit:
            for t in range(8):
                c.L(polar(x, y, 21, t * pi / 4), polar(x, y, 26, t * pi / 4), orange, 1.7)
            c.T(x, y, "1" if labels[i] == "①" else "2", 16, ink, 700)
        else:
            c.T(x, y, "暗", 14, ink, 500)
c.save("story")

c = C(224)
for i, x in enumerate([144, 456]):
    v = reg(x, 112, 84)
    p = [v[4], v[0], v[1], v[2], v[3]]
    c.P(p, white, ink, 2.6)
    for q in p:
        c.L((x, 112), q, muted, 1.8)
    for j, (q, t) in enumerate(zip(p, "ABACD" if not i else "ADACD")):
        if j == 1:
            c.D(*q, 23, gold, orange, 1)
        c.N(q, t, t, 17, 18)
    c.N((x, 112), "B" if i else "?", "B" if i else "?", 19, 19)
    c.T(x, 209, ["外圈用齐四色", "留给中心 B"][i], 16, sea, 600)
pairArrow(c, 108)
c.T(300, 86, "B 换成 D", 15, ink, 600)
c.save("warm")

c = C(153)
c.R(39, 58, 522, 51, gold, "#ddbf84", 1.3, 4)
for j in range(51):
    x = 50 + 10 * j
    c.L(
        (x, 58),
        (x, 58 + (21 if j % 10 == 0 else (14 if j % 5 == 0 else 7))),
        muted,
        1.3 if j % 5 else 1.8,
    )
    if not j % 10:
        c.T(x, 92, str(j // 10), 17, ink, 600)
c.D(350, 58, 5.7, red, white, 1)
c.A((350, 30), (350, 51), red, 1.5, 6)
c.T(350, 17, "P", 18, red, 700)
c.brace(50, 350, 119)
c.T(200, 136, "3 厘米", 16, sea, 600)
c.T(497, 134, "1 处标记", 16, muted, 600)
c.save("ruler")

c = C(181)
for i, (a, b, t) in enumerate(
    [(0, 1, "1"), (0, 0.5, "1/2"), (0.25, 0.5, "1/4"), (0.25, 0.375, "1/8")]
):
    y = 37 + 35 * i
    c.T(42, y, str(i + 1), 16, muted, 600)
    c.R(82, y - 6, 408, 12, "#e1eaea", "none", 0, 2)
    c.R(82 + 408 * a, y - 7, 408 * (b - a), 14, sea, "none", 0, 2)
    c.D(218, y, 4.3, "#102b3c", white, 1.2)
    c.T(542, y, t, 17, ink, 600)
for x, t in [(82, "0"), (218, "1/3"), (490, "1")]:
    c.T(x, 14, t, 15, ink, 600)
c.T(542, 13, "长度", 14, muted)
c.L((218, 24), (218, 158), ink, 1.1, "3 4")
c.save("nested")

c = C(141)
c.T(300, 20, "五处标记", 16, sea, 600)
for i in range(4):
    x = 54 + 123 * i
    c.R(x, 52, 123, 27, [mint, gold][i % 2])
    c.T(x + 61.5, 65, "1/4", 16, ink, 600)
for i, t in enumerate(["0", "1/4", "1/2", "3/4", "1"]):
    x = 54 + 123 * i
    c.L((x, 46), (x, 84), ink, 1.7)
    c.D(x, 46, 4.4, ink)
    c.T(x, 98, t, 16, ink)
c.brace(54, 546, 113)
c.T(300, 128, "四段间隔", 15, sea, 600)
c.save("gaps")

c = C(180)
for j, d in enumerate(["1276", "5832", "8415", "0939"]):
    y = 26 + 34 * j
    c.T(51, y, "第 " + str(j + 1) + " 行", 15, muted)
    c.T(107, y, "0.", 19, ink, 600)
    for i, digit in enumerate(d):
        x = 143 + i * 45
        if i == j:
            c.R(x - 15, y - 14, 30, 28, gold, "none", 0, 4)
        c.T(x, y, digit, 19, ink, 700 if i == j else 500)
    c.T(320, y, "…", 19, muted)
c.A((349, 78), (389, 78), sea, 2)
c.T(480, 44, "逐位改写", 16, muted)
c.T(480, 78, "0. 2 1 2 1 …", 23, sea, 700)
c.T(480, 114, "1 变 2，其他变 1", 15, muted)
c.T(195, 161, "取斜线上的 1、8、1、9", 15, sea, 600)
c.save("diagonal")

c = C(142)
for j, ps in enumerate([[112, 220, 328, 436, 544], [112, 168, 322, 390, 544]]):
    y = [35, 97][j]
    c.T(54, y, ["等距", "不等距"][j], 16, muted)
    c.L((105, y), (553, y), ink, 2)
    for i, x in enumerate(ps):
        c.D(x, y, 13, sea if not j else blue, white, 1.5)
        c.T(x, y, i, 15, white, 700)
    c.brace(ps[1], ps[2], y + 22, orange)
c.save("beads")

c = C(165)
for j, (cx, x, y, n, m) in enumerate([(132, 90, 45, 3, 2), (438, 354, 21, 6, 4)]):
    for i in range(n):
        for k in range(m):
            c.R(
                x + i * 28,
                y + k * 28,
                28,
                28,
                [mint, ice, gold, peach][i // 3 + 2 * (k // 2)],
                white,
                1.3,
            )
    c.R(x, y, n * 28, m * 28, "none", sea, 1.8)
    c.T(cx, 146, ["3 × 2", "6 × 4"][j], 17, ink, 600)
    c.T(x - 18, y + 14 * m, m, 15, sea, 600)
    c.T(cx, y - 10, n, 15, sea, 600)
pairArrow(c, 74, 274)
c.save("rect")

c = C(156)
for j, (t, r, col, fc) in enumerate([("长方形", 0.5817, sea, mint), ("圆盘", 0.4858, blue, ice)]):
    y = 55 + 57 * j
    c.T(65, y, t, 17, ink, 600)
    c.R(135, y - 13, 395, 26, fc, "none", 0, 3)
    c.R(135, y - 13, 395 * r, 26, col, "none", 0, 3)
    c.T(135 + 395 * r - 13, y, str(round(100 * r, 2)) + "%", 16, white, 600, "end")
    c.T(555, y, "100", 15, muted)
c.T(135, 18, "距离为 2 时还剩多少", 15, muted, 500, "start")
c.T(531, 18, "原值", 15, muted)
c.save("charge")

c = C(155)
for j, (chars, cc) in enumerate([("ABA", "ABA"), ("XYX", "DCD")]):
    y = 45 + j * 65
    c.T(50, y, "纸条" + ("一" if j == 0 else "二"), 16, muted)
    for i, (t, a) in enumerate(zip(chars, cc)):
        c.N((133 + 69 * i, y), t, a, 19, 19)
c.A((316, 78), (368, 78), sea, 2.4)
c.T(462, 39, "同一份关系", 16, muted)
for i, t in enumerate(["甲", "乙", "甲"]):
    c.N((404 + 64 * i, 85), t, "?" if i == 1 else "A", 18, 16)
c.brace(404, 532, 119)
c.T(468, 136, "首尾相同", 15, sea, 600)
c.save("word")


# 第 2 章。每幅图的 save 参数对应文稿中 @ 后面的图名。
c = C(186)
for i, (x, y) in enumerate([(0, 0), (1, 0), (1, 1), (0, 1)]):
    xx = 74 + 78 * x
    yy = 15 + 78 * y
    c.R(xx, yy, 78, 78, [mint, ice, peach, gold][i], ink, 2)
    c.T(xx + 39, yy + 39, "甲乙丙丁"[i], 18, ink, 600)
p = [(399, 41), (504, 41), (504, 146), (399, 146)]
nodegraph(c, p, [(0, 1), (1, 2), (2, 3), (3, 0)], "甲乙丙丁", "ABDC", 19, 17)
pairArrow(c, 94)
c.save("map")

c = C(219)
triMap(c, 146, 104, 0.93)
p = [(372, 70), (535, 70), (454, 190), (454, 111)]
nodegraph(c, p, [(i, j) for j in range(4) for i in range(j)], "甲乙丙丁", "ABCD", 18, 17)
pairArrow(c, 109, 289)
c.T(454, 27, "六条边", 16, muted)
c.save("four")

c = C(128)
v = [(73, 94), (150, 28), (227, 94)]
c.L(v[2], v[0], red, 3.5)
c.L(v[0], v[1], ink, 2)
c.L(v[1], v[2], ink, 2)
for i, p in enumerate(v):
    c.N(p, "010"[i], "ABA"[i], 16)
tick(c, 150, 94, False, 8)
c.T(390, 48, "沿两条边走　0 → 1 → 0", 17, ink, 600)
c.T(390, 82, "第三条边两头都是 0", 17, red, 600)
c.save("odd")

c = C(183)
v = [(127, 127), (302, 33), (477, 127)]
for i, (a, b) in enumerate(zip(v, v[1:] + v[:1])):
    c.A(a, b, ink, 2.5, 9, 25, 25)
    p = [(187, 55), (416, 55), (300, 146)][i]
    c.T(*p, ["翻 10", "翻 01", "翻 11"][i], 16, sea, 600)
for i, p in enumerate(v):
    c.N(p, ["00", "10", "11"][i], "ABC"[i], 21, 17)
for p, t in [((87, 127), "A"), ((343, 32), "B"), ((517, 127), "C")]:
    c.T(*p, t, 19, ink, 700)
c.save("xor")

c = C(161)
for j, x in enumerate([155, 446]):
    v = [(x - 79, 33), (x + 79, 33), (x + 79, 128), (x - 79, 128)]
    if not j:
        v[1], v[2] = v[2], v[1]
    nodegraph(c, v, [(0, 1), (1, 2), (2, 3), (3, 0)], "1234", "ABAB", 16, 16)
    if not j:
        c.D(x, 80.5, 5.5, light, red, 1.8)
pairArrow(c, 81)
c.save("plane")

c = C(169)
p = reg(155, 89, 67)
nodegraph(
    c,
    p,
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (1, 4)],
    "23223",
    ["A", "B", "A", "A", "B"],
    15,
    16,
)
c.T(400, 44, "各点的度数", 16, muted)
c.T(400, 85, "2 ＋ 3 ＋ 2 ＋ 2 ＋ 3", 20, ink, 600)
c.T(400, 125, "＝ 12 ＝ 2 × 6", 19, sea, 600)
c.save("degree")

c = C(178)
p = [(70, 89), (230, 89), (150, 27), (150, 151)]
c.link(p, [(0, 2), (1, 2), (0, 3), (1, 3)], muted, 2.2)
c.L(p[0], p[1], orange, 4)
for i in range(4):
    c.N(p[i], "xyab"[i], "DDBB"[i], 16)
pairArrow(c, 88)
p = [(451, 89), (451, 27), (451, 151)]
nodegraph(c, p, [(0, 1), (0, 2)], ["xy", "a", "b"], "ABB", 17, 16)
c.T(532, 89, "合成一点", 15, sea, 600)
c.save("contract")

c = C(177)
for j, (labs, y) in enumerate([("x·yurR", 55), ("y·xurR", 128)]):
    p = [(119 + 80 * i, y) for i in range(6)]
    c.T(54, y, ["原次序", "倒读前段"][j], 15, muted)
    c.chain(p, muted, 2.5)
    if j == 0:
        c.path("M119 50 Q239 -33 359 50", orange, 2.6)
    else:
        c.L(p[2], p[3], orange, 3)
    for i, (r, t) in enumerate(zip(p, labs)):
        if t == "·":
            c.tag(*r, "…", light, muted, 32, 21, 19)
        else:
            c.N(r, t, "A" if t == "x" else "B" if t == "y" else "D" if t == "u" else "?", 14, 16)
    c.T(560, y, "…", 19, muted)
c.T(239, 34, "跳边", 14, orange, 600)
c.brace(417, 557, 151, sea)
c.T(487, 165, "同一尾段", 14, sea)
c.save("chord")

c = C(168)
for j, x in enumerate([151, 456]):
    p = [(x - 82, 90), (x + 82, 90), (x - 51, 28), (x + 51, 28), (x, 141), (x, 90)]
    if not j:
        for i in range(5):
            c.L(p[i], p[5], orange if i < 2 else muted, 3 if i < 2 else 2)
        c.link(p, [(0, 2), (1, 3), (0, 4), (1, 4)], linec, 1.8)
        for i, t in enumerate("ab123v"):
            c.N(p[i], t, "AA???D"[i], 15)
    else:
        for i in range(2, 5):
            c.L(p[i], p[5], muted, 2)
            c.N(p[i], str(i - 1), "?", 15)
        c.N(p[5], "abv", "A", 22, 14)
        c.T(545, 90, "共用色", 15, sea, 600)
pairArrow(c, 87)
c.save("merge")

c = C(151)
for x, t in [(257, "第一对同色"), (451, "第二对同色")]:
    c.T(x, 21, t, 16, ink, 600)
for j, t in enumerate(["涂法甲", "涂法乙"]):
    y = 63 + j * 50
    c.T(94, y, t, 16, muted, 600)
    for i, x in enumerate([257, 451]):
        c.R(x - 91, y - 22, 182, 43, mint if i == j else white, "none", 0, 4)
        tick(c, x, y, i == j)
c.save("quant")


# 第 3 章。每幅图的 save 参数对应文稿中 @ 后面的图名。
c = C(182)
for j, y in enumerate([48, 135]):
    p = [(126, y), (204, y), (282, y), (380, y), (461, y), (536, y)]
    c.T(52, y, ["换之前", "换之后"][j], 15, ink, 500)
    c.R(95, y - 31, 218, 62, mint, "#85bfaf", 1.6, 25)
    for k in range(5):
        c.L(p[k], p[k + 1], muted, 2.4, "5 6" if k in (2, 3) else None)
    for q, t in zip(p, ["BCBACB", "CBCACB"][j]):
        c.N(q, t, t, 17, 17)
c.A((204, 82), (204, 101), sea, 2.1, 6)
c.save("swap")
demoEight(False, h=249).save("eight")

c = C(191)
for j, x in enumerate([151, 448]):
    a = reg(x, 87, 68)
    p = [a[4], a[0], a[1], a[2], a[3]]
    c.P(p, white, muted, 1.8)
    c.L(p[0], p[3], sea, 3)
    if j:
        c.L(p[1], p[4], red, 3)
    for i, q in enumerate(p):
        c.N(q, "pqrst"[i], "?" if i == 2 else ("A" if i in (0, 3) else "D"), 14, 16)
    c.T(x, 171, ["一条路隔开两侧", "另一条路必须碰上它"][j], 15, ink, 600)
c.div()
c.save("cross")

c = C(261)
ctr = (156, 131)
ps = (
    reg(*ctr, 108)
    + reg(*ctr, 73, 5, -pi / 2 + pi / 5)
    + reg(*ctr, 39, 5, -pi / 2 + 2 * pi / 5)
    + [ctr]
)
es = []
for b in [0, 5, 10]:
    for i in range(5):
        es.append((b + i, b + (i + 1) % 5))
        if b < 10:
            es.extend([(b + i, b + 5 + i), (b + i, b + 5 + (i - 1) % 5)])
        else:
            es.append((b + i, 15))
c.link(ps, es, muted, 1.6)
for i in (0, 5, 10, 11):
    c.D(*ps[i], 16, gold, orange, 1.4)
for i, t in enumerate("0102323101023231"):
    c.N(ps[i], str(i), "ABCD"[int(t)], 13, 13)
c.T(335, 39, "第一步换这四点", 17, ink, 700, "start")
for i, (a, b) in enumerate([("0", "A"), ("5", "C"), ("10", "A"), ("11", "C")]):
    x = 350 + i * 63
    if i != 3:
        c.L((x, 91), (x + 63, 91), linec, 2.3)
    c.N((x, 91), a, b, 17, 16)
    c.T(x, 125, b + " → " + ("C" if b == "A" else "A"), 14, ink, 600)
c.L((334, 153), (558, 153), faint, 1.2)
for i, cc in enumerate("ABCD"):
    x = 350 + i * 63
    c.N((x, 187), cc, cc, 15, 15)
    c.T(x, 219, str(i), 15, muted, 600)
c.save("orbit")

c = C(150)
for i, (x, a, b) in enumerate(
    [(100, "a、v、b", "y、u、z"), (300, "合为一处", "y、u、z"), (500, "合为一处", "再合一处")]
):
    c.R(x - 70, 28, 140, 75, white, faint, 1.3, 6)
    c.T(x, 50, a, 17, sea if i else ink, 600)
    c.T(x, 82, b, 17, sea if i == 2 else ink, 600)
    c.T(x, 123, ["先检查条件", "在新图再检查", "给小图涂色"][i], 15, muted)
    if i < 2:
        c.A((x + 77, 51), (x + 123, 51), sea, 2)
        c.A((x + 123, 79), (x + 77, 79), orange, 2)
c.save("sew")


# 第 4 章。每幅图的 save 参数对应文稿中 @ 后面的图名。
c = C(150)
for j, y in enumerate([39, 110]):
    c.T(32, y, "甲乙"[j], 16, muted, 600)
    for k, x in enumerate([82, 381]):
        for i in range(2):
            c.L((x + i * 52, y), (x + 52 + i * 52, y), muted, 2)
        for i, t in enumerate(["BCBB", "CBCC"][j]):
            p = (x + 52 * i + (24 if i == 3 else 0), y)
            if not k:
                c.N(p, t, t, 16, 16)
            else:
                c.D(*p, 12, ink, white, 1)
    c.A((280, y), (337, y), sea, 2.3)
c.div(355)
c.save("masks")

c = C(143)
p = [(68, 34), (204, 34), (204, 108), (68, 108)]
for i in range(4):
    c.A(p[i], p[(i + 1) % 4], sea, 2.2, 8, 21, 21)
for j, t in enumerate(["00", "01", "11", "10"]):
    c.N(p[j], t, "A", 19, 15)
c.T(136, 71, "甲", 17, ink, 700)
c.div()
for i, (x, t, b) in enumerate(
    [(369, "00", "B"), (514, "11", "B"), (369, "01", "?"), (514, "10", "?")]
):
    y = 38 if i < 2 else 107
    if i < 2:
        c.path(f"M{x - 13} 27 c-30 -24 56 -24 27 0", blue, 1.9)
        c.A((x + 19, 18), (x + 11, 25), blue, 2.1, 6)
    c.N((x, y), t, b, 18, 15)
c.A((393, 102), (490, 102), sea, 2)
c.A((490, 113), (393, 113), sea, 2)
c.T(441, 56, "乙", 17, ink, 700)
c.save("machines")

c = C(132)
for j, x in enumerate([151, 451]):
    c.N((x - 78, 64), "x", "B", 18, 18)
    c.N((x + 78, 64), "y", "A", 18, 18)
    c.A((x - 51, 49), (x + 51, 49), sea if j else red, 2.5)
    c.A((x + 51, 78), (x - 51, 78), sea, 2.5)
    c.T(x, 27, "＋" if j else "−", 19, sea if j else red, 700)
    c.T(x, 99, "＋", 19, sea, 700)
    c.T(x, 117, ["甲　负圈", "乙　正圈"][j], 15, muted, 600)
c.div()
c.save("influence")

c = C(177)
p = [(62, 33), (262, 33), (262, 141), (62, 141)]
c.P([p[0], p[1], p[2]], mint, ink, 1.8)
c.P([p[0], p[2], p[3]], gold, ink, 1.8)
for i, t in enumerate("ABCD"):
    x, y = p[i]
    c.T(x + (-23 if i in [0, 3] else 23), y, t, 17, ink, 700)
    c.D(x, y, 4.5, ink)
    c.A(p[i], p[(i + 1) % 4], ink, 2.4, 8, 12, 13)
c.A((228, 111), (112, 48), sea, 3.1, 9)
c.A((99, 64), (215, 127), orange, 3.1, 9)
c.T(218, 67, "−5", 18, sea, 700)
c.T(103, 109, "＋5", 18, orange, 700)
c.T(438, 44, "公共边 AC", 18, ink, 600)
c.T(438, 83, "C → A　　−5", 17, sea, 600)
c.T(438, 113, "A → C　　＋5", 17, orange, 600)
c.T(438, 146, "正好相消", 16, muted)
c.save("tri")

c = C(144)
for y, t in [(27, "时刻"), (72, "角色"), (115, "是 D 吗")]:
    c.T(60, y, t, 15, muted, 600)
for i, t in enumerate("ADBCADBCAA"):
    x = 128 + i * 47
    c.T(x, 27, str(i), 15, muted)
    c.N((x, 72), t, t, 17, 17)
    c.T(x, 115, "1" if t == "D" else "0", 17, orange if t == "D" else ink, 600)
c.save("records")

c = C(174)
for i, cx in enumerate([146, 454]):
    pts = reg(cx, 72, 49)
    c.D(cx, 72, 49, white, faint, 2)
    for j, p in enumerate(pts):
        c.N(p, str(j), "A" if not j else "?", 13, 14)
    c.A((cx, 72), (cx, 40), sea, 2.2, 8)
    if i:
        c.path(f"M{cx + 27} 12 a66 66 0 1 1 -54 0", orange, 2)
        c.A((cx - 37, 18), (cx - 26, 11), orange, 2, 7)
        c.path(f"M{cx + 19} 12 a62 62 0 1 1 -37 0", orange, 1.5)
        c.A((cx - 25, 15), (cx - 17, 11), orange, 2, 6)
    c.T(cx, 157, ["没走　0 格", "两圈　＋10 格"][i], 16, ink, 600)
c.div()
c.save("clock")

c = C(172)
v = [(109, 36), (286, 36), (286, 137), (109, 137)]
for i, j, t in [(0, 1, sea), (0, 3, orange), (1, 2, orange), (3, 2, sea)]:
    c.A(v[i], v[j], t, 2.7, 9, 23, 23)
for i, t in enumerate(["00", "10", "11", "01"]):
    c.N(v[i], t, "?", 19, 16)
c.T(198, 18, "只翻 i", 15, sea, 600)
c.T(68, 87, "只翻 j", 15, orange, 600)
c.T(462, 52, "看 j　　0 → 5", 17, sea, 600)
c.T(462, 88, "看 i　　5 → 0", 17, orange, 600)
c.T(462, 128, "两道差相乘　−25", 17, ink, 700)
c.save("square")

c = C(141)
for j, col in enumerate([sea, orange]):
    y = 32 + 77 * j
    c.A((83, y), (201, 70), col, 3.4, 10, 10, 11)
    c.A((393, 70), (514, y), col, 3.4, 10, 11, 10)
    c.N((83, y), "甲乙"[j], "AD"[j], 16, 15)
    c.D(514, y, 8, col)
c.L((201, 70), (393, 70), ink, 5)
for x in [201, 297, 393]:
    c.D(x, 70, 9, ink, white, 2)
c.T(297, 36, "共享一段", 17, ink, 600)
c.T(297, 107, "三处记录各只有一份", 16, muted)
c.save("cuts")

c = C(182)
p = [(63, 134), (151, 31), (239, 134)]
c.P(p, mint, "none")
for j, col in enumerate([sea, orange, muted]):
    c.A(p[j], p[(j + 1) % 3], col, 2.3, 8, 18, 18)
    c.N(p[j], "rsz"[j], "?", 15, 16)
for x, y, t in [(82, 72, "＋1"), (217, 72, "−1"), (151, 151, "0")]:
    c.T(x, y, t, 17, ink, 600)
p = reg(451, 94, 64)
for j, t in enumerate(["0", "0", "1", "0", "1"]):
    a, b = p[j - 1], p[j]
    c.A(a, b, sea if t == "1" else muted, 2.2, 8, 16, 16)
    c.N(a, "pqrst"[j], "?", 14, 15)
    m = mid(a, b)
    m = move(m, (451, 94), -17)
    c.T(*m, t, 16, sea if t == "1" else ink, 700)
c.T(451, 94, "合计 2", 17, sea, 700)
c.div()
c.save("twoWeight")


# 第 5 章。每幅图的 save 参数对应文稿中 @ 后面的图名。
c = C(179)
for j, x in enumerate([151, 451]):
    a, b, d, e = (x - 80, 79), (x + 80, 79), (x, 21), (x, 136)
    c.P([a, d, b], gold, muted, 1.8)
    c.P([a, e, b], gold if j == 0 else peach, muted, 1.8)
    c.L(a, b, ink, 2.5)
    for q, t, l in zip([a, b, d, e], ["A", "B", "C", "CD"[j]], "xyzw"):
        c.N(q, t, t, 15, 15)
        dx = -27 if l == "x" else 27
        c.T(q[0] + dx, q[1], l, 17, ink, 600)
    c.T(x, 165, ["同色　C 和 C", "异色　C 和 D"][j], 15, muted, 600)
c.div()
c.save("faces")

c = C(147)
for ii, x in enumerate([148, 452]):
    for j, (lab, dx) in enumerate(zip(["0", "1", "2", "1" if ii else "0"], [-109, -35, 39, 113])):
        c.N(
            (x + dx, 70),
            lab,
            "A" if j == 0 or j == 3 and not ii else "D" if j == 3 else "?",
            16,
            16,
        )
        if j < 3:
            col = orange if ii and j == 2 else sea
            c.A((x + dx + 20, 70), (x + dx + 54, 70), col, 2, 7)
            c.T(x + dx + 37, 38, "−1" if ii and j == 2 else "＋1", 15, col, 600)
    c.T(x, 115, ["合计 3　读作 0", "合计 1　读作 1"][ii], 16, ink, 600)
c.div()
c.save("triple")

c = C(155)
p = [(74, 108), (150, 26), (226, 108)]
c.link(p, [(0, 1), (1, 2)], ink, 2.3)
c.L(p[0], p[2], red, 3.6)
for j, t in enumerate("010"):
    c.N(p[j], t, "ABA"[j], 15, 15)
tick(c, 150, 108, False)
p = [(386, 26), (511, 26), (511, 108), (386, 108)]
nodegraph(c, p, [(j, (j + 1) % 4) for j in range(4)], "0101", "ABAB", 15)
c.div()
c.T(150, 139, "三条边", 15, muted)
c.T(450, 139, "四条边", 15, muted)
c.save("parity")

c = C(196)
x0, y0, s = 60, 163, 43
c.grid(x0, y0 - 3 * s, 4, 3, s)
p = [(x0, y0), (x0 + 3 * s, y0 - s), (x0 + 4 * s, y0 - 3 * s), (x0 + s, y0 - 2 * s)]
c.P(p, ice, blue, 2)
c.P([p[0], p[1], p[3]], mint, sea, 2.5)
for i, t in enumerate(["O", "P", "", "Q"]):
    c.D(*p[i], 4, ink)
    if t:
        c.T(*shift(p[i], [-17, 17, 0, 0][i], [3, 9, 0, -18][i]), t, 17, ink, 600)
c.T(138, 116, "2.5", 16, sea, 700)
c.div(300)
x0 = 389
c.grid(x0, y0 - 2 * s, 3, 2, s)
c.R(x0, y0 - 2 * s, 3 * s, 2 * s, gold, orange, 2)
p = [(x0, y0), (x0 + 3 * s, y0 - s), (x0 + s, y0 - 2 * s)]
c.P(p, mint, sea, 2.5)
for x, y, t in [(401, 105, "1"), (493, 90, "1"), (470, 151, "1.5")]:
    c.T(x, y, t, 14, ink, 600)
c.T(450, 31, "从 3 × 2 里减", 16, muted, 600)
c.T(451, 119, "2.5", 16, sea, 600)
c.save("area")

c = C(153)
for j, x in enumerate([150, 450]):
    a = (x - 76, 24)
    b = (x + 15, 24)
    d = (x - 19, 108)
    c.P([a, b, d], mint, sea, 2)
    u, v = (b, d) if j == 0 else ((x + 40, 39), (x + 16, 107))
    w = (x + 84, 96)
    c.P([u, v, w], gold, orange, 2)
    if not j:
        c.L(b, d, ink, 4)
    for q in [a, b, d, u, v, w]:
        c.D(*q, 4.3, ink, white, 1)
    c.T(x, 135, ["有一条共边", "没有共边"][j], 16, muted, 600)
c.div()
c.save("independent")

c = C(150)
for j, x in enumerate([98, 300, 501]):
    if j == 0:
        c.D(x - 24, 62, 40, mint, sea, 2)
        c.D(x + 24, 62, 40, "none", orange, 2)
        c.D(x, 62, 6, red)
        c.T(x - 36, 61, "P", 18, sea, 700)
        c.T(x + 36, 61, "Q", 18, orange, 700)
    else:
        a, b = (x - 45, 63), (x + 45, 63)
        if j == 1:
            c.L(a, b, red, 3)
        for i, q in enumerate([a, b]):
            c.D(*q, 31, [mint, peach][i], [sea, orange][i], 2)
            c.T(*q, "PQ"[i], 18, [sea, orange][i], 700)
    c.T(x, 129, ["共点　冲突", "有边　冲突", "不接触　可拼"][j], 15, [orange, orange, sea][j], 600)
c.div(198)
c.div(401)
c.save("contact")


# 第 6 章。每幅图的 save 参数对应文稿中 @ 后面的图名。
c = C(211)
for j, x in enumerate([139, 439]):
    o = (x, 100)
    p = (x + 76, 75)
    c.grid(x - 100, 25, 8, 6, 25, white)
    if j:
        c.A((x - 71, 171), (x + 80, 20), sea, 2.2, 8)
        c.A((x + 71, 171), (x - 80, 20), blue, 2.2, 8)
        c.L((x + 50, 50), p, orange, 1.7, "4 3")
        c.L((x + 25, 125), p, orange, 1.7, "4 3")
    else:
        c.A((x - 100, 100), (x + 110, 100), sea, 2.2, 8)
        c.A((x, 175), (x, 14), blue, 2.2, 8)
        c.L((p[0], 100), p, orange, 1.7, "4 3")
        c.L((x, p[1]), p, orange, 1.7, "4 3")
    c.D(*o, 4.2, ink)
    c.D(*p, 5.6, red, white, 1)
    c.T(*shift(p, 13, -9), "P", 15, red, 700, halo=True)
    c.T(x, 192, "P 的读数　＋−" if j else "P 的读数　＋＋", 16, ink, 700)
c.div()
c.save("axes")

c = C(217)
triMap(c, 150, 101, 0.94, False)
x = 150

for i in range(3):
    p = (x - 9.4 * (i + 1), 104.76 + 18.8 * i)
    c.D(*p, 4.1, sea, white, 1.2)
    c.L(p, shift(p, -18, 0), sea, 1.2)
    c.T(*shift(p, -28, 0), str(i + 1), 14, sea, 700, halo=True)
c.path(
    "M 150 125 L153 131 L159 131 L154 135 L156 142 L150 138 L144 142 L146 135 L141 131 L147 131 Z",
    white,
    1.3,
    orange,
)
c.T(168, 135, "P", 15, ink, 700, halo=True)
for i, (x, y) in enumerate([(-1, 2), (-2, 0), (-3, -2)]):
    yy = 45 + i * 62
    c.N((347, yy), i + 1, "A", 14, 15)
    c.T(414, yy, "(" + str(x) + ", " + str(y) + ")", 17, ink, 600)
    c.A((459, yy), (491, yy), muted, 1.5, 7)
    c.tag(540, yy, "＋−" if i < 2 else "＋＋", ice if i < 2 else mint, ink, 66, 33, 17)
c.save("moving")

c = C(180)
c.grid(38, 22, 8, 5, 26)
crossaxes(c, (64, 152), (31, 257, 10, 161), ink)
c.R(90, 48, 104, 78, "none", linec, 1.4)
for i, (t, x, y) in enumerate(
    [("1", 64, 167), ("2", 90, 167), ("6", 194, 167), ("4", 47, 48), ("1", 47, 126)]
):
    c.T(x, y, t, 14, muted)
p = [(90, 102), (133, 48), (194, 69), (176, 102), (160, 126), (120, 107)]
c.P(p, mint, sea, 2.4)
c.D(64, 152, 5.3, red, white, 1.3)
c.T(372, 44, "原来的范围", 16, ink, 600)
c.T(483, 76, "横 2 到 6　纵 1 到 4", 16, muted)
c.T(372, 115, "以 (1,0) 为原点", 16, sea, 600)
c.T(483, 145, "横 1 到 5　纵 1 到 4", 16, sea, 600)
c.save("keep")

c = C(153)
for j, x in enumerate([35, 234, 433]):
    c.R(x, 13, 130, 105, "#dce5e6")
    c.R(x + 23, 13 + (j >= 1) * 16, 107 - (j >= 1) * 19, 85 - (j >= 1) * 16, white)
    if j == 2:
        c.P([(x + 68, 29), (x + 111, 29), (x + 111, 72)], "#dce5e6", "none", 0)
    c.chain([(x + 23, 13), (x + 23, 98), (x + 130, 98)], sea, 2.3)
    if j >= 1:
        c.chain([(x, 29), (x + 111, 29), (x + 111, 118)], blue, 2.2)
    if j == 2:
        c.L((x + 52, 13), (x + 130, 91), orange, 2.4)
    c.P([(x + 39, 73), (x + 51, 47), (x + 85, 61), (x + 90, 80), (x + 52, 87)], mint, sea, 1.8)
    c.T(x + 65, 136, ["第一架", "再加第二架", "再加第三架"][j], 15, muted)
    if j < 2:
        c.A((x + 145, 64), (x + 182, 64), linec, 2)
c.save("dual")

c = C(212)
for j, x in enumerate([69, 368]):
    u = 26

    def z(col, row, left=x, unit=u):
        return (left + col * unit, 174 - row * unit)

    c.grid(x, 18, 6, 6, u)
    if j:
        c.P([z(0, 0), z(6, 0), z(6, 2), z(2, 6), z(0, 6)], gold, orange, 2.1)
    c.P([z(*p) for p in [(0, 0), (6, 0), (6, 2), (2, 2), (2, 6), (0, 6)]], mint, sea, 2.2)
    for k in range(1, 6):
        m = min(6, 8 - k) if j else (6 if k <= 2 else 2)
        c.L(z(k, 0), z(k, m), "#a2c1b5", 0.8)
        c.L(z(0, k), z(m, k), "#a2c1b5", 0.8)
    c.L(z(0, 6), z(6, 0), ink, 1.6, "5 5")
    for q in [z(0, 6), z(6, 0)]:
        c.D(*q, 4.6, ink, white, 1.4)
    c.D(*z(3, 3), 5.5, red, white, 1)
    c.T(*shift(z(3, 3), 13, -10), "P", 16, red, 700, halo=True)
    c.T(x + 78, 194, ["原来的 L　20", "整块观察　28"][j], 16, ink, 600)
    if not j:
        c.T(x - 16, 18, "6", 14, muted)
        c.T(x + 171, 174, "6", 14, muted)
    else:
        c.T(*z(4.35, 2.75), "＋8", 14, orange, 700)
pairArrow(c, 95)
c.save("notch")

c = C(171)
for j, x in enumerate([146, 452]):
    c.R(x - 24, 9, 111, 85, mint)
    c.R(x - 87, 46, 111, 86, ice)
    c.R(x - 24, 46, 48, 48, gold, orange, 1.2)
    c.chain([(x - 24, 9), (x - 24, 94), (x + 87, 94)], sea, 2)
    c.chain([(x - 87, 46), (x + 24, 46), (x + 24, 132)], blue, 2)
    for k in range(4):
        c.D(*polar(x, 70, 48, k * pi / 2), 6.2, ink, white, 1.3)
    if j:
        c.D(x, 70, 6.7, orange, white, 1.3)
    c.T(x, 152, ["四点　框里没有", "五点　框里有一点"][j], 16, ink, 600)
c.div()
c.save("hit")

c = C(150)
for j, x in enumerate([77, 225, 373, 521]):
    k, l = [(0, 0), (1, 0), (0, 1), (1, 1)][j]
    y = 64
    a, b = x + 33 * k, y - 33 * l
    c.R(a, 10, x + 53 - a, b - 10, mint)
    c.chain([(a, 9), (a, b), (x + 56, b)], sea, 1.7)
    for dx, dy in [(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1)]:
        c.D(x + 33 * dx, y - 33 * dy, 6.7, sea if dx >= k and dy >= l else "#becdce", white, 1.2)
    c.T(x, 130, ["3 个", "1 个", "1 个", "0 个"][j], 16, ink, 600)
    if j != 3:
        c.T(x + 74, 63, "−−＋"[j], 19, orange, 700)
c.save("mass")

c = C(154)
for j, vals in enumerate(
    [["−−", "＋−", "＋＋", "＋＋", "＋＋"], ["−−", "−−", "−−", "＋−", "＋＋"]]
):
    y = 36 + j * 47
    c.T(57, y, ["第一刻", "第二刻"][j], 15, muted)
    for k, s in enumerate(vals):
        x = 135 + 99 * k
        c.tag(x, y, s, {"−−": ice, "＋−": gold, "＋＋": mint}[s], ink, 75, 35, 16)
    for i in range(j * 2, j * 2 + 2):
        x = 135 + 99 * i + 49.5
        c.L((x, y - 16), (x, y + 16), orange, 2)
dotline(c, [135 + 99 * k for k in range(5)], 116)
c.save("history")

c = C(160)
for j, y in enumerate([39, 114]):
    c.L((93, y), (545, y), ink, 1.9)
    c.T(44, y, ["可行", "冲突"][j], 16, sea if not j else red, 600)
    for i, k in enumerate([1, 6 if j else 3, 5, 7]):
        x = 53 + k * 66
        c.N((x, y), "−" if i < 2 else "＋", "B" if i < 2 else "A", 14, 16)
        c.T(x, y + 26, str(k), 14, muted, 600)
    if not j:
        c.L((317, 16), (317, 60), orange, 2.7)
        c.T(317, 68, "4", 14, orange, 700)
    else:
        tick(c, 416, y, False, 7)
c.save("threshold")

c = C(149)
for j, x in enumerate([146, 451]):
    for a, b in [[(1, 0), (0, -1), (-1, 1)], [(1, 0), (-1, 0), (0, 1), (0, -1)]][j]:
        c.A((x, 64), (x + 59 * a, 64 + 44 * b), sea if a + b >= 0 else orange, 3, 10)
    c.D(x, 64, 4.8, ink)
    c.T(x, 133, ["三条要求", "四条要求"][j], 16, ink, 600)
c.div()
c.save("cone")

c = C(166)
c.R(146, 13, 101, 57, mint)
crossaxes(c, (146, 70), (42, 254, 9, 132), linec)
c.A((146, 70), (65, 103), orange, 3)
c.A((146, 70), (227, 37), sea, 3)
c.D(146, 70, 5, ink)
c.T(146, 148, "同一条边朝两头伸出", 15, muted)
c.div()
c.R(454, 14, 94, 56, mint)
c.R(360, 70, 94, 56, gold)
crossaxes(c, (454, 70), (352, 563, 9, 137), muted)
c.T(503, 41, "＋＋", 18, sea, 700)
c.T(409, 99, "−−", 18, orange, 700)
c.D(454, 70, 5.5, red)
c.T(454, 148, "两块阴影只共享原点", 15, muted)
c.save("opposite")

c = C(169)
x, y = 86, 132
c.grid(x, 24, 4, 3, 36)
p = [(x, y), (x + 144, y), (x, 24)]
c.P(p, mint, "none")
for i, t in enumerate(["O", "P", "Q"]):
    c.A(p[i], p[(i + 1) % 3], sea, 2.6, 9, 6, 9)
    c.D(*p[i], 4.4, ink)
    c.T(*shift(p[i], -17 if i != 1 else 16, 2), t, 16, ink, 700)
c.T(155, 151, "4", 15, muted)
c.T(65, 76, "3", 15, muted)
c.T(131, 99, "6", 18, sea, 700)
c.T(422, 34, "O ＝ (0,0)", 17, ink, 600)
c.T(422, 83, "P ＝ (4,0)", 17, ink, 600)
c.T(422, 132, "Q ＝ (0,3)", 17, ink, 600)
c.div()
c.save("integral")

c = C(183)
c.R(55, 7, 490, 75, "#e6f4ee")
c.R(55, 82, 490, 75, "#ebf1f8")
c.L((34, 82), (566, 82), ink, 2.3)
for j, y in enumerate([10, 107]):
    c.R(246, y, 108, 47, [mint, ice][j], [sea, blue][j], 1.9, 0)
    c.T(300, y + 23, ["上片", "下片"][j], 16, [sea, blue][j], 600)
    c.T(399, y + 23, ["2 < y < 6", "−6 < y < −2"][j], 15, muted, 500, "start")
for j, x in enumerate([246, 300, 354]):
    c.D(x, 82, 5.3, orange, white, 1.3)
    c.T(x, 96, ["−2", "0", "2"][j], 14, ink, 600)
c.T(113, 68, "共边", 15, muted)
c.T(300, 170, "−2 < x < 2", 15, muted)
c.save("patch")

c = C(176)
p = reg(157, 88, 60, 4, 0)
for j in range(4):
    c.A(p[j], p[j - 1], muted, 2.2, 8, 19, 19)
    c.N(p[j], str((-j) % 4), "ABCD"[(-j) % 4], 17, 15)
    dx, dy = [(40, 0), (-40, 0), (-40, 0), (40, 0)][j]
    c.T(*shift(p[j], dx, dy), ["＋＋", "＋−", "−−", "−＋"][j], 15, ink, 600)
c.T(157, 88, "四格钟", 15, ink, 600)
for j, txt in enumerate(["0 → 1 　前进一格", "0 → 2 　转半圈", "0 → 3 　后退一格"]):
    c.T(437, 42 + 46 * j, txt, 17, ink, 600)
c.div()
c.save("dial")

c = C(163)
for j, x in enumerate([150, 450]):
    p = [(x - 75, 111), (x, 25), (x + 75, 111)]
    for i in range(3):
        c.A(p[i], p[(i + 1) % 3], orange if j and i == 1 else sea, 2.6, 9, 17, 17)
        c.N(p[i], "甲乙丙"[i], "?", 15, 14)
    for (a, b), t in zip([(-60, 54), (61, 54), (0, 95)], ["＋1", ["＋1", "−1"][j], "2"]):
        c.T(x + a, b, t, 16, ink, 600)
    c.T(x, 144, ["总步数 4", "总步数 2"][j], 16, sea if j == 0 else orange, 600)
c.div()
c.save("walk")

c = C(173)
p = [(73, 33), (243, 33), (243, 139), (73, 139)]
for i, j, t, x, y in [(0, 1, "＋1", 158, 16), (1, 2, "＋1", 273, 86), (0, 3, "−1", 43, 86)]:
    c.A(p[i], p[j], sea, 2.3, 9, 18, 18)
    c.T(x, y, t, 15, sea, 600)
c.L(p[2], p[3], orange, 2.4, "6 6")
c.T(157, 124, "待查", 15, orange, 600)
for i, t in enumerate("甲乙丙丁"):
    c.tag(*p[i], t + " " + str(i), white, ink, 54, 29, 16)
c.T(439, 38, "从丁到丙", 17, muted)
c.T(439, 83, "3 − 1 ＝ 2", 19, sea, 700)
c.T(439, 127, "3 ＋ 1 ＝ 4，读作 0", 17, orange, 600)
c.save("spanning")


# 第 7 章。每幅图的 save 参数对应文稿中 @ 后面的图名。
c = C(148)
p = [(156, 27), (156, 120), (300, 74), (445, 27), (445, 120)]
c.P(p[:3], mint, sea, 2)
c.P(p[2:], ice, blue, 2)
for i, r in enumerate(p):
    if i == 2:
        c.N(r, "H", "?", 21, 18)
    else:
        c.D(*r, 6, ink, white, 1.4)
c.T(71, 74, "左片", 18, sea, 600)
c.T(528, 74, "右片", 18, blue, 600)
c.T(300, 24, "共用一个点", 15, muted)
c.save("seams")

c = C(179)
for j, x in enumerate([100, 300, 500]):
    y = 135
    c.A((x - 58, y), (x + 70, y), muted, 1.5, 6)
    c.A((x - 58, y), (x - 58, 22), muted, 1.5, 6)
    c.T(x - 74, 35, "1", 14, muted)
    c.T(x - 74, 135, "0", 14, muted)
    c.T(x + 76, 135, "p", 15, ink, 600)
    c.T(x - 58, 12, "F", 14, ink, 600)
    c.L((x - 58, [135, 85, 35][j]), (x + 49, [35, 85, 135][j]), [sea, blue, orange][j], 3.2)
    c.D(x - 4.5, 85, 4, ink)
    c.T(x, 160, ["q ＝ 0", "q ＝ 1/2", "q ＝ 1"][j], 15, ink, 600)
c.save("slopes")

c = C(169)
x, y = 156, 84
crossaxes(c, (x, y), (65, 252, 6, 161), linec)
for i, t in enumerate(["1", "i", "−1", "−i"]):
    r = -i * pi / 2
    c.A((x, y), polar(x, y, 49, r), [sea, blue, orange, ink][i], 3.1, 9)
    c.T(*polar(x, y, 68, r), t, 17, ink, 700, halo=True)
c.div()
c.T(441, 44, "i × i ＝ −1", 20, ink, 600)
c.T(441, 86, "1 ＋ (−1) ＝ 0", 18, sea, 600)
c.T(441, 126, "i ＋ (−i) ＝ 0", 18, sea, 600)
c.save("complex")

c = C(166)
for j, t in enumerate(["000", "111"]):
    c.tag(98 + 100 * j, 70, t, mint, sea, 80, 37, 17)
c.T(148, 135, "同一位抄三次", 16, ink, 600)
for j in range(8):
    c.tag(348 + j % 4 * 68, 45 + j // 4 * 49, format(j, "03b"), ice, ink, 61, 35, 16)
c.T(450, 135, "三位能独立选择", 16, ink, 600)
c.div(284)
c.save("copies")

c = C(152)
for i, x in enumerate([77, 189, 301, 413, 525]):
    c.T(x, 24, ["起读甲", "起读乙", "起读丙", "起读丁", "其余一席"][i], 15, muted)
    for j in range(4 if i < 4 else 3):
        c.R(x - 32, 105 - 16 * (j + 1), 64, 13, sea if i < 4 else amber, "none", 0, 3)
    c.T(x, 126, "至少四种" if i < 4 else "至少三种", 15, ink, 600)
c.save("seats")

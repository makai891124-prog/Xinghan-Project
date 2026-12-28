"""Read the chapter files, resolve citations and embed the experiments."""

import base64
import html
import json
import re
from html import escape as e
from pathlib import Path

from art import FIG, demoEight
from cover import bookcover

D = Path(__file__).resolve().parent
FC = D.parents[1]
STR = "从一个点到一张四色地图"


def read(name):
    return (D / name).read_text(encoding="utf-8")


menu = json.loads(read("menu.json"))
pages = []
for i in range(len(menu)):
    for v in re.split("^# ", read(f"{i:02d}.txt"), flags=re.MULTILINE):
        if not v.strip():
            continue
        lines = [s.strip() for s in v.splitlines() if s.strip()]
        k, title = lines[0].split(" ", 1)
        pages.append({"ch": i, "num": len(pages) + 1, "key": k, "title": title, "lines": lines[1:]})
items = {v["key"]: v for v in pages}
assert len(pages) == len(items)
refs = {}
commit = "9f14a145cdf1ad8e6d47ff17363c3d2879138aae"
url = "https://github.com/makai891124-prog/Xinghan-Project/blob/" + commit + "/"
alias = {
    "voices": "../reflections/2026/voices.md",
    "reflection": "../reflections/2026/README.md",
    "fieldcode": "../reflections/2026/check.py",
    "classic": "https://thomas.math.gatech.edu/FC/fourcolor.html",
    "measure": "https://terrytao.wordpress.com/2010/09/09/245a-notes-1-lebesgue-measure/",
    "wagner": "https://iuuk.mff.cuni.cz/~ipenev/KG2S2022Lecture04.pdf#page=1",
    "euclid": "https://www.euclids-elements.org/elements/books/bookI/definitions/defI1/",
    "carr": "https://combinatorialpress.com/jcmcc-articles/volume-046/a-heuristic-for-4-colouring-a-planar-graph/",
}


def link(v):
    f = alias.get(v, v)
    if f.startswith(("https://", "http://", "#")):
        return f
    if "." not in f:
        f += ".md"
    base, _, na = f.partition("#")
    path = (FC / base).resolve()
    if not path.exists():
        raise ValueError(f)
    if re.fullmatch("L[0-9]+", na):
        assert len(path.read_text("utf8").splitlines()) >= int(na[1:]), f
    uri = url + path.relative_to(FC.parent).as_posix() + _ + na
    refs[v] = uri
    return uri


def anchor(k, label, cls=""):
    assert k in items, k
    return f'<a class="{cls}" href="#p-{k}">{label}</a>'


def refa(s):
    v, label = s.strip().split(" ", 1)
    return f'<a href="{e(link(v))}" target="_blank" rel="noopener noreferrer">{e(label)}</a>'


def page(k):
    return anchor(k, "第 " + str(items[k]["num"]) + " 页", "xref")


def rich(s):
    t = re.sub(r"\*\*([^*]+?)\*\*", r"<strong>\1</strong>", e(s))
    return re.sub(r"\[\[(\w+)\]\]", lambda r: page(r[1]), t)


def divcount(i):
    return [v for v in pages if v["ch"] == i]


def toc():
    st = '<div class="toc-list">'
    for j, (num, name, hint) in enumerate(menu):
        ps = divcount(j)
        target = ps[0] if j else items["routes"]
        st += anchor(
            target["key"],
            f'<span class="cn">{num}</span><span class="ct">{name}<span>{hint}</span></span><span class="pn">{ps[0]["num"]}–{ps[-1]["num"]}</span>',
            "tocrow",
        )
    return st + '</div><div class="tocnote">点章节名跳转。页码按书内编号和 PDF 页序统一排列。</div>'


def cover():
    return f"""<div class="frontline"><span>星汉计划</span><span>观测与四色</span></div>
    <div class="heading"><h1>从一个点到<br>一张四色地图</h1>
    <p>从零长的点、两支换色笔，读到会转动的坐标轴</p></div>
    <div class="cover-art">{bookcover()}</div>
    <div class="cover-tail"><div>写给初学者的数学指南<br><span>马凯提出问题与观察视角　OpenAI Codex 整理</span></div>
    {anchor("contents", "翻开目录　→", "cover-button")}</div>"""


quests = {}
answers = {}
for p in pages:
    for s in p["lines"]:
        if s.startswith("?"):
            k, txt = s[1:].split(" ", 1)
            assert k not in quests
            quests[k] = (len(quests) + 1, p["key"], txt)
        if s.startswith("$"):
            k, txt = s[1:].split(" ", 1)
            assert k not in answers
            answers[k] = (p["key"], txt)
assert set(answers) == set(quests)


def table(t):
    rows = [a[1:].split("|") for a in t]
    w = len(rows[0])
    assert all(len(r) == w for r in rows), t

    def tr(r, tag):
        return "<tr>" + "".join(f"<{tag}>" + rich(v) + f"</{tag}>" for v in r) + "</tr>"

    return (
        f'<div class="tablewrap cols{w}"><table><thead>{tr(rows[0], "th")}</thead><tbody>'
        + "".join(tr(r, "td") for r in rows[1:])
        + "</tbody></table></div>"
    )


def fig(k, cap, n):
    return f'<figure data-fig="{k}"><div class="drawing" tabindex="0" title="点图可放大">{FIG[k].svg(cap)}</div><figcaption><b>图 {n}</b>{rich(cap)}</figcaption></figure>'


DEMOORDER = [
    "eight",
    "ck-orbit",
    "contact-grid",
    "origin-walk",
    "dual-control",
    "three-regions",
    "frame-fields",
    "kernel",
    "four-directions",
    "shared-vertex",
    "return-directions",
    "integer-return",
    "paired-winding",
    "five-cuts",
    "coherent-face",
    "fifteen",
    "moving-path",
    "paired-rim",
    "planes",
    "root-pair",
    "six-edges",
    "ten-grids",
    "trim",
    "two-halvings",
    "two-units",
    "wheel",
]
assert len(set(DEMOORDER)) == len(DEMOORDER)


def experiment(k, t):
    assert k in DEMOORDER, k
    i = DEMOORDER.index(k) + 1
    return f'<div class="demo"><button class="try" data-demo="{k}"><b>打开实验 {i:02d}</b>　{rich(t)}</button><span class="print-try"><b>互动版实验 {i:02d}</b>　{rich(t)}</span></div>'


def experiments():
    out = {}
    titles = {}
    for k in DEMOORDER:
        if k == "eight":
            pics = [
                [demoEight(True, i, j).svg("甲乙"[i] + str(j) + "步") for j in range(3)]
                for i in range(2)
            ]
            s = read("eight.html").replace("__pics__", json.dumps(pics, ensure_ascii=False))
        else:
            s = (FC / (k + ".html")).read_text("utf-8")
        titles[k] = html.unescape(re.search(r"<title>([^<]+)", s)[1].split("·")[0].strip())

        def repl(m):
            href = m[2]
            if href.startswith("#"):
                return m[0]
            if href.endswith(".html") and href[:-5] in DEMOORDER:
                return m[1] + 'href="#go" data-jump="' + e(href[:-5]) + '"'
            return m[1] + 'href="' + e(link(href)) + '" target="_blank" rel="noopener noreferrer"'

        s = re.sub(r"""(<a\b[^>]*?\s)href=["']([^"']+)["']""", repl, s)
        s += (
            "<scr"
            + 'ipt>document.addEventListener("click",function(e){let a=e.target.closest("[data-jump]");if(a){e.preventDefault();parent.postMessage({go:a.dataset.jump},"*")}})</scr'
            + "ipt>"
        )
        out[k] = base64.b64encode(s.encode()).decode()
    return out, titles


def textbody(p):
    final = []
    references = ""
    t = []
    for s in p["lines"]:
        if s.startswith("|"):
            t.append(s)
            continue
        if t:
            final.append(table(t))
            t = []
        if s.startswith("^"):
            references = "".join(refa(v) for v in s[1:].split(";"))
            continue
        if s.startswith("## "):
            final.append("<h3>" + rich(s[3:]) + "</h3>")
            continue
        if s.startswith("%toc"):
            final.append(toc())
            continue
        if s.startswith("> "):
            final.append('<p class="lead">' + rich(s[2:]) + "</p>")
            continue
        if s.startswith("= "):
            cls = "eq" + (" code" if p["key"] == "lean" else "")
            final.append(f'<div class="{cls}">' + rich(s[2:]) + "</div>")
            continue
        if s[0] in "@+!?$":
            k, v = s[1:].split(" ", 1)
            if s[0] == "@":
                final.append(fig(k, v, p["num"]))
            if s[0] == "+":
                final.append(experiment(k, v))
            if s[0] == "!":
                final.append("<aside><b>" + e(k) + "</b>" + rich(v) + "</aside>")
            if s[0] == "?":
                no = quests[k][0]
                alink = anchor(
                    answers[k][0], "解答见第 " + str(items[answers[k][0]]["num"]) + " 页", "sol"
                )
                final.append(f'<div class="task"><b>动笔试试 {no:02d}</b>{rich(v)} {alink}</div>')
            if s[0] == "$":
                no, orig, _ = quests[k]
                back = anchor(orig, "第 " + str(items[orig]["num"]) + " 页原题", "back")
                final.append(
                    f'<div class="solution"><div class="solution-label"><b>第 {no:02d} 题</b>{back}</div><p>{rich(v)}</p></div>'
                )
            continue
        final.append("<p>" + rich(s) + "</p>")
    if t:
        final.append(table(t))
    assert references or p["key"] == "contents", p["key"]
    return "".join(final), references


VAR = json.loads(read("sizes.json")) if (D / "sizes.json").exists() else {}


def leaf(p):
    k = p["key"]
    n = p["num"]
    j = p["ch"]
    ident = f'id="p-{k}" data-key="{k}" data-no="{n}" data-ch="{j}"'
    if k == "cover":
        return f'<section {ident} class="leaf cover">{cover()}</section>'
    b, f = textbody(p)
    v = VAR.get(k, {})
    style = f"--fs:{v.get('fs', 17.8)}px;--lh:{v.get('lh', 1.69)};--gap:{v.get('gap', 12)}px;--fscale:{v.get('scale', 1)};--ty:{v.get('ty', 8)}px;--hf:{min(31, 601 / max(len(p['title']), 1)):.2f}px;"
    nlink = anchor("contents", "目录", "backtoc")
    return f"""<section {ident} class="leaf ch{j}" style="{style}">
    <header>{anchor("contents", "星汉计划　观测与四色", "brand")}<span>{menu[j][0]}　{menu[j][1]}</span></header>
    <article><h2>{e(p["title"])}</h2><div class="body">{b}</div></article>
    <div class="page-note" hidden></div>
    <footer><div class="refs"><small>{"原稿与出处" if f else "星汉计划"}</small>{f}</div><div class="pageno">{nlink}<b>{n:02d}</b></div></footer>
    </section>"""


def library(titles):
    return "".join(
        '<button class="demopick" data-demo="'
        + x
        + f'"><span>{i + 1:02d}</span> '
        + e(titles[x])
        + "</button>"
        for i, x in enumerate(DEMOORDER)
    )


def render():
    fset = [s[1:].split()[0] for p in pages for s in p["lines"] if s.startswith("@")]
    assert set(fset) == set(FIG)
    pp = "\n".join(leaf(v) for v in pages)
    data, titles = experiments()
    meta = [{k: v[k] for k in ("ch", "num", "key", "title")} for v in pages]
    packed = json.dumps(
        {"meta": meta, "demos": data, "names": titles, "menu": menu},
        ensure_ascii=False,
        separators=(",", ":"),
    )
    template = read("reader.html")
    for k, v in [
        ("Style", read("book.css")),
        ("Pages", pp),
        ("Packed", packed),
        ("Library", library(titles)),
        ("JavaScript", read("reader.js")),
    ]:
        template = template.replace("__" + k + "__", v)
    print(
        "pages",
        len(pages),
        "figures",
        len(fset),
        "exercises",
        len(quests),
        "experiments",
        len(data),
        "sources",
        len(refs),
    )
    paper = (
        template.replace(packed, "{}")
        .replace(read("reader.js"), "")
        .replace('<html lang="zh-CN">', '<html lang="zh-CN" class="paper">')
    )
    return template, paper

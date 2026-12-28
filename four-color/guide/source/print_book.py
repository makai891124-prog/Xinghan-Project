"""Add PDF bookmarks, resolve destinations and compare rendered pages with the book."""

import collections
import re
import sys
import unicodedata as ud
from contextlib import closing

import pypdf
import pypdfium2 as pf
from book import STR, items, menu, pages
from lxml import html
from pypdf.generic import Fit, NameObject

sys.setrecursionlimit(15000)


def save(layout, output):
    r = pypdf.PdfReader(layout)
    assert len(r.pages) == len(pages)
    writer = pypdf.PdfWriter(clone_from=r)
    extra = dict(zip("⺟⻅⻆⻋⻓⻚⻬", "母见角车长页齐"))

    def mapchar(m):
        char = chr(int(m[2], 16))
        norm = extra.get(char, ud.normalize("NFKC", char))
        if len(norm) != 1:
            raise ValueError((char, norm))
        return m[1] + f"<{ord(norm):04X}>"

    # On some systems Chromium maps a few characters to visually similar radicals.
    # Correct the text extraction map without changing the published glyphs.
    fonts = {}
    for i, p in enumerate(writer.pages):
        for ref in p["/Resources"]["/Font"].values():
            font = ref.get_object()
            if ref.idnum in fonts or font.get("/Subtype") != "/Type3":
                continue
            fonts[ref.idnum] = 1
            c = font["/ToUnicode"]
            cm = c.get_data().decode("ascii")
            nc = re.sub(r"(?m)^(<[0-9A-Fa-f]{2,4}> )<(2[eEfF][0-9A-Fa-f]{2})>$", mapchar, cm)
            if cm != nc:
                c.set_data(nc.encode("ascii"))
    targets = writer.root_object["/Dests"]
    for k, d in r.named_destinations.items():
        assert r.get_destination_page_number(d) + 1 == items[k[3:]]["num"]
    for pg in writer.pages:
        for ref in pg.get("/Annots", []):
            aa = ref.get_object()
            key = aa.get("/Dest")
            if key is not None:
                aa[NameObject("/Dest")] = targets[key]
    writer.add_metadata(
        {
            "/Title": STR,
            "/Author": "星汉计划　马凯提出问题与观察视角，OpenAI Codex 整理",
            "/Subject": "从初中数学读到双控制和四色问题的阶段性成果，2026 年末",
            "/Keywords": "星汉计划，数学入门，地图着色，四色定理，平面图，容斥，Lean 4，双控制",
            "/Creator": "星汉计划数学指南",
            "/Producer": "Chromium 与 pypdf",
        }
    )
    writer.page_mode = "/UseOutlines"
    for j, info in enumerate(menu):
        pp = [a for a in pages if a["ch"] == j]
        parent = writer.add_outline_item(
            info[0] + "　" + info[1],
            pp[0]["num"] - 1,
            color="#075E51",
            bold=True,
            is_open=False,
            fit=Fit.fit_horizontally(),
        )
        for a in pp:
            writer.add_outline_item(
                f"{a['num']:02d}  {a['title']}",
                a["num"] - 1,
                parent=parent,
                fit=Fit.fit_horizontally(),
            )
    writer.write(output)
    writer.close()
    r.close()


def verify(file, source):
    reader = pypdf.PdfReader(file)
    pdf = pf.PdfDocument(file.read_bytes())
    assert len(reader.pages) == len(pdf) == 100
    doc = html.fromstring(source)
    leafs = doc.xpath('//section[contains(@class,"leaf")]')
    assert len(leafs) == 100
    info = {
        "page_no": [],
        "internal": 0,
        "external": 0,
        "issue": [],
        "extraction": [],
        "annotations": [],
        "chars": 0,
        "odd": [],
        "samples": [],
    }

    def flat(t):
        return re.sub(r"[\s\u200b\u00ad\ufeff]+", "", ud.normalize("NFKC", t))

    def cnt(t):
        return collections.Counter(flat(t))

    for idx, p in enumerate(pages):
        el = leafs[idx]
        with closing(pdf[idx]) as pp, closing(pp.get_textpage()) as text_page:
            text = text_page.get_text_bounded()
        info["chars"] += len(text)
        if flat(p["title"]) not in flat(text):
            info["issue"].append((idx + 1, "title", text[:56]))
        if idx > 0 and f"目录{idx + 1:02d}" not in flat(text):
            info["page_no"].append((idx + 1, text[-60:]))
        if idx > 0 and not flat(text).startswith("星汉计划观测与四色"):
            info["issue"].append((idx + 1, "head", text[:40]))
        if (
            idx < 99
            and flat(pages[idx + 1]["title"]) in flat(text)
            and pages[idx + 1]["title"] not in el.text_content()
        ):
            info["issue"].append((idx + 1, "overlap"))
        if re.search(r"[\ufffd\u25a1\u2e80-\u2fff]", text):
            info["odd"].append((idx + 1, re.findall(r"[\ufffd\u25a1\u2e80-\u2fff]", text)))
        rp = reader.pages[idx]
        marked = collections.Counter()
        for ref in rp.get("/Annots", []):
            a = ref.get_object()
            if "/Dest" in a:
                dto = a["/Dest"]
                to = reader.get_page_number(dto[0].get_object())
                assert isinstance(to, int) and to >= 0
                info["internal"] += 1
                marked["#p-" + pages[to]["key"]] += 1
            elif "/A" in a:
                uri = str(a["/A"].get("/URI", ""))
                assert uri.startswith("https://") and "file:" not in uri, uri
                info["external"] += 1
                marked[uri] += 1
        links = collections.Counter(el.xpath(".//a/@href"))
        missing = links - marked
        if missing:
            info["annotations"].append([idx + 1, missing])
        for v in el.xpath(".//button|.//*[@hidden]"):
            v.drop_tree()
        for node in el.xpath(
            './/article//p|.//article//h3|.//article//td|.//article//th|.//article//aside|.//article//div[@class="task"]|.//article//div[contains(@class,"eq")]|.//article//figcaption'
        ):
            val = flat(node.text_content())
            if len(val) > 1 and node.tag not in ("th", "td") and val not in flat(text):
                info["samples"].append([idx + 1, val[:34]])
        intended = cnt(el.text_content())
        actual = cnt(text)
        diff = intended - actual
        if diff:
            info["extraction"].append([idx + 1, "".join(diff.elements())[:83]])

    def outline(oo):
        for a in oo:
            if isinstance(a, list):
                yield from outline(a)
            else:
                yield a

    bookmarks = list(outline(reader.outline))
    info["bookmarks"] = len(bookmarks)
    assert len(bookmarks) == len(pages) + len(menu)
    for m in bookmarks:
        j = reader.get_destination_page_number(m)
        if re.match("^[0-9]+ ", m.title):
            assert int(m.title.split()[0]) == j + 1
    info["size"] = file.stat().st_size
    pdf.close()
    reader.close()
    print({k: len(v) if isinstance(v, list) else v for k, v in info.items()})
    problems = {k: v[:4] for k, v in info.items() if isinstance(v, list) and v}
    if problems:
        raise ValueError(f"PDF layout or text mismatch: {problems}")

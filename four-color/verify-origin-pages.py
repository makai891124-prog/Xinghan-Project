"""Offline checks of the four interactive examples. No Lean proof imports this file."""

import argparse
import html
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
WIDTHS = (312, 320, 390, 530, 740, 860, 901, 1024, 1220)

# Each body runs in a temporary copy of its own page, after the original script.
CASES = {
    "origin-walk": ("#map .dot", 33, [
        "cursor=1;seq[cursor]+=points.length*0;metric=0;probes=0;refresh();",
        "cursor=2;seq[cursor]+=points.length*1;metric=1;probes=1;refresh();",
        "cursor=3;seq[cursor]+=points.length*2;metric=0;probes=0;refresh();",
        "cursor=4;seq[cursor]+=points.length*3;metric=1;probes=1;refresh();",
        "cursor=5;seq[cursor]+=points.length*4;metric=0;probes=0;refresh();",
        "cursor=6;seq[cursor]+=points.length*5;metric=1;probes=1;refresh();",
    ], r"""
const ok=(c,m)=>{if(!c)throw Error(m)};
ok(rows.length===264&&classes.length===152&&points.length===33,'counts');
ok(initial.length===13&&initial[0]===initial[12]&&initial.slice(1).every((x,j)=>adj[x].includes(initial[j])),'path');
for(let i=0;i<264;i++){
 let r=rows[i];seq=[i];cursor=0;metric=true;probes=true;refresh();
 ok($('map').querySelectorAll('.dot').length===33&&$('reads').rows.length===5,'dom');
 ok(r.t===step(i)&&r.corners.length===6,'frames');
 r.areas.forEach((A,j)=>{
   let P=regions[j].map(k=>V[k]),area=oriented(P);
   ok(Math.abs(A.reduce((a,b)=>a+b)-area)<1e-7&&A.every(x=>x>=-1e-9),'split '+i);
   let c=curve(P.map(p=>turn(p,r.O,r.t)),[0,0]);
   ok(!c.dx&&!c.dy&&c.integral===(1+r.t%2)*area,'integral');
 })
}
$('reset').click();$('next').click();let a=seq[1],b=seq[2],c=seq[3];
ok(cl(a)===cl(b)&&cl(b)===cl(c)&&rows[a].probes.join()!==rows[b].probes.join(),'clusters');
$('next').click();$('permutation').click();ok(seq[1]===b&&seq[2]===a,'perm');
$('cw').click();ok(site(seq[3])===a&&step(seq[3])===7,'cw');$('ccw').click();ok(seq[4]===a,'ccw');
$('pick').click();ok(adj[a].includes(site(seq[5])),'walk');
$('jump').click();$('pick').click();ok(seq[6]!==seq[5],'jump');
$('back').click();ok(cursor===5,'prev');$('record').children[2].click();ok(cursor===2,'click');
for(let j=0;j<4;j++){$('which').children[j].click();ok(focus===j,'region')}
document.body.dataset.check='allok';
"""),
    "dual-control": ("svg", 2, [
        "angle=37.0;parts=0;active=0;tag=0;refresh();",
        "angle=90.4;parts=1;active=1;tag=1;refresh();",
        "angle=143.8;parts=0;active=0;tag=2;refresh();",
        "angle=197.2;parts=1;active=1;tag=3;refresh();",
        "angle=250.6;parts=0;active=0;tag=0;refresh();",
        "angle=304.0;parts=1;active=1;tag=1;refresh();",
    ], r"""
const ok=(c,m)=>{if(!c)throw Error(m)};
ok(area(shape)===20&&area(hull)===28,'areas');
let n=0;
for(let t=0;t<3600;t++)for(let j=0;j<4;j++){
 for(let P of [shape,hull,...pieces]){
 let F=frame(P,t/10,j);ok(P.every(F.allows),'inclusion');n++;
 if(P===shape)ok(F.allows(eye),'phantom')
 }
}
for(let j=0;j<4;j++){
 id('sign').value=j;id('sign').dispatchEvent(new Event('change'));
 ok(Math.abs(area(intersect(shape,saved))-28)<1e-8,'hull');
 ok(pieces.every(P=>Math.abs(area(intersect(P,saved))-area(P))<1e-8),'restore');
 id('full').click();ok(id('why').textContent.includes('仍留'),'whole');
 id('pieces').click();ok(id('why').textContent.includes('排除'),'grouped');
 let cut=id('metric').textContent;id('swap').click();ok(cut===id('metric').textContent,'swap');
 id('part').click();id('lock').click();angle=(angle+180)%360;refresh();ok(id('state').className==='no','locked');
 id('lock').click();ok(id('state').className==='ok','free');id('add').click();
}
ok(n===57600,'count');
document.body.dataset.check='allok';
"""),
    "three-regions": ("svg", 1, [
        "near=false;edge=2;refresh();",
        "near=true;edge=0;refresh();",
        "near=false;edge=1;refresh();",
        "near=true;edge=2;refresh();",
        "near=false;edge=0;refresh();",
        "near=true;edge=1;refresh();",
    ], r"""
const ok=(c,m)=>{if(!c)throw Error(m)};
let total=0;
for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++){
 labels=[a,b,c];const only=new Set(labels).size===3;
 for(const small of [false,true]){
  near=small;rev=false;
  let C=[0,1,2].map(i=>construct(i));
  ok(C.every(z=>z.ok)===(small&&only),'adjacent');
  if(small&&only)ok(C.filter(z=>z.j===0).length===1&&C.reduce((u,z)=>u+z.q,0)%4===0,'sum');
  for(let k=0;k<3;k++)for(let flip of [false,true]){
   let m=construct(k,flip,small);
   ok(m.ok===C[k].ok,'reverse');
   if(m.ok){
    ok(Math.abs(dot(m.u,m.v))<1e-8&&Math.abs(dot(m.u,m.u)-1)<1e-8,'direction');
    ok(m.A.every(p=>m.good(p,m.a))&&m.B.every(p=>m.good(p,m.b)),'quadrants');
    if(small)for(const [R,i] of [[m.A,m.x],[m.B,m.y]]){
     let T=tri(i);
     ok(R.every(p=>T.every((x,j)=>dot(J(minus(T[(j+1)%3],x)),minus(p,x))>0)),'inside')
    }
    let [x,y]=pos(m.o);ok(x>8&&x<472&&y>8&&y<442,'visible origin '+x+' '+y)
   }
   edge=k;rev=flip;refresh();total++
  }
 }
}
ok(total===768,'count');
id('reset').click();ok(!construct(edge).ok,'initial');
id('near').click();ok(construct(edge).ok&&near,'near');id('cycle').click();id('reverse').click();ok(rev,'flip');
id('next').click();ok(edge===0,'edge');
id('s2').value=labels[0];id('s2').dispatchEvent(new Event('change'));ok(!construct(2).ok,'same');
id('whole').click();id('edge1').click();ok(!near&&edge===1,'other');
document.body.dataset.check='allok';
"""),
    "contact-grid": ("#graph .point", 11, [
        "select(0,0);",
        "select(1,1);el('more').click();",
        "select(2,2);",
        "select(3,3);el('more').click();",
        "select(1,2);",
        "select(2,1);el('more').click();",
    ], r"""
const ok=(c,s)=>{if(!c)throw Error(s)};
ok(edges.length===37 && new Set(edges.map(([u,v])=>[u,v].sort().join())).size===37,'edges');
ok(base.length===15&&base.slice(0,5).join('')==='ABACD','rim');
const good=f=>edges.every(([x,y])=>f[x]!==f[y]);
ok(good(base),'base');
const exit=base.slice();exit[0]='C';exit[2]='D';ok(good(exit)&&new Set(exit.slice(0,5)).size===3,'exit');
const a=base.slice(),alls=[];
function more(k){
 if(k===15){ok(good(a),'map');alls.push(a.slice());return}
 for(let t of 'ABCD'){
   a[k]=t;
   if(edges.every(([x,y])=>x>k||y>k||a[x]!==a[y]))more(k+1)
 }
}
more(6);ok(alls.length===48,'48');
const same=(u,v,s)=>[...s].every(c=>which(u,c).join()===which(v,c).join());
let own=alls.filter(g=>same(g,base,'BD')),near=alls.filter(g=>same(g,base,'BC'));
ok(own.length===8&&near.length===8,'4x4');
let tally=0;
for(let i=0;i<4;i++)for(let j=0;j<4;j++){
 let btn=el('grid').rows[i+1].cells[j+1].firstChild;
 btn.click();ok(btn.getAttribute('aria-pressed')==='true'&&document.querySelectorAll('[aria-pressed=true]').length===1,'sel');
 let v=merged(i,j),pool=alls.filter(f=>same(f,v.ac,'BC')&&same(f,v.ad,'BD'));
 ok(pool.length===(v.ok?1:0),'cell');
 ok(good(v.ac)&&good(v.ad)&&v.ok===((i&j)===0),'actual');
 ok(v.shared.length===Number(!!(i&j&1))&&v.bad.length===Number(!!(i&j&2))+Number(!!(i&j&1)),'reasons');
 ok(el('graph').querySelectorAll('g.point').length===11,'display');
 if(v.ok){ok(v.u.join()===pool[0].join(),'merged');tally++}
}
ok(tally===9,'nine');
el('more').click();tally=0;
for(let i=0;i<8;i++)for(let j=0;j<8;j++){
 let btn=el('grid').rows[i+1].cells[j+1].firstChild;btn.click();let v=merged(i,j);
 let pool=alls.filter(f=>same(f,v.ac,'BC')&&same(f,v.ad,'BD'));
 ok(pool.length===(v.ok?1:0)&&good(v.ac)&&good(v.ad),'64cell');
 ok(v.ok||v.bad.length||v.shared.length,'reason');
 if(v.ok){ok(v.u.join()===pool[0].join(),'actual64');tally++}
 ok(btn.getAttribute('aria-pressed')==='true'&&el('grid').parentNode.scrollWidth<=el('grid').parentNode.clientWidth+2,'scroll');
}
ok(tally===17,'seventeen');el('more').click();
ok(own.map(g=>alls.filter(f=>same(f,g,'BC')).length).reduce((x,y)=>x+y,0)===22,'22');
document.querySelector('[data-demo="1,1"]').click();ok(row===1&&col===1,'demo');
el('grid').rows[2].cells[2].firstChild.dispatchEvent(new KeyboardEvent('keydown',{key:'ArrowRight',bubbles:true}));ok(col===2,'keyboard');
document.body.dataset.check='allok';
"""),
}


def find_browser():
    for name in ("chromium", "chromium-browser", "google-chrome", "chrome", "msedge"):
        exe = shutil.which(name)
        if exe:
            return exe
    for root in ("PROGRAMFILES", "PROGRAMFILES(X86)", "LOCALAPPDATA"):
        if root in os.environ:
            for rel in ("Google/Chrome/Application/chrome.exe", "Microsoft/Edge/Application/msedge.exe"):
                exe = Path(os.environ[root]) / rel
                if exe.is_file():
                    return str(exe)
    return None


def dump(browser, tmp, key, src):
    page = tmp / (key + ".html")
    page.write_text(src, encoding="utf-8")
    cmd = [browser, "--headless=new", "--disable-gpu", "--no-first-run",
           "--no-default-browser-check", "--disable-background-networking",
           "--disable-extensions", "--user-data-dir=" + str(tmp / "profile"),
           "--window-size=1210,1050", "--hide-scrollbars", "--virtual-time-budget=1500",
           "--dump-dom", page.as_uri()]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          timeout=60, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    if proc.returncode:
        raise RuntimeError(proc.stderr.decode("utf-8", errors="replace")[-1000:])
    return proc.stdout.decode("utf-8")


def insert(page, js):
    if page.count("</script>") != 1:
        raise ValueError("Expected one inline script")
    return page.replace("</script>", "\ntry{\n" + js +
                        "\n}catch(err){document.body.dataset.err=err.message}\n</script>")


def layout(source, selector, width):
    script = ("let d=this.contentDocument,a=d.documentElement;"
              "this.after(a.scrollWidth+' / '+a.clientWidth+' / '+"
              f"d.querySelectorAll('{selector}').length+' nodes / '+(d.body.dataset.check||'err'))")
    return (f'<iframe width="{width}" height="1280" srcdoc="{html.escape(source)}" '
            f'onload="{html.escape(script)}"></iframe>')


def check(browser, tmp, name):
    selector, count, states, tests = CASES[name]
    page = (ROOT / (name + ".html")).read_text(encoding="utf-8")
    result = dump(browser, tmp, name + "-flow", insert(page, tests))
    if '<body data-check="allok">' not in result:
        raise RuntimeError((name, re.findall(r"<body[^>]*>", result)[:1]))
    grid = '<!doctype html><meta charset="utf-8">'
    for state in states:
        src = insert(page, state + "document.body.dataset.check='ok';")
        grid += "".join(layout(src, selector, w) for w in WIDTHS)
    rendered = dump(browser, tmp, name + "-widths", grid)
    rows = re.findall(r"(\d+) / (\d+) / (\d+) nodes / (\w+)", rendered)
    bad = [row for row in rows if row[0] != row[1] or int(row[2]) != count or row[3] != "ok"]
    if len(rows) != len(states) * len(WIDTHS) or bad:
        raise RuntimeError((name, len(rows), bad[:5]))
    print(f"PASS {name}.html, interactions and {len(rows)} layouts", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--browser", help="Path to a Chromium-based browser")
    options = parser.parse_args()
    browser = options.browser or find_browser()
    if not browser:
        parser.error("Specify --browser with the full browser path")
    with tempfile.TemporaryDirectory(prefix="xinghan-origin-", ignore_cleanup_errors=True) as folder:
        for name in CASES:
            check(browser, Path(folder), name)


if __name__ == "__main__":
    main()

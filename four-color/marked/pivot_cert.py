"""Make Lean inputs from film-only outputs. Never load arbitrary Lean code."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import argparse
import json
from pathlib import Path

from certificates import examples, run, vector, nat, array
from foam import check, forms, indices
from pivot import propose, read, control
from twig import cut_corners
from spheres import belts

HERE = Path(__file__).parent


def source(g, film, dots, order):
    seeds, fs, labs = forms(film)
    check(sorted(labs)==list(range(len(labs))),'edge names')
    t = vector(order)
    p = vector(i for i,d in enumerate(dots) if d)
    edges = '[\n  '+',\n  '.join('('+','.join(map(nat,v))+')' for v in g)+']'
    tags = array(indices(labs[i]) for i in range(len(labs)))
    return f"""import FifteenPivotControl

set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

namespace Witness
open Xinghan.Marked Xinghan.Marked.Pivot

def net : List (Star Nat) := {edges}
def tags : List (List Nat) := {tags}
def lab (e : Nat) := tags[e]?.getD []
def ls : List (List Nat) := {array(indices(m) for m in fs)}
def t : List Nat := {t}
def s : List Nat := {p}
def amounts : List Nat := {vector(dots)}
def d (i : Nat) := amounts[i]?.getD 0
theorem ports : fits net lab ls = true := by decide
theorem computation : testPlan t s ls d = true := by decide
theorem certificate : LiveFilm (t++s) ls d ∧ ∃ c, Proper net c :=
  fixed_cert ports computation
#print axioms certificate
end Witness
"""


def produce():
    for name,g,film,prior in examples():
        seeds, fs, _ = forms(film)
        n = len(seeds)
        result = propose(n,fs)
        old = tuple(prior['dots'])
        obs = read(n,fs,old)
        data = dict(name=name,vertices=len(g),disks=n,rows=len(fs),
                    old_read=obs['status'],result=result['status'])
        if result['status'] != 'one':
            data.update(partial=result['partial'])
            yield data,None
            continue
        z = tuple(i for i,_ in result['trace'])
        dots = result['dots']
        check(control(n,fs,z,dots)['status']=='one','fixed placement')
        data.update(dots=dots,empty=z,rank=result['rank'],same=old==dots)
        yield data,source(g,film,dots,z)
    _,net,c,loc = cut_corners(belts(5,2))
    seeds, fs, labs = forms(c.steps)
    result = read(len(seeds),fs,c.dots)
    z = tuple(i for i,_ in result['trace'])
    check(result['status']=='one','football')
    check(sorted(labs[e] for e in loc)==sorted(1<<i for i,v in enumerate(c.dots)
                                              for _ in range(v)),'addresses')
    yield dict(name='football',vertices=len(net),disks=len(seeds),rows=len(fs),
               dots=c.dots,empty=z,result='one'),source(net,c.steps,c.dots,z)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',action='store_true')
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--only')
    args = ap.parse_args()
    records = []
    tasks = []
    for row,src in produce():
        if src:
            row['sha256'] = sha256(src.encode()).hexdigest()
            if args.only is None or row['name']==args.only:
                tasks.append((row['name'],src))
        records.append(row)
    check(len(tasks)>0,'no such task')
    if not args.only:
        p = HERE/'checks'/'pivot-witnesses.json'
        dumped = (json.dumps(records,sort_keys=True,separators=(',',':'))+'\n').encode()
        if args.write:
            p.write_bytes(dumped)
        check(p.read_bytes()==dumped,'record drift')
    if args.lean:
        with ThreadPoolExecutor(max_workers=2) as pool:
            for (k,_),log in zip(tasks,pool.map(lambda item:run(item[1]), tasks),strict=True):
                check('Witness.certificate' in log,'missing proof')
                print('PASS',k,flush=True)
    print('PASS',len(tasks),'pivot inputs', 'and Lean kernel checks' if args.lean else '(texts only)')


if __name__=='__main__':
    main()

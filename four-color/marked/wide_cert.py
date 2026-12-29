"""Generate the exact Lean inputs for all eight forks and the earlier examples.

This program never reads arbitrary Lean source or previous colorings as input.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json, argparse

from certificates import array, vector, nat, run, examples
from foam import indices, forms, check
from moments import movie
import wide
import pivot


def arr(rows):
    return array(indices(i) for i in rows)


def step(m):
    if type(m) is int:
        return '.small '+nat(m)
    p = m['packet']
    return ('.wide ⟨'+nat(m['x'])+','+vector(indices(p['q']))+','+
            ','.join(arr(p[k]) for k in ('a','b','h'))+'⟩')


def source(g,film,item):
    seeds,rows,labs = forms(film)
    movie(g,film)
    moves = item['moves']
    blank = [k if type(k) is int else k['x'] for k in moves]
    if item['reason']=='miss':
        blank.append(item['x'])
    active = [i for i in range(len(seeds)) if i not in blank]
    edges = '[\n  '+',\n  '.join('('+','.join(map(nat,v))+')' for v in g)+']'
    tags = arr(labs[i] for i in range(len(labs)))
    body = f"""import FifteenWideDark

set_option maxHeartbeats 80000000
set_option maxRecDepth 18000

namespace Witness
open Xinghan.Marked Xinghan.Marked.Pivot Xinghan.Marked.Wide

def net : List (Star Nat) := {edges}
def tags : List (List Nat) := {tags}
def lab (e : Nat) := tags[e]?.getD []
def ls : List (List Nat) := {arr(rows)}
def s : List Nat := {vector(active)}
def le (i j : Nat) : Bool := decide (i ≤ j)
theorem ports : fits net lab ls = true := by decide
"""
    if item['reason']=='miss':
        k = item['dep']
        r = pivot.control(len(seeds),rows,moves)['residual']
        b = [r[i] for i in k[1:]]
        h = [row for j,row in enumerate(r) if j not in k]
        body += f"""def t : List Nat := {vector(moves)}
def x : Nat := {nat(item['x'])}
def b : List (List Nat) := {arr(b)}
def h : List (List Nat) := {arr(h)}
theorem test : blocked le t [x] s ls b h = true := by decide
theorem certificate : ¬∃ d, Available (t++[x]) s ls d := blocked_no test
"""
    else:
        check(item['reason']=='binary','unrecognized proof')
        seq = '[\n  '+',\n  '.join(map(step,moves))+']'
        body += f"""def path : List (Move Nat) := {seq}
"""
        if item['status']=='one':
            body += f"""def amounts : List Nat := {vector(item['dots'])}
def d (i : Nat) := amounts[i]?.getD 0
theorem test : checkDots le s path ls d = true := by decide
theorem certificate :
    LiveFilm (path.map disk++s) ls d ∧ coefficient (path.map disk++s) ls d = 1 ∧
    ∃ c, Proper net c := cert ports test
"""
        else:
            body += """theorem test : decideDots le s path ls = some none := by rfl
theorem certificate : ¬∃ d, Available (path.map disk) s ls d := (decide_no.mp test).2
"""
    return body+"""#print axioms certificate
end Witness
"""


def forks():
    from disk_181 import witness
    g,film,paths = witness()
    d,r,_ = forms(film)
    z = list(paths['adaptive'])
    n = len(d)
    rem = pivot.control(n,r,z)['residual']
    live = ((1<<n)-1)^sum(1<<i for i in z)
    for x in indices(live):
        ans = wide.last(n,rem,x,live)
        if ans['reason']=='miss':
            ans.update(moves=z,x=x)
        else:
            m = wide.move(rem,x,ans['dep'])
            result = wide.inspect(n,r,z+[m])
            check(result['status']==ans['status'] and result['dots']==ans['dots'],'same last')
            ans = result
        row = dict(name='fork-'+str(x),vertices=len(g),empty=x,result=ans['status'],
                   rank=ans.get('rank'),dots=ans.get('dots'))
        check((ans['status']=='one')==(x in [6,11,14]),'181')
        yield row,source(g,film,ans)


def again():
    for name,g,film,old in examples():
        d,r,_ = forms(film)
        n = len(d)
        base = pivot.propose(n,r)
        straight = wide.offer(n,r)
        keep = [] if base['status']=='one' else base['partial']
        more = wide.offer(n,r,keep) if base['status']!='one' else None
        row = dict(name=name,vertices=len(g),disks=n,base=base['status'],offer=straight['status'],
                   extension=None if more is None else more['status'])
        # Only now compare against previously published dot assignments.
        fixed = tuple(old['dots'])
        z = [i for i,j in enumerate(fixed) if not j]
        was = pivot.read(n,r,fixed)
        current = wide.peel(n,r,z,fixed)
        check(current['status']!='no','contradiction')
        row.update(prior=was['status'],fixed=current['status'])
        if more is not None and (more['status']=='one' or straight['status']=='one'):
            plan = more if more['status']=='one' else straight
            row.update(dots=plan['dots'],path=plan['moves'],from_prefix=plan==more)
            yield row,source(g,film,plan)
        else:
            yield row,None


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    ap.add_argument('--lean',action='store_true')
    args = ap.parse_args()
    records,checks = [],[]
    for row,src in (*forks(),*again()):
        if src:
            row['source'] = sha256(src.encode()).hexdigest()
            checks.append((row['name'],src))
        records.append(row)
    check(len(records)==84 and len(checks)==14,'expected comparisons')
    store = Path(__file__).parent/'checks'/'wide-proof.json'
    payload = (json.dumps(records,sort_keys=True,separators=(',',':'))+'\n').encode()
    if args.write:
        with store.open('xb') as f:
            f.write(payload)
    check(store.read_bytes()==payload,'record drift')
    if args.lean:
        with ThreadPoolExecutor(max_workers=3) as pool:
            for (name,_),v in zip(checks,pool.map(lambda t:run(t[1]),checks),strict=True):
                check('Witness.certificate' in v,'proof result')
                print('PASS',name,flush=True)
    print('PASS 8 designated forks and 76 prior comparisons, 14 Lean inputs',
          'and kernel checks' if args.lean else '(text only)')


if __name__=='__main__':
    main()

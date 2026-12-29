"""Independent minimum checks for branch.py and executable Lean comparisons."""
from pathlib import Path
from itertools import product
from random import Random
import argparse
import os
import subprocess
import json

from branch import diamonds, solve, narrow
from check_probe import direct, tait
from foam import check
from examples import cases
from probe import Return
import mirror as M

ROOT=Path(__file__).resolve().parent
KNOWN=dict(empty=0,theta=3,tetrahedron=3,triangle_prism=3,cube=3,pentagon_prism=3,
           dodecahedron=3,disjoint_tetrahedra=6,K33_nonplanar=3,
           Petersen_nonplanar=None,bridge=None,loops=None)


def check_one(g,*,fine=False,fixed=None):
    stars=narrow(g.stars)
    ans=solve(stars,fine=fine,fixed=fixed)
    cols=list(tait(g))
    if ans['dots'] is not None:
        check(direct(cols,ans['dots'])==1,'independent sum')
    if not fixed:check(bool(cols)==(ans['cost'] is not None),'existence')
    return ans


def brute(g,fixed):
    # Directly over all legal full states, without the prefix elimination code.
    states=list(tait(g))
    options=[(fixed[e],) if e in fixed else range(3) for e in range(g.n)]
    return min((sum(d) for d in product(*options) if direct(states,d)),default=None)


def full_cube():
    g=cases()['cube']
    states=list(tait(g))
    check(len(states)==24,'cube colorings')
    # Panel of 3^6 x 3^6. Each entry is the XOR of all 24 weighted terms.
    words=list(product(range(3),repeat=6))
    def side(k):
        return [[sum(x*y for x,y in zip(c[k:k+6],r))%3 for c in states] for r in words]
    left,right=side(0),side(6)
    bycost=[0]*25
    table=[[1+(i+j)%3 for j in range(3)] for i in range(3)]
    count=0
    for a,x in zip(words,left):
        for b,y in zip(words,right):
            z=0
            for i,j in zip(x,y):z^=table[i][j]
            check(z in (0,1),'cube bit')
            bycost[sum(a)+sum(b)]+=z
            count+=1
    check(count==3**12 and sum(bycost)==87480,'cube coverage')
    check(next(i for i,v in enumerate(bycost) if v)==solve(g.stars,reorder=True)['cost'],'minimum')
    print('cube',count,sum(bycost),bycost)


def audit_options():
    rng=Random(9438)
    n=0
    for k in ['theta','tetrahedron','triangle_prism','cube','K33_nonplanar','Petersen_nonplanar']:
        g=cases()[k]
        for i in range(18):
            free=set(rng.sample(range(g.n),i%(min(g.n,6)+1)))
            fixed={e:rng.randrange(3) for e in range(g.n) if e not in free}
            want=brute(g,fixed)
            for f in (True,False):
                check(check_one(g,fine=f,fixed=fixed)['cost']==want,'preset cost')
            n+=1
    print('direct preset minima',n)


def agreement():
    for n,k in [(3,1),(4,1),(5,1),(5,2),(10,2)]:
        s,m=M.sample(n,k)
        rings=M.arrange(s,m)
        preset={e:int(e in M.roots(rings)) for v in rings for e,_ in v}
        ids,Z,_=M.table(rings)
        expected=min((sum(d)+sum(preset.values()) for d,y in
                      zip(product(range(3),repeat=len(ids)),Z) if y),default=None)
        ans=solve(s,reorder=True,fixed=preset)
        check(expected==ans['cost'],'mirror table minimum')
        print('preset',n,k,len(Z),expected)


def lean():
    # #eval checks the executable readback. Universal correctness belongs
    # to Branch.optimal, Branch.all_zero and Branch.fast_iff, not to this test.
    folder=ROOT.parent/'Lean'
    chunks=['import FifteenBranchFast','namespace Xinghan.Marked.Branch',
            'def sample (m : Nat) (fs : List (Star Nat)) : List Nat :=',
            '  match fast fs with',
            '  | none => [9]',
            '  | some d => (List.range m).map fun i => dots (d i)']
    wanted=[]
    for name in ['empty','theta','loops','tetrahedron','bridge','triangle_prism','cube',
                 'K33_nonplanar','pentagon_prism','Petersen_nonplanar','disjoint_tetrahedra']:
        s=narrow(cases()[name].stars)
        ans=solve(s,fine=True)
        wanted.append([9] if ans['dots'] is None else list(ans['dots']))
        chunks.append('#eval sample '+str(ans['edges'])+' '+repr(list(s)))
    cmd=subprocess.run(['lean','-j','2','--stdin'],cwd=folder,encoding='utf8',
        input='\n'.join(chunks)+'\n',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env=dict(os.environ,LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    if cmd.returncode:raise ValueError(cmd.stdout)
    parsed=[json.loads(s) for s in cmd.stdout.splitlines() if s.strip()]
    check(parsed==wanted,'Lean tag '+repr((parsed,wanted)))
    print('PASS Lean executable tags',len(wanted))


def main(full,with_lean):
    for name,cost in KNOWN.items():
        if name=='dodecahedron' and not full:continue
        g=cases()[name]
        ans=check_one(g)
        check(ans['cost']==cost,'minimum '+name)
        if g.n<=9:check(brute(g,{})==cost,'brute '+name)
        if g.n<=15:check(check_one(g,fine=True)['cost']==cost,'fine '+name)
        print(name,ans['cost'],ans['peak'],ans['tried'])
    audit_options()
    agreement()
    for n in list(range(1,13))+([1001] if full else []):
        r=solve(diamonds(n))
        check((r['cost'],r['width'],r['peak'],r['tried'])==
              (3*((n+2)//3),4,6,126*n+67),'diamond ring')
        if n<=2:check(direct(list(tait(Return(diamonds(n)))),r['dots'])==1,'direct ring')
    print('diamonds',n,r['vertices'],r['edges'],r['cost'],r['tried'])
    if full:full_cube()
    if with_lean:lean()
    print('PASS minimum readings')


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--full',action='store_true')
    p.add_argument('--lean',action='store_true')
    a=p.parse_args()
    main(a.full,a.lean)

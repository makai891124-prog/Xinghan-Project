"""Export and kernel-check a fixed marked certificate against its boundary.

Run from a clean checkout after lake build. No arbitrary Lean text is read
from a certificate: only validated natural numbers are rendered. A generated
file checks the algebra and the actual vertex/edge headers, not the embedding.
"""
from __future__ import annotations
from pathlib import Path
import argparse, hashlib, json, os, subprocess
from challenge import inputs, key, verify
from directions import validate
from foam import check, forms, indices
from spheres import relabel

HERE=Path(__file__).resolve().parent
BASE=HERE/'checks'


def read(name):
    return json.loads((BASE/(name+'.json')).read_bytes())


def examples():
    for x in read('sweep')['certificates']:
        sol=dict(dots=x['dots'],route=[1<<i for i in x['order']])
        sol['hits']=validate(len(x['cups']),x['factors'],sol['dots'],sol['route'])
        yield 'pilot-'+x['tag'],x['rotation'],x['steps'],sol
    for x in read('directions')['certificates']:
        yield 'mixed-'+str(x['attempt']),x['rotation'],x['steps'],x
    # Keep the 33 first-pass successes, then both reroutes and both larger searches.
    answers={a['tag']:a for a in read('rescue')}
    for (tag,vs),p,x in zip(inputs(),read('challenge-plan')['items'],read('challenge')['items'],strict=True):
        check(tag==p['tag']==x['tag'],'wrong order')
        g=relabel(vs,p['seed'],p['mirror'])
        if x['pairs']['status']=='hit':
            yield 'trial-'+tag,g,x['steps'],x['pairs']['solution']
        elif answers[tag]['reason']=='budget':
            r=answers[tag]['certificate']
            yield 'long-'+tag,g,r['steps'],r['solution']
        else:
            for j,r in enumerate(answers[tag]['alternatives']):
                yield 'reroute-'+str(j),g,r['steps'],r['solution']


def nat(i):
    check(type(i) is int and 0<=i<10000,'literal outside range')
    return str(i)


def vector(xs):
    return '['+','.join(map(nat,xs))+']'


def array(vs):
    return '[\n  '+',\n  '.join(vector(x) for x in vs)+']'


def source(g,film,sol):
    verify(g,film,sol)
    seeds,fs,labs=forms(film)
    check(sorted(labs)==list(range(len(labs))),'expected contiguous edge names')
    edges='[\n  '+',\n  '.join('('+','.join(map(nat,v))+')' for v in g)+']'
    labels=array(indices(labs[i]) for i in range(len(labs)))
    spec=[list(indices(m)) for m in sol['route']]
    return f"""import FifteenRise

set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

namespace Witness
open Xinghan.Marked

def net : List (Star Nat) := {edges}
def tags : List (List Nat) := {labels}
def lab (e : Nat) := tags[e]?.getD []
def ls : List (List Nat) := {array(indices(m) for m in fs)}
def s : List Nat := {vector(w[0] for w in spec)}
def vs : List (List Nat) := {array(w[1:] for w in spec)}
def amounts : List Nat := {vector(sol['dots'])}
def d (i : Nat) := amounts[i]?.getD 0

theorem ports : fits net lab ls = true := by decide
theorem seen : used s ls := by
  have ok : ls.all (fun l => l.all (fun i => decide (i ∈ s))) = true := by decide
  simpa only [List.all_eq_true,decide_eq_true_eq,used] using ok
theorem routes : directions s vs (bundle s d ls) = true := by decide
theorem certificate : degreeZero s ls d ∧ doubled s ls d = 1 ∧
    Proper net (recoverColor lab s d vs ls) := by
  have a := mixed_sound (by decide) routes
  exact ⟨a.1,a.2,recover_ok ports seen routes⟩
#print axioms certificate
end Witness
"""


def run(src):
    lean=HERE.parent/'Lean'
    path=lean/'.lake/build/lib/lean'
    check((path/'FifteenRise.olean').is_file(),'first build the Lean project')
    r=subprocess.run(['lean','--stdin'],cwd=lean,input=src.encode(),capture_output=True,
                     env=dict(os.environ,LEAN_PATH=str(path)),timeout=360)
    log=(r.stdout+r.stderr).decode('utf8',errors='replace')
    check(r.returncode==0 and 'Witness.certificate' in log and 'sorryAx' not in log
          and 'warning:' not in log,log[:1600])
    if 'depends on axioms: [' in log:
        axioms=log.split('depends on axioms: [')[-1].split(']')[0].split(', ')
        check(set(axioms)<={'propext','Quot.sound','Classical.choice'},'unexpected axiom')
    return log.strip()


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('name',help='list, all or one name, for example trial-quarters')
    ap.add_argument('--out',type=Path,help='optional directory for generated .lean files')
    ap.add_argument('--check',action='store_true',help='run Lean on the emitted declarations')
    args=ap.parse_args()
    found=0
    for name,g,film,sol in examples():
        if args.name=='list':
            print(name,len(g))
            continue
        if args.name not in ('all',name):
            continue
        check(all(c.isalnum() or c=='-' for c in name),'tag')
        found+=1
        src=source(g,film,sol)
        if args.out:
            args.out.mkdir(parents=True,exist_ok=True)
            (args.out/(name+'.lean')).write_bytes(src.encode())
        digest=hashlib.sha256(src.encode()).hexdigest()
        if args.check:
            print(name,len(g),digest,run(src),flush=True)
        elif not args.out and args.name!='all':
            print(src)
        else:
            print(name,len(g),digest)
    if args.name!='list':
        check(found>0,'no such certificate')
        if args.name=='all':
            check(found==76,'unexpected size')

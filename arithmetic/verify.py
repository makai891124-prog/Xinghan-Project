"""Recompute hashes, counts, audit logs and optionally all Lean proofs."""
import hashlib, json, os, subprocess as sp, sys, tempfile
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parent
def read(name):return json.loads((root/name).read_bytes())
def check(condition,descr):
    if not condition:raise ValueError(descr)
def run():
    if not __debug__:raise RuntimeError('Do not run with -O')
    for line in (root/'SHA256SUMS.txt').read_text(encoding='utf8').splitlines():
        digest,name=line.split('  ',1)
        check(hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,'file changed: '+name)
    man=read('manifest.json')
    for p,v in man['prior_verified'].items():
        check(hashlib.sha256((root/'lean'/p).read_bytes()).hexdigest()==v,'dependency '+p)
    names=set()
    for f,entry in man['audits'].items():
        proof=(root/'lean'/f).read_text('utf8')
        lines=[s.split()[-1] for s in proof.splitlines() if s.startswith('#print axioms ')]
        logs=(root/entry['log']).read_text('utf8').splitlines()
        check(len(logs)==len(lines)==entry['count'],'count '+f)
        for name,row in zip(lines,logs):
            check(row.startswith("'"+name+"' ") and row.endswith(('does not depend on any axioms','[propext]','[propext, Classical.choice, Quot.sound]', '[propext, Quot.sound]')),'audit '+name)
            names.add(name)
    check(len(names)==man['distinct_names'],'declarations')
    print('Audits matched',len(names),'distinct declaration names',flush=True)
    if '--manifest' in sys.argv:return
    script=[sys.executable,'-B','-X','utf8']
    def replay(f,*args):
        return json.loads(sp.check_output(script+[str(root/(f+'.py')),*args]))
    sp.run(script+[str(root/'finite_checks.py')],check=True)
    sp.run(script+[str(root/'crosscheck_swap.py')],check=True)
    for f in ('r3checks','r4blue','r5cube','r5int','r5unit','r5uniform','r6floor','r6even','r6capacity','r6cube6','r6hybrid','r6star','r6joint','r7blue','r8test','r10check'):
        print('Recomputing',f,flush=True)
        check(replay(f)==read(f+'.json'),'mismatch '+f)
    check(replay('r4blue','--scan')==read('r4bluescan.json'),'scan')
    sp.run(script+[str(root/'r7four.py'),'--verify',str(root/'r7four.json')],check=True)
    band=root/'even-band'
    check(sp.check_output(script+[str(band/'audit_exceptions.py')]).decode('utf8').splitlines()==(band/'independent.txt').read_text('utf8').splitlines(),'central band')
    if '--early' in sys.argv:return
    for f in ('r12red','r12cross','r13blue','r13red','r13independent','r14kneser','r14red','r14hard','r14measure','r15blue','r15end','r15graph','r16even','r16fifty','r16red','r16blue','r17twelve','r17blue','r18blue','r18check','r19blue','r19stress2','r19dyadic','r20blue','r20cost','r20verifycost','r20empty2','r21grid','r21blue','r21ratio','r22cert','r22counter','r23rough','r23patch','r24price','r24eighteen','r24thirtyone','r25pivot','r25tau','r25large','r25eight','r26blue','r26echo','r26first','r26shifts','r26bern','r26limit','r26parallel','r26tensorblue','r26holes','r26cross','r26tensorcross','r27blue','r27cube','r27swap','r27hardshield','r27reddegree'):
        sp.run(script+[str(root/(f+'.py'))],check=True)
    for f in ('r20empty','r12select','r12check','r12parity','r12million','r13query'):
        check(replay(f)==read(f+'.json'),'mismatch '+f)
    sums=read('r12range.json')
    def lines(f):return (root/f).read_bytes().splitlines()
    misses=list(map(int,lines('r12miss.txt')))
    check(misses==sorted(set(misses)) and len(misses)==18809 and max(misses)==1027316,'miss list')
    check(sums['centers']==249994494 and sums['eight']==249975685 and sums['eight']+len(misses)==sums['centers'],'counts')
    check(read('r12repeat.json')['success']==sums['eight'],'independent count')
    check(len(lines('r12left.txt'))==18 and read('r12cover.json')['count']['6']==18791,'other centers')
    print('Integer tree and rational weights checked at 23276. 4,000 large rows reconstructed.',flush=True)
    if '--quick' not in sys.argv:
        check(replay('r9single')==read('r9multi.json'),'r9single')
        check(replay('r9all')==read('r9all.json'),'r9all')
        import shutil
        with tempfile.TemporaryDirectory() as t:
            folder=Path(t)
            for f in ['r12repeat','r12cover','r12range']:
                shutil.copyfile(root/(f+'.py'),folder/(f+'.py'))
            def rerun(f):
                return json.loads(sp.check_output(script+[str(folder/(f+'.py'))]))
            if '--both' in sys.argv:
                check(rerun('r12range')==sums,'original search')
                check((folder/'r12miss.txt').read_bytes().splitlines()==lines('r12miss.txt'),'misses')
            else:
                shutil.copyfile(root/'r12miss.txt',folder/'r12miss.txt')
            check(rerun('r12repeat')==read('r12repeat.json'),'bulk success')
            check(rerun('r12cover')==read('r12cover.json'),'complement search')
            check((folder/'r12left.txt').read_bytes().splitlines()==lines('r12left.txt'),'residual list')
            check(replay('r12bigcheck')==read('r12bigcheck.json'),'trial division')
            print('Whole interval covered, excepted centers and large example verified.',flush=True)
    check(all(t['takes_cuts']==False and not t['catalogue']['proved'] for t in read('targets.json')),'targets')
    print('Checked archive and logs. No GRH verification or asymptotic inference.',flush=True)
    if '--lean' not in sys.argv:return
    env=dict(os.environ,PYTHONUTF8='1')
    tool=sp.check_output(['lean','--version'],cwd=root/'lean',text=True)
    check('4.36.0' in tool,'Expected Lean 4.36.0')
    lib=[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    with tempfile.TemporaryDirectory() as tmp:
        env['LEAN_PATH']=os.pathsep.join([tmp]+lib)
        for name in [*man['order'],'CentralBand.lean','Review.lean']:
            print('Checking',name,flush=True)
            out=Path(tmp)/Path(name).with_suffix('.olean')
            out.parent.mkdir(exist_ok=True,parents=True)
            args=['lean','-j','2','-DautoImplicit=false','-DrelaxedAutoImplicit=false','--tstack=131072','-o',str(out),name]
            if name in ('CentralBand.lean','Review.lean'):
                args[0:1]=['lean','+leanprover/lean4:v4.36.0']
                sp.run(args,cwd=band,env=env,check=True)
            elif name in man['audits']:
                log=sp.check_output(args,cwd=root/'lean',env=env).decode('utf-8')
                check(log.replace('\r\n','\n').replace('\n ',' ').splitlines()==(root/man['audits'][name]['log']).read_text(encoding='utf8').splitlines(),'audit changed')
                print(name,'axioms checked')
            else:
                sp.run(args,cwd=root/'lean',env=env,check=True)
        # Check coexistence of the per-round modules and replay every query together.
        combined = Path(tmp) / 'Integrated.lean'
        queries, expected = [], []
        for name, entry in man['audits'].items():
            body = (root/'lean'/name).read_text(encoding='utf8')
            queries.extend(line for line in body.splitlines() if line.startswith('#print axioms '))
            expected.extend((root/entry['log']).read_text(encoding='utf8').splitlines())
        imports = ['import '+name[:-5].replace('/', '.') for name in man['order'] if name not in man['audits']]
        combined.write_text('\n'.join(imports+queries)+'\n',encoding='utf8')
        log = sp.check_output(['lean','-j','2','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                               '--tstack=131072',str(combined)],cwd=root/'lean',env=env).decode('utf8')
        check(log.replace('\r\n','\n').replace('\n ',' ').splitlines()==expected,'combined audit')
        print('Combined audit matched',len(queries),'queries')
if __name__=='__main__':run()

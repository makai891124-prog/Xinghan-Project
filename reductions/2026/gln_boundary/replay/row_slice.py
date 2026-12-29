"""Replay the exact 51-source RowCut dependency slice. Uses only Python stdlib.
Stage 1, from a directory containing row-sources.json:
  python row_slice.py extract /path/to/bare.git /path/to/new-work
Stage 2, from the extracted work directory with the pinned Lean packages available:
  lake exe cache get Mathlib
  lake env python /path/to/row_slice.py build --jobs 2
The Lean files in an untrusted general repository may execute code. This script
accepts only the indexed revision. Use a fresh directory and review sources.
"""
import argparse,hashlib,json,re,subprocess as sp
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

COMMIT='9924a353b78b2920c20fdf585ae0e302d6206451'
PREFIX='AbcFoundations.Diagonal.Splitting.'
NAMES=['prod_corners_of_row','wires_sdOf_eq_ite','sum_eq_sum_sum_wires','sum_option_curry',
       'exists_slots','prod_sum_diag','Row.mono','Row.net','Row.send','square_eq',
       'sideOf_net','sideOf_support','Row.cut']
FLAGS=['-j2','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3']
def require(ok,error):
    if not ok:raise ValueError(error)
def sha(b):return hashlib.sha256(b).hexdigest()
def src(m):
    require(re.fullmatch('[a-zA-Z0-9_.]+',m) and m.startswith('AbcConjecture.') and '..' not in m,m)
    return Path(m.replace('.','/')+'.lean')
def extract(gitdir,out):
    def show(p):
        return sp.check_output(['git','-C',str(gitdir),'show',COMMIT+':'+p])
    rows=json.loads(Path(__file__).with_name('row-sources.json').read_bytes())
    require(canon(rows)=='22edde94e7c179404f0be993a73cb3f33358bcfa70a54e3830032fbf0b768e8c','unexpected slice')
    out.mkdir(parents=True,exist_ok=False)
    for key,digest in [
        ('lean-toolchain','d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b'),
        ('lakefile.toml','e9a33c946218844c0e298d9003b24b16bc49a1dce4712fbdc1ddfb83f10ebb62'),
        ('lake-manifest.json','204a869a4f504fc120c8a0a5d3634062f7e1f058826c0095786987bf63ad762e')]:
        dat=show(key)
        require(sha(dat)==digest,key)
        (out/key).write_bytes(dat)
    for row in rows:
        name=src(row['module'])
        data=show(name.as_posix())
        require(sha(data)==row['sha256'],name)
        dest=out/name
        dest.parent.mkdir(exist_ok=True,parents=True)
        dest.write_bytes(data)
    (out/'closure.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8')
    print('extracted',len(rows),COMMIT)
def canon(rows):
    return sha(json.dumps(rows,sort_keys=True,separators=(',',':')).encode())
def build(jobs):
    rows=json.loads(Path('closure.json').read_bytes())
    require(canon(rows)=='22edde94e7c179404f0be993a73cb3f33358bcfa70a54e3830032fbf0b768e8c','unexpected module list')
    tool=sp.check_output(['lean','--version'],encoding='utf8').strip()
    require('4.34.1' in tool and '5045d0056413266e57c625dcd7c365b10e377c52' in tool,tool)
    manifest=Path('lake-manifest.json').read_bytes()
    require(sha(manifest)=='204a869a4f504fc120c8a0a5d3634062f7e1f058826c0095786987bf63ad762e','manifest changed')
    for pkg in json.loads(manifest)['packages']:
        pkgdir=Path('.lake/packages',pkg['name'])
        require(sp.check_output(['git','-C',str(pkgdir),'rev-parse','HEAD']).decode().strip()==pkg['rev'],pkg['name'])
    log=Path('row-logs')
    log.mkdir(exist_ok=True)
    root=Path('.lake/build/lib/lean')
    def compile_row(r):
        path=src(r['module'])
        require(sha(path.read_bytes())==r['sha256'],path)
        dest=root/path.with_suffix('.olean')
        dest.parent.mkdir(parents=True,exist_ok=True)
        cmd=['lean',*FLAGS,'-o',str(dest),str(path)]
        run=sp.run(cmd,stdout=sp.PIPE,stderr=sp.STDOUT)
        (log/(r['module']+'.log')).write_bytes(run.stdout)
        require(run.returncode==0 and dest.exists() and b'uses `sorry`' not in run.stdout,r['module'])
        print('OK',r['module'],flush=True)
        return r['module']
    done=set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for k in sorted({r['depth']for r in rows}):
            batch=[r for r in rows if r['depth']==k]
            require(all(set(r['imports'])<=done for r in batch),'dependency order')
            done.update(pool.map(compile_row,batch))
    check='import '+rows[-1]['module']+'\n'+''.join('#print axioms '+PREFIX+n+'\n'for n in NAMES)
    run=sp.run(['lean',*FLAGS,'--stdin'],input=check.encode(),stdout=sp.PIPE,stderr=sp.STDOUT)
    (log/'audit.log').write_bytes(run.stdout)
    require(run.returncode==0,'entry check')
    axioms={}
    for name in NAMES:
        m=re.search(re.escape(PREFIX+name)+r"' depends on axioms: \[([^\]]*)\]",run.stdout.decode())
        require(m,name)
        deps=[x.strip()for x in m[1].split(',')]
        require(set(deps)<={'propext','Classical.choice','Quot.sound'},name)
        axioms[name]=sorted(deps)
    out={'commit':COMMIT,'lean_commit':'5045d0056413266e57c625dcd7c365b10e377c52',
         'flags':FLAGS,'modules':len(done),'closure':canon(rows),'manifest':sha(manifest),
         'axioms':axioms,'source':rows[-1]}
    Path('slice-result.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n',encoding='utf8')
    require(out==json.loads(Path(__file__).with_name('slice-result.json').read_bytes()),'result changed')
    print('PASS',len(done),'modules',len(axioms),'audited results')
def main():
    p=argparse.ArgumentParser()
    sub=p.add_subparsers(dest='cmd',required=True)
    x=sub.add_parser('extract')
    x.add_argument('gitdir',type=Path)
    x.add_argument('out',type=Path)
    y=sub.add_parser('build')
    y.add_argument('--jobs',type=int,default=2)
    args=p.parse_args()
    if args.cmd=='extract':extract(args.gitdir,args.out)
    else:build(args.jobs)
if __name__=='__main__':main()

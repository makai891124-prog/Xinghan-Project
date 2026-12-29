"""Recompile the pinned upstream M39 and compare its own Python record.

Use a local Git repository as input. This reads exactly three known blobs.
Review the third-party MIT sources before opting into execution.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

SHA = 'b65b0017274ef5c3ad89be543668510ed07f7b2f'
LEAN = 'M39_ChromaticTreeSpinHankelAndDescentCore'
MODULE = 'm39_chromatic_tree_spin_hankel_descent'
EXPECTED = {
    f'lean/{LEAN}.lean': '4bf8d963bcc03baca12f4754d3332a4f04da2a1c26a84e5954bf077f348bf614',
    f'das_math_toolkit/{MODULE}.py': '7f17149bdbca6bd5ad299996645bd523bd93a7c697b6107d46cae57e763960d4',
    'results/m39_benchmarks.json': 'a55d555de122b1eab7db66dbb19039f2519e62630b35df27d36908e17c47f4c6',
}


def require(x, why):
    if not x:
        raise ValueError(why)


def replay(repository, work):
    for src, wanted in EXPECTED.items():
        raw = subprocess.check_output(['git', '-C', str(repository), 'show', SHA+':'+src])
        require(hashlib.sha256(raw).hexdigest() == wanted, src)
        (work / Path(src).name).write_bytes(raw)
    lean = ['lean', '+leanprover/lean4:v4.36.0']
    env = dict(os.environ, LEAN_PATH=str(work))
    def call(args):
        return subprocess.check_output(args, cwd=work, env=env).decode('utf8')
    version = call(lean+['--version'])
    require('611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version, version)
    targets = re.findall(r'^theorem (\w+_core)\b', (work/(LEAN+'.lean')).read_text('utf8'), re.M)
    require(len(targets) == len(set(targets)) == 8, 'expected eight headline declarations')
    call(lean+['-j','2','-o',LEAN+'.olean',LEAN+'.lean'])
    audit = 'import '+LEAN+'\nopen DAS.MathToolkit.M39\n'
    audit += ''.join('#print axioms '+name+'\n' for name in targets)
    (work/'Audit.lean').write_bytes(audit.encode('utf8'))
    out = call(lean+['-j','2','Audit.lean'])
    for name in targets:
        require("'DAS.MathToolkit.M39."+name+"' does not depend on any axioms" in out, name)
    program = ('import json,sys;sys.path.insert(0,sys.argv[1]);import '+MODULE+
               ' as m;print(json.dumps(m.benchmark_'+MODULE+'()))')
    actual = json.loads(call([sys.executable,'-I','-B','-X','utf8','-c',program,str(work)]))
    require(actual == json.loads((work/'m39_benchmarks.json').read_bytes()), 'benchmark changed')
    return dict(commit=SHA, declarations=targets, python_equals_upstream=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repository', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='spin-m39-') as tmp:
        print(json.dumps(replay(args.repository, Path(tmp)), indent=2))

"""Independent checks for the two widths, filters, reversals and dot budget."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import random
import subprocess
import ports as P

HERE = Path(__file__).resolve().parent
check = P.require
COUNTS = dict(theta=2, tetrahedron=2, triangle_prism=2, cube=8, pentagon_prism=10,
              K33_nonplanar=4, Petersen_nonplanar=0, bridge=0, loops=0, dodecahedron=20)


def by_edges(rows, m):
    """Backtrack on actual edges. Fix edge zero, quotienting only cyclic shifts."""
    if any(len(set(r)) != 3 for r in rows):
        return set()
    x = [-1]*m
    x[0] = 0
    out = set()
    adj = [set().union(*(r for r in rows if e in r)) - {e} for e in range(m)]

    def visit():
        if -1 not in x:
            out.add(tuple(x))
            return
        e = max((e for e, v in enumerate(x) if v < 0),
                key=lambda i: len({x[j] for j in adj[i]} - {-1}))
        for t in {0, 1, 2} - {x[j] for j in adj[e]}:
            x[e] = t
            visit()
            x[e] = -1
    visit()
    return out


def direct(states, d):
    """Sum over all three shifts for every state. 1,2,3 are nonzero GF4."""
    ans = 0
    for x in states:
        z = sum(a*b for a, b in zip(x, d))
        for j in range(3):
            ans ^= 1 + (z+j*sum(d)) % 3
    return ans


def bipartite(r):
    sides = {0: 1}
    todo = [0]
    while todo:
        v = todo.pop()
        for a in r['stars'][v]:
            w = sum(r['pairs'][a]) - v
            if w in sides:
                if sides[w] == sides[v]:
                    return False
            else:
                sides[w] = -sides[v]
                todo.append(w)
    return True


def audit(g, expected=None):
    r = P.strip(g)
    n, k, plan = r['n'], r['k'], r['plan']
    check(k == n//2 - int(not bipartite(r)), 'two widths')
    check(r['cost'] == (k+2)//3*3, 'dot budget')
    states = by_edges(g.stars, g.n)
    if expected is not None:
        check(len(states) == expected, 'fixed quotient size')
    lifted = set()
    for signs in product((1, -1), repeat=k):
        x, bad = P.interpret(r, signs)
        for v, star in enumerate(g.stars):
            vals = [x[e] for e in star]
            check(sum(vals) % 3 == 0, 'totals')
            check((len(set(vals)) == 1) == (v in bad), 'zero turns')
            if v in r['selected']:
                check((vals[0]-vals[1]-signs[r['selected'].index(v)]) % 3 == 0, 'tune')
        if not bad:
            lifted.add(tuple((a-x[0]) % 3 for a in x))
    check(states == lifted, 'edge reconstruction')
    first = None
    for j, word in enumerate(product((0, 1), repeat=len(plan))):
        d = P.place(g, plan, word)
        z = direct(states, d)
        check(z == int(r['lights'][j]), 'lamp disagrees with edge sum')
        check(sum(d) % 3 == 0 and sum(d) <= r['cost'], 'pad and merge')
        if z and first is None:
            first = j+1
    check(bool(first) == bool(states), 'completeness')
    check(r['leaf'] == (first or 2**len(plan)), 'search order')
    check(r['light'] == direct(states, r['dots']) == int(bool(states)), 'construction')
    check(sum(r['dots']) == r['spent'], 'spent')
    return r


def algebra():
    for i, a, b, k in product(range(3), repeat=4):
        if not i or a == b or not k:
            continue
        got = (1 + (k*b) % 3) ^ (1 + (k*(a-i)) % 3)
        check(got == ((1 + (k*a) % 3) if (b-a) % 3 == i else 0), 'two-port filter')


def stress(base):
    rng = random.Random(20261229)
    exercises = 0
    for name, g in base.items():
        if name not in P.SAMPLES or g.n > 15:
            continue
        for _ in range(5):
            perm = rng.sample(range(g.n), g.n)
            stars = [tuple(perm[e] for e in rng.sample(v, 3)) for v in g.stars]
            rng.shuffle(stars)
            audit(P.Return(stars), COUNTS[name])
            exercises += 1
    for name in ('disjoint_tetrahedra', 'empty', 'circle'):
        try:
            P.draw(base[name])
        except ValueError:
            continue
        raise AssertionError('invalid scope accepted')
    for data in [[(0, 1, 2)], [(0, 1, 2), (0, 1, 3)], [(0, 0)]]:
        try:
            P.draw(P.Return(data))
        except ValueError:
            continue
        raise AssertionError('invalid edge table')
    return exercises


def lean(records):
    folder = HERE.parent / 'Lean'
    src = """import FifteenPortsRun
open Xinghan.Marked Xinghan.Marked.Ports
def traceGrid (f : List (Star Nat)) (m : Nat) : List (List Nat) :=
  let ix := (selected f).map (fun v => f.idxOf v)
  let seed := play f (fun _ => true)
  [ix,(List.range m).map (fun e => dots (seed e))]
def sensor (f : List (Star Nat)) (m : Nat) : List (List Nat) :=
  let chosen := run f
  [(List.range m).map (fun e => dots (chosen e)),[if query f chosen = 1 then 1 else 0]]
"""
    want = []
    for r in records.values():
        args = f" {r['stars']} {len(r['pairs'])}"
        src += '#eval traceGrid' + args + '\n'
        want.append([r['selected'], P.interpret(r, (1,)*r['k'])[0]])
        if r['n'] <= 4:
            src += '#eval sensor' + args + '\n'
            want.append([r['dots'], [r['light']]])
    z = subprocess.run(['lean', '-j', '2', '--stdin'], cwd=folder, input=src,
                       encoding='utf8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       env=dict(os.environ, LEAN_PATH=str(folder/'.lake'/'build'/'lib'/'lean')))
    check(z.returncode == 0, z.stdout[:800])
    raw = z.stdout.strip()
    for v in want:
        got, t = json.JSONDecoder().raw_decode(raw)
        check(v == got, f'Lean {got} vs Python {v}')
        raw = raw[t:].strip()
    check(not raw, 'unexpected Lean output')
    print(f'Lean agrees on {len(want)} observations')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    args = parser.parse_args()
    algebra()
    base = P.examples.cases()
    records = {name: audit(base[name], COUNTS[name]) for name in P.SAMPLES}
    n = stress(base)
    if (HERE/'ports.html').exists():
        html = (HERE/'ports.html').read_text('utf8')
        data = json.loads(html.split('<script id="examples" type="application/json">')[1].split('</script>')[0])
        check(data == json.loads(json.dumps(records)), 'browser data')
    if args.lean:
        lean(records)
    print(f'PASS {len(records)} nets, {n} relabelings, '
          f'{sum(len(r["lights"]) for r in records.values())} leaves on original nets')


if __name__ == '__main__':
    main()

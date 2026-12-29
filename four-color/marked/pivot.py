"""Disk markings with a specified empty set, and a sound film-only heuristic.

Products are lists. Rows are bit sets; equal rows must not be coalesced.
The algorithm returns 'outside' for a wide step, distinct from a proved zero.
"""
from functools import reduce
from operator import xor

from foam import check, indices


def validate(n, rows):
    check(type(n) is int and n >= 0, 'bad dimension')
    check(all(type(a) is int and 0 <= a < (1<<n) for a in rows), 'bad row')


def split(rows, i):
    col = 1<<i
    return [x ^ col for x in rows if x & col], [x for x in rows if not x & col]


def step(rows, i):
    a, b = split(rows,i)
    if len(a) < 2:
        return 'no', (), len(a)
    if len(a) > 3:
        return 'outside', (), len(a)
    if len(a) == 3:
        b.insert(0,reduce(xor,a))
    return 'ok', tuple(b), len(a)


def rank(rows):
    table = {}
    for row in rows:
        while row:
            i = row.bit_length()-1
            if i not in table:
                table[i] = row
                break
            row ^= table[i]
    return len(table)


def finish(n, rows, live, fixed=None):
    """Canonical columns, or prescribed pivot columns for a given positive table."""
    dots = [0]*n
    if fixed is not None:
        # Set all twice-marked columns to zero before processing the others.
        mask = sum(1<<i for i in live if fixed[i] == 1)
        rows = [a & mask for a in rows]
    for i in live:
        a, b = split(rows,i)
        dots[i] = 1 if a else 2
        if fixed is not None and fixed[i] != dots[i]:
            return None
        rows = [a[0]^v for v in a[1:]]+b if a else b
    return None if rows else tuple(dots)


def control(n, rows, empty, fixed=None):
    """The order of empty is part of the input. Supports arbitrary row lengths."""
    validate(n,rows)
    blank = set(empty)
    check(len(empty)==len(blank) and all(type(i) is int and 0<=i<n for i in blank),
          'bad empty set')
    active = [i for i in range(n) if i not in blank]
    if fixed is not None:
        check(len(fixed)==n and all(type(x) is int and 0<=x<=2 for x in fixed), 'bad dots')
        check({i for i,x in enumerate(fixed) if not x}==blank, 'wrong empty set')
        check(sum(fixed)+len(rows)==2*n, 'degree')
    trace = []
    for i in empty:
        status, rows, k = step(rows,i)
        trace.append((i,k))
        if status != 'ok':
            return dict(status=status,trace=trace)
    value = finish(n, rows, active, fixed)
    actual = rank(rows)
    if fixed is None:
        check((value is not None)==(actual==len(rows)), 'row rank disagrees')
    if value is not None:
        check(sum(value)+len(rows)==2*len(active), 'bad residual degree')
    return dict(status='one' if value is not None else 'no',dots=value,trace=trace,
                residual=rows,rank=actual)


def order(n, rows, empty):
    """Move least frequent empty columns first. Leave the rest if blocked."""
    validate(n,rows)
    todo = set(empty)
    path = []
    while todo:
        i = min(todo, key=lambda x:(sum(k>>x & 1 for k in rows),x))
        path.append(i)
        todo.remove(i)
        status, rows, _ = step(rows,i)
        if status != 'ok':
            break
    return tuple(path + sorted(todo))


def read(n, rows, dots):
    path = order(n,rows,[i for i,d in enumerate(dots) if d==0])
    return control(n,rows,path,dots)


def propose(n, rows):
    """No known dots. Stop as soon as the residual map is onto.

    Try a two-hit column before a three-hit column. Among ties, prefer smaller
    rank deficiency, then a shorter merged row, then a smaller disk number.
    Failure of this policy is inconclusive.
    """
    validate(n,rows)
    original = tuple(rows)
    live = set(range(n))
    empty = []
    while rank(rows)<len(rows):
        if len(rows)>2*len(live) or 0 in rows:
            return dict(status='unresolved',partial=empty)
        candidate = []
        for i in sorted(live):
            status, trial, k = step(rows,i)
            if status=='ok' and 0 not in trial:
                candidate.append((k, len(trial)-rank(trial),
                                  trial[0].bit_count() if k==3 else 0, i, trial))
        if not candidate:
            return dict(status='unresolved',partial=empty)
        _,_,_,i,rows = min(candidate)
        live.remove(i)
        empty.append(i)
    answer = control(n,original,empty)
    check(answer['status']=='one','proposed non-basis')
    return answer

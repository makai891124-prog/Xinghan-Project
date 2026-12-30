"""An isolated example for the signed count and the four interior sites.
Run python -B diamond.py. No output from this script is a Lean premise.
"""
from collections import Counter
from common_six import shared
from itertools import product
from collections import deque
from probe_six import proper


def finish(s):
    """Read outside in order A B P C D Q. Interior is X Y L R."""
    a,b,p,c,d,q = s
    for x in sorted(set(range(4)) - {b,p,c}):
        for y in sorted(set(range(4)) - {d,q,a}):
            for left in sorted(set(range(4)) - {y,a,b,x}):
                for right in sorted(set(range(4)) - {x,c,d,y,left}):
                    yield x,y,left,right


def neighbours(s):
    for i, a in enumerate(s):
        for b in range(4):
            if a == b:
                continue
            comp = {i}
            todo = [i]
            while todo:
                j = todo.pop()
                for k in ((j+1) % 6, (j-1) % 6):
                    if s[k] in (a,b) and k not in comp:
                        comp.add(k)
                        todo.append(k)
            t = tuple((x^a^b) if h in comp else x for h,x in enumerate(s))
            assert proper(t)
            yield t, (a,b,tuple(sorted(comp)))


def exit_path(start):
    seen = {start}
    todo = deque([(start, [])])
    while todo:
        s, path = todo.popleft()
        result = next(finish(s), None)
        if result is not None:
            return path, s, result
        for t, move in neighbours(s):
            if t not in seen:
                seen.add(t)
                todo.append((t, path+[(move,t)]))
    raise AssertionError('no path')


def check_sign():
    matrix = [[shared((0,1,x,1,0,y)) - 2 for y in (1,2,3)] for x in (0,2,3)]
    signs = (1,-1,1)
    total = sum(matrix[i][j]*signs[i]*signs[j] for i,j in product(range(3), repeat=2))
    assert matrix == [[0,1,1],[1,1,2],[1,2,1]] and total == -2
    # Omitting at most one of the three colours always leaves a
    # nonnegative score. Every product is then nonnegative.
    for blocked in (None,0,1,2):
        assert sum(signs[k] for k in range(3) if k != blocked) >= 0
    print('conditional matrix per unit', matrix, 'signed sum', total)


def demo():
    check_sign()
    start = (0,1,0,1,0,1)
    assert not list(finish(start))
    path, end, inside = exit_path(start)
    print('start', start, 'moves', path, 'interior', inside)
    assert end == (2,1,0,1,0,1) and inside == (3,3,0,2)
    # Only the graph whose exterior is a bare hexagon.
    counts = Counter(len(exit_path(t)[0]) for t in product(range(4), repeat=6) if proper(t))
    assert counts == {0:384,1:348}
    print('bare exterior, minimum switches and number of initial rows', sorted(counts.items()))


if __name__ == '__main__':
    demo()

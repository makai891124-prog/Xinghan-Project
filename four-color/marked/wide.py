"""The last empty disk may touch arbitrarily many rows.

Use a row dependence to reduce to one ordinary binary system. The input is
a product of linear forms (bit masks), without any coloring. A dependent
packet is identified by row positions, even when some factors are equal.
"""
from __future__ import annotations
from foam import check, indices
import pivot


def relation(rows):
    """Return a nonempty tuple of indices with zero XOR, or None for full rank."""
    basis = {}
    for j,row in enumerate(rows):
        combination = 1<<j
        while row:
            v = row.bit_length()-1
            if v not in basis:
                basis[v] = (row,combination)
                break
            r,t = basis[v]
            row ^= r
            combination ^= t
        if not row:
            return tuple(indices(combination))
    return None


def shorter(rows,x,dep):
    """First dependent row is rebuilt. The second is the reference row."""
    m = 1<<x
    group = set(dep)
    check(len(group)==len(dep)>0 and min(group)>=0 and max(group)<len(rows),
          'dependency positions')
    check(pivot.reduce(pivot.xor,(rows[j] for j in dep))==0,'bad relation')
    hits = [rows[j]^m for j in dep if rows[j]&m]
    if not hits:
        return None
    check(len(hits)%2==0,'odd hits inside a dependency')
    _,q,*a = hits
    b = [rows[j] for j in dep if not rows[j]&m]
    h = [row for j,row in enumerate(rows) if j not in group]
    result = tuple([r^q for r in a]+b+[r&~m for r in h])
    check(len(result)+2==len(rows),'length')
    return dict(x=x,q=q,a=a,b=b,h=h,rows=result)


def last(n,rows,x,live,dep=None,fixed=None):
    """Only x must be empty among live disks. No search over dot assignments."""
    pivot.validate(n,rows)
    check(0<=x<n and (live>>x)&1 and 0<=live<1<<n and
          all(r&~live==0 for r in rows),'inactive column')
    active = tuple(indices(live^(1<<x)))
    if fixed is not None:
        check(len(fixed)==n and all(type(v) is int and v in (0,1,2) for v in fixed),
              'bad fixed table')
        check(all((fixed[i]>0)==(i in active) for i in range(n)),'empty mismatch')
        check(sum(fixed)+len(rows)==2*live.bit_count(),'fixed degree')
    if dep is None:
        dep = relation(rows)
    if dep is None:
        return dict(status='outside')
    packet = shorter(rows,x,dep)
    if not packet:
        return dict(status='no',reason='miss',dep=dep)
    t = packet['rows']
    rank = pivot.rank(t)
    dots = pivot.finish(n,t,active,fixed)
    if fixed is None:
        check((dots is not None)==(rank==len(t)),'independent rank check')
    if dots is not None:
        check(sum(dots)+len(rows)==2*live.bit_count(),'output degree')
    return dict(status='one' if dots is not None else 'no',reason='packet',
                dep=dep,packet=packet,rank=rank,dots=dots)


def complete(n,rows,prefix):
    """Zero or one more empty disk after a successful narrow prefix."""
    s = pivot.control(n,rows,prefix)
    if s['status']=='outside':
        return dict(status='outside')
    if s['status']=='one':
        return dict(status='one',reason='positive',dots=s['dots'])
    if 'residual' not in s:
        return dict(status='no',reason='too few hits')
    r = s['residual']
    live = ((1<<n)-1)^sum(1<<i for i in prefix)
    a = relation(r)
    check(a is not None,'deficient but no dependency')
    for x in indices(live):
        result = last(n,r,x,live,dep=a)
        if result['status']=='one':
            return result
    return dict(status='no',reason='at most one additional blank',dep=a)

def other(rows,dep,x):
    """Every other letter touched by this dependence must stay positive."""
    mask = 0
    for j in dep:
        mask |= rows[j]
    return mask&~(1<<x)


def choose_group(rows,forbidden):
    """Try the submatrix avoiding all specified columns."""
    idx = [j for j,r in enumerate(rows) if not r&forbidden]
    d = relation([rows[j] for j in idx])
    return None if d is None else tuple(idx[j] for j in d)


def inspect(n,rows,moves,prescribed=None):
    """Replay the proposed path from scratch. Invalid moves are rejected."""
    pivot.validate(n,rows)
    live = (1<<n)-1
    items = [m if type(m) is int else m['x'] for m in moves]
    check(len(set(items))==len(items) and all(0<=i<n for i in items),'path')
    positive = tuple(i for i in range(n) if i not in items)
    if prescribed is not None:
        check(len(prescribed)==n and all(type(i) is int and 0<=i<=2 for i in prescribed),
              'prescription')
        check([i for i,d in enumerate(prescribed) if d]==list(positive),'support')
        check(sum(prescribed)+len(rows)==2*n,'degree')
    length = len(rows)
    for m,x in zip(moves,items,strict=True):
        if type(m) is int:
            status,rows,_ = pivot.step(rows,x)
            check(status=='ok','bad narrow step')
        else:
            check(not other(rows,m['dep'],x)&sum(1<<i for i in items),'later empty inside relation')
            packet = shorter(rows,x,m['dep'])
            check(packet and packet==m['packet'],'bad layout')
            rows = packet['rows']
        live ^= 1<<x
        check(all(row&~live==0 for row in rows),'stale letter')
    check(len(rows)+2*len(items)==length,'degree change')
    dots = pivot.finish(n,rows,positive,prescribed)
    rank = pivot.rank(rows)
    if prescribed is None:
        check((dots is not None)==(rank==len(rows)),'rank mismatch')
    if dots is not None:
        check(sum(dots)+length==2*n,'degree mismatch')
    return dict(status='one' if dots is not None else 'no',reason='binary',
                moves=moves,dots=dots,rank=rank,residual=rows)


def move(rows,x,dep):
    packet = shorter(rows,x,dep)
    check(packet is not None,'no pair')
    return dict(x=x,dep=dep,packet=packet,hits=sum((r>>x)&1 for r in rows))


def peel(n,rows,empty,fixed=None):
    """A sound path finder for one given set. 'outside' means no conclusion."""
    pivot.validate(n,rows)
    check(len(set(empty))==len(empty) and all(type(i) is int and 0<=i<n for i in empty),
          'blank set')
    if fixed is not None:
        check(len(fixed)==n and all(v in (0,1,2) for v in fixed)
              and sum(fixed)+len(rows)==2*n,'fixed')
        check(set(empty)=={i for i,v in enumerate(fixed) if v==0},'dots and blanks')
    todo = sum(1<<i for i in empty)
    r = tuple(rows)
    moves = []
    while todo:
        k,x = min((sum((m>>i)&1 for m in r),i) for i in indices(todo))
        if k<=1:
            return dict(status='no',reason='too few hits',moves=moves,x=x)
        if k<=3:
            r = pivot.step(r,x)[1]
            moves.append(x)
        else:
            d = choose_group(r,todo)
            if d is not None:
                return dict(status='no',reason='miss',moves=moves,dep=d)
            for x in indices(todo):
                d = choose_group(r,todo^(1<<x))
                if d is not None:
                    m = move(r,x,d)
                    moves.append(m)
                    r = m['packet']['rows']
                    break
            else:
                return dict(status='outside',reason='no local dependence',moves=moves)
        todo ^= 1<<x
    return inspect(n,rows,moves,fixed)


def offer(n,rows,start=()):
    """Try to find *some* table. Prefix uses the two- and three-hit rule."""
    pivot.validate(n,rows)
    narrow = pivot.control(n,rows,start)
    if 'residual' not in narrow:
        return dict(status='outside',reason='bad prefix',moves=list(start))
    r = tuple(narrow['residual'])
    free = ((1<<n)-1)^sum(1<<i for i in start)
    moves = list(start)
    while True:
        dep = relation(r)
        if dep is None:
            return inspect(n,rows,moves)
        opts = []
        for i in indices(free):
            k = sum((w>>i)&1 for w in r)
            if k<2:
                continue
            if k<=3:
                nxt = pivot.step(r,i)[1]
                locked = 0
                entry = i
            elif any((r[j]>>i)&1 for j in dep):
                entry = move(r,i,dep)
                nxt = entry['packet']['rows']
                locked = other(r,dep,i)
            else:
                continue
            if 0 in nxt:
                continue
            score = (k>3,len(nxt)-pivot.rank(nxt),(free&locked).bit_count(),k,i)
            opts.append((score,i,locked,entry,nxt))
        if not opts:
            return dict(status='outside',reason='no proposal',moves=moves)
        _,x,locked,best,r = min(opts,key=lambda v:v[0])
        moves.append(best)
        free &= ~(locked|(1<<x))

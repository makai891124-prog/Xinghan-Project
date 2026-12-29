"""Post hoc diagnosis of the two losses, with unpermuted disk names.

This is not another test set. It does not change any frozen results.
"""
from disk_trial import make, load, half, forms, encode, probe, pivot, check
from disk_verify import act
from foam import indices, truncated


def follow(g,path,version,rule):
    disks,rows,_ = forms(path)
    n = len(disks)
    perm,r = encode(rows,n,g['seed']*4+version)
    model = load('disk-model')['models'][rule]
    record,order = act(n,r,model)
    back = tuple(perm.index(i) for i in order)
    live = (1<<n)-1
    notes = []
    for i in order:
        f,menu,_ = probe(r,live)
        notes.append((f[2],tuple(perm.index(j) for j,_ in menu)))
        live ^= 1<<i
        r = pivot.step(r,i)[1]
    return back,notes,record


def witness():
    meta = load('disk-plan')['items'][192:]
    tab = load('disk-test')['units']
    losses = [(i,v) for i,t in enumerate(tab) for v in range(4)
              if t['routes']['static'][v][1]>t['routes']['adaptive'][v][1]]
    check(losses==[(180,1),(180,3)],'pairs')
    m = meta[180]
    g = make(m)
    film = half(g)
    seeds,rows,_ = forms(film)
    n = len(seeds)
    check((len(g),n,len(rows),pivot.rank(rows))==(112,21,35,21),'shape')
    first = (9,4,2,3,16,8,15,0,5,1)
    paths = {'static':first+(17,12,10,19),'adaptive':first+(18,20,13)}
    for _,version in losses:
        for rule,wanted in paths.items():
            order,notes,record = follow(m,film,version,rule)
            check(order==wanted and record==tab[180]['routes'][rule][version],'policy')
            check(notes[7]==(7,(0,0,0,0)) and notes[10]==(4,(18,18,17,12)),'fork')
    return g,film,paths


def main():
    _,film,paths = witness()
    seeds,rows,_ = forms(film)
    first = paths['static'][:10]
    for order,count in [(first,1098),(first+(17,),469),(first+(18,),285),
                        (paths['static'],47),(paths['adaptive'],99)]:
        s = pivot.control(len(seeds),rows,order)
        tail = s['residual']
        poly = truncated(tail)
        check(len(poly)==count,'continuations')
        print('after',list(order[10:]),len(tail),'rows, rank',s['rank'],len(poly),'completions')
    print('stuck at',paths['adaptive'])
    print('rows',[list(indices(r)) for r in tail])
    spaces = [[i for i in range(len(seeds)) if (u>>(2*i))&3==2] for u in poly]
    check(sorted(v[0] for v in spaces if len(v)==1)==[6,11,14],'next single disk')
    check([sum(len(v)==k for v in spaces) for k in range(5)]==[0,3,34,54,8],'counts')
    print('PASS only one more blank disk needed, options 6, 11, 14')


if __name__=='__main__':
    main()

"""Pick a compact witness for each of the 18 residual centers."""
from pathlib import Path
from r12cover import primes,Counter,combinations,prod,defaultdict
import json
def run():
    ps=primes(30000)
    answers=[]
    for n,rows in json.loads(Path(__file__).with_name('r12compress.json').read_bytes()):
        labels=defaultdict(list)
        for p in ps:
            if n<=3*p<=2*n:
                labels[tuple(q for q in ps[:11] if q**3<=n and (n-p)%q==0)].append(p)
        opts=[(s,p) for s in labels if len(s)==2 and prod(s)**2>n for p in labels[s]]
        for tri in combinations(opts,3):
            ct=Counter(q for t,p in tri for q in t)
            if any(len(labels[q,])<4*m for q,m in ct.items()):continue
            if len(rows)>27:
                rows=[[p,'-1/3'] for t,p in tri]+[[p,'1/12'] for q,m in ct.items() for p in labels[q,][:4*m]]
            break
        answers.append([n,rows])
    return answers
if __name__=='__main__':print(json.dumps(run()))

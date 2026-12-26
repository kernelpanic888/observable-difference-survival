"""Cross-check a local certificate against all completions and action policies."""
from itertools import product
from collections import Counter
import json

def run():
    # 3 contexts, 3 actions. Observations are all five partitions.
    obs = [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
    pairs = [(r,p) for r in obs for p in obs if r!=p and
             all(r[i]!=r[j] or p[i]==p[j] for i in range(3) for j in range(3))]
    tables = list(product((0,1), repeat=9))
    def policy(t,o):
        return any(all(t[3*x+f[o[x]]] for x in range(3))
                   for f in product(range(3),repeat=max(o)+1))
    truth = {(t,o):policy(t,o) for t in tables for o in obs}
    def covers(t,o):
        return all(any(all(t[3*y+a] for y in range(3) if o[y]==z)
                       for a in range(3)) for z in set(o))
    for (t,o),ok in truth.items():
        assert ok==covers(t,o)
    by_policy={r:[tuple(int(f[r[x]]==a) for x in range(3) for a in range(3))
                for f in product(range(3),repeat=max(r)+1)] for r in obs}
    count=Counter()
    for l in product((-1,0,1), repeat=9):
        ts=list(product(*[(0,1) if b<0 else (b,) for b in l]))
        low,high=ts[0],ts[-1]
        for r,p in pairs:
            cert=covers(low,r) and not covers(high,p)
            values={truth[t,r] and not truth[t,p] for t in ts}
            assert cert==(values=={True})
            def allowed(row):
                t=tuple(y if x<0 else x for x,y in zip(l,row))
                return truth[t,r] and not truth[t,p]
            possible=any(allowed(row) for row in by_policy[r])
            assert possible==(True in values)
            assert (possible and not cert)==(len(values)==2)
            count['certain' if cert else 'ambiguous' if True in values else 'excluded']+=1
    return dict(logs=3**9, comparisons=len(pairs), checks=sum(count.values()),results=dict(count))
if __name__=='__main__':
    print(json.dumps(run(),indent=2))

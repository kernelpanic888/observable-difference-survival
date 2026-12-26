"""Count prime implicants two ways: closed sum and deletion from all logs."""
from itertools import product
from math import prod
import json

def partitions(n):
    for p in product(range(n),repeat=n):
        if all(v<=1+max(p[:i],default=-1) for i,v in enumerate(p)):
            yield p

def formula(r,p,m):
    return sum(prod(sum(p[x]==d and f[r[x]]!=a for x in range(len(r)))
                    for a in range(m))
               for d in set(p) for f in product(range(m),repeat=max(r)+1))

def exhaustive(n,m):
    ps=list(partitions(n))
    pairs=[(r,p) for r in ps for p in ps if r!=p and
           all(r[i]!=r[j] or p[i]==p[j] for i,j in product(range(n),repeat=2))]
    # Boolean truth on complete tables, then propagate via both children
    # of each partial assignment. No policy witnesses used in the count.
    def W(t,o):
        return all(any(all(t[x*m+a] for x in range(n) if o[x]==z)
                       for a in range(m)) for z in set(o))
    total=0
    bypair={}
    for r,p in pairs:
        cert=set()
        for t in product((0,1,-1),repeat=n*m):
            if -1 in t:
                j=t.index(-1)
                ok=all(t[:j]+(v,)+t[j+1:] in cert for v in (0,1))
            else: ok=W(t,r) and not W(t,p)
            if ok: cert.add(t)
        minimal=[t for t in cert if all(t[:j]+(-1,)+t[j+1:] not in cert
                                    for j,b in enumerate(t) if b!=-1)]
        assert all(n*m-t.count(-1)==n+m for t in minimal)
        assert len(minimal)==formula(r,p,m)
        bypair[''.join(map(str,r))+' -> '+''.join(map(str,p))]=len(minimal)
        total+=len(minimal)
    return dict(pairs=len(pairs),minimal=total,details=bypair)
if __name__=='__main__':
    print(json.dumps({f'{n}x{m}':exhaustive(n,m) for n,m in
        [(2,2),(2,3),(2,4),(3,2),(3,3),(4,2)]},indent=2))

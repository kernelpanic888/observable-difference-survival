"""Check all sublogs obtained by deleting one known cell."""
from itertools import product
from collections import Counter
import json

def run():
    parts = [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
    def test(l,r,p):
        def works(o,default):
            return all(any(all((l[3*x+a] if l[3*x+a]!=-1 else default)
                               for x in range(3) if o[x]==z)
                           for a in range(3)) for z in set(o))
        return works(r,0) and not works(p,1)
    sizes=Counter()
    for r,p in product(parts,repeat=2):
        if r==p or any(r[i]==r[j] and p[i]!=p[j] for i,j in product(range(3),repeat=2)):
            continue
        for l in product((-1,0,1), repeat=9):
            if not test(l,r,p):
                continue
            n=9-l.count(-1)
            minimal=not any(test(l[:i]+(-1,)+l[i+1:],r,p)
                            for i in range(9) if l[i]!=-1)
            assert n>=6 and minimal==(n==6)
            sizes[str(n)]+=1
    assert sum(sizes.values())==4092
    return dict(sorted(sizes.items()))
if __name__=='__main__':
    print(json.dumps(run(),indent=2))

"""Exhaustive falsification test of the forbidden-word lemma (independent of h)."""
from itertools import product
import json


def tree(t, m, forbidden, query):
    w = min(forbidden)
    suffix = []
    word = []
    for i, last in enumerate(w):
        order = [a for a in range(m) if a != last] + [last]
        for j, a in enumerate(order):
            if i == t - 1 and j == m - 1 and not suffix:
                return False
            if query(i, a):
                word.append(a)
                suffix.extend((i, b) for b in order[j+1:])
                break
        else:
            return False
    return tuple(word) not in forbidden or any(query(i,a) for i,a in suffix)


def run():
    data = []
    for t, m in [(1, 1), (1, 3), (2, 2), (2, 3), (3, 2)]:
        words = list(product(range(m), repeat=t))
        universe = range(1, 1 << len(words))
        count = 0
        for subset in universe:
            forbidden = {w for j, w in enumerate(words) if subset & (1 << j)}
            full = [0,0]
            for bits in product((False, True), repeat=t*m):
                seen = set()
                def query(i, a):
                    if (i, a) in seen:
                        raise AssertionError("Repeated probe")
                    seen.add((i, a))
                    return bits[i*m + a]
                answer = tree(t, m, forbidden, query)
                rows = [bits[i*m:(i+1)*m] for i in range(t)]
                reference = all(map(any, rows)) and (not all(sum(r) == 1 for r in rows)
                    or tuple(r.index(True) for r in rows) not in forbidden)
                if reference != answer:
                    raise AssertionError((t, m, forbidden, bits))
                if len(seen) == t*m:
                    full[int(answer)] += 1
                count += 1
            if full != [len(forbidden)-1]*2:
                raise AssertionError((t, m, forbidden, full))
        data.append(dict(t=t, m=m, families=len(universe), checks=count))
    return dict(sizes=data, families=sum(d["families"] for d in data),
                checks=sum(d["checks"] for d in data), errors=0)
if __name__ == "__main__":
    print(json.dumps(run(), indent=2))

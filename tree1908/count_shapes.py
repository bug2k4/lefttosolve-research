"""Count the family by recursive shapes, independent of graph enumeration.

Branches with the same size, height and restriction status are counted as a
group. Selecting m of k possible shapes with repetition contributes the
multiset coefficient binom(k+m-1,m). Every tree has a unique center vertex
or edge, so neither choice of endpoint nor permutation of children matters.
"""
from collections import Counter
from math import comb


def counts(limit):
    """Yield (order, number of supported unlabeled trees)."""
    groups = [Counter() for _ in range(limit + 1)]

    def choices(size, arity, least=(1, 0, False), repeats=0):
        if not arity:
            if size == 0:
                yield (), 1
            return
        for n in range(least[0], size // arity + 1):
            for (height, flag), k in groups[n].items():
                key = (n, height, flag)
                if key < least:
                    continue
                copies = repeats + 1 if key == least else 1
                for rest, weight in choices(size - n, arity - 1, key, copies):
                    if rest and rest[0] == key:
                        factor = 1
                    else:
                        factor = comb(k + copies - 1, copies)
                    yield (key,) + rest, factor * weight

    for n in range(1, limit + 1):
        layer = groups[n]
        if n == 1:
            layer[0, False] = 1
            yield 1, 1
            continue
        for (h, restricted), k in groups[n - 1].items():
            layer[h+1, restricted] += k
        for ((_, h, f), (_, j, g)), weight in choices(n - 1, 2):
            if h == j == 0:
                layer[1, True] += weight
            elif h != j:
                layer[max(h, j)+1, f or g] += weight
            elif not (f and g):
                layer[h+1, False] += weight
        total = sum(weight for ((_, h, _), (_, j, _)), weight in choices(n, 2)
                    if h == j)
        for arity in (2, 3):
            for branches, weight in choices(n - 1, arity):
                top = max(h for _, h, _ in branches)
                flags = [f for _, h, f in branches if h == top]
                if len(flags) >= 2 and sum(flags) < 3 and (top or arity == 2):
                    total += weight
        yield n, total


if __name__ == "__main__":
    rows = list(counts(16))
    print(rows)
    print("Cumulative count", sum(c for _, c in rows))

"""Transfer graph for a band of rows with prescribed cell excess."""
from collections import Counter

BAND = (0, 0, 2, 1, 2, 0, 0)


def column_graph(budget):
    """State is two consecutive center columns. Exterior rows are free.

    The two outermost rows of the band are clean. A missing cover there can
    always be supplied by an outside center. All inside rows have exact counts.
    """
    assert budget[0] == budget[-1] == 0
    h = len(budget)
    full = 2 ** h - 1
    ends = 1 | (1 << (h - 1))
    optional = ends | sum(1 << i for i, b in enumerate(budget) if b)
    graph = {}
    for mid in range(full + 1):
        vert = [((mid >> i) & 1) + ((mid >> (i+1)) & 1)
                + (0 if i == 0 else ((mid >> (i-1)) & 1)) for i in range(h)]
        if any(v > 1 + b for v, b in zip(vert, budget)):
            continue
        possible = sum(1 << i for i, v in enumerate(vert) if v <= budget[i])
        left = possible
        while True:
            known = [v + ((left >> i) & 1) for i, v in enumerate(vert)]
            required = sum(1 << i for i in range(1, h-1) if known[i] == 0)
            avail = optional & ~required & sum(1 << i for i in range(h) if known[i] <= budget[i])
            extra = avail
            moves = []
            while True:
                right = extra | required
                expense = tuple(max(0, v + ((right >> i) & 1) - 1) for i, v in enumerate(known))
                moves.append(((mid, right), expense))
                if not extra:
                    break
                extra = (extra-1) & avail
            graph[left, mid] = moves
            if not left:
                break
            left = (left-1) & possible
    # Remove states which cannot be part of a cyclic word.
    while True:
        targets = {t for moves in graph.values() for t, _ in moves}
        keep = {s for s in graph if s in targets}
        trimmed = {s: [(t, e) for t, e in graph[s] if t in keep] for s in keep}
        trimmed = {s: moves for s, moves in trimmed.items() if moves}
        if len(trimmed) == len(graph):
            return trimmed
        graph = trimmed


def walks(g, budget, n):
    """Enumerate all width n cylinders, beginning at a unique excess marker."""
    marker = budget.index(1)
    def advance(start, state, rest, path):
        if len(path) == n:
            if state == start and not any(rest):
                yield tuple(path)
            return
        for t, e in g[state]:
            if any(cost > available for cost, available in zip(e, rest)):
                continue
            new = tuple(a-b for a,b in zip(rest, e))
            path.append((state[1], e))
            yield from advance(start, t, new, path)
            path.pop()
    for start in g:
        for t, e in g[start]:
            if e[marker]:
                yield from advance(start, t, tuple(a-b for a,b in zip(budget, e)), [(start[1], e)])


def counts(g):
    """Track arbitrary-width walks by start, endpoint and two remaining budgets."""
    data = Counter()
    for start, moves in g.items():
        for end, e in moves:
            if e[3] == 1:
                data[start, end, 2 - e[2], 2 - e[4]] += 1
    while True:
        yield data
        nxt = Counter()
        for (start, state, a, b), multiplicity in data.items():
            for end, e in g[state]:
                if e[3] == 0 and a >= e[2] and b >= e[4]:
                    nxt[start, end, a - e[2], b - e[4]] += multiplicity
        data = nxt


def check_template(path):
    """Repeat the five edges at indices 5..9 without changing the boundary."""
    if path[4:6] != path[9:11] or any(any(e) for _,e in path[5:10]):
        raise ValueError("the proposed loop is not a zero-excess loop")
    # Check that all of the excess is close to the marker at column 0.
    by_column = [sum(e) for _, e in path]
    if by_column[0] == 3 and by_column[1] == by_column[-1] == 1:
        return "center"
    for sign in (-1, 1):
        if [by_column[i*sign] for i in (-1, 0, 1, 2, 3)] != [1, 2, 0, 1, 1]:
            continue
        # A hole on an outer row forces a center in the next row.
        def forced(j, side):
            col = j * sign
            near = side + 1 if side == 0 else side - 1
            return (all(not (path[col+k][0] >> side & 1) for k in (-1,0,1))
                    and not (path[col][0] >> near & 1))
        if any(forced(3, side) and forced(4, side) for side in (0, 6)):
            # At column 2 we need one more unit, from two centers at 1 and 3.
            if any(forced(1, side) and forced(3, side) for side in (0, 6)):
                return "side"
    raise ValueError("unexpected footprint")


def verify():
    g = column_graph(BAND)
    it = counts(g)
    for _ in range(16):
        first = next(it)
    for _ in range(5):
        second = next(it)
    if first != second:
        raise ValueError("the complete count vectors do not repeat")
    count = sum(mult for (s,t,a,b), mult in first.items() if s == t and a == b == 0)
    paths = list(walks(g, BAND, 16))
    signatures = {tuple(col for col, _ in path) for path in paths}
    if count != 6 or len(signatures) != count:
        raise ValueError("wrong number of normalized bands")
    # The six templates remain distinct on either side of the insertion site.
    if len({s[:5] + s[10:] for s in signatures}) != count:
        raise ValueError("ambiguous template")
    return len(g), len(first), Counter(check_template(path) for path in paths)


if __name__ == '__main__':
    print(verify())

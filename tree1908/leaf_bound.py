"""Construct and independently verify distance-multiset resolving sets on trees.

See LeafBound.md for the family and proof. Run this file with an optional
maximum order to enumerate unlabeled trees. Requires only Python 3.11+.
For bug2k4, OpenAI Codex with GPT-6.1 Terra and GPT-6.3 Astra.
"""

from collections import deque
from itertools import product
import sys


def _graph(n, edges):
    if n < 1:
        raise ValueError("a tree must be nonempty")
    graph = [[] for _ in range(n)]
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n) or u == v:
            raise ValueError("invalid edge")
        graph[u].append(v)
        graph[v].append(u)
    if sum(map(len, graph)) != 2 * (n - 1):
        raise ValueError("wrong number of edges")
    seen = {0}
    todo = [0]
    for u in todo:
        for v in graph[u]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    if len(seen) != n:
        raise ValueError("tree must be connected")
    return graph


def _centers(graph):
    n = len(graph)
    degree = list(map(len, graph))
    leaves = deque(i for i, d in enumerate(degree) if d <= 1)
    remaining = n
    while remaining > 2:
        count = len(leaves)
        remaining -= count
        for _ in range(count):
            u = leaves.popleft()
            for v in graph[u]:
                degree[v] -= 1
                if degree[v] == 1:
                    leaves.append(v)
    return list(leaves)


def eligible(n, edges):
    """Recognize the recursively defined family independently of the DP."""
    graph = _graph(n, edges)
    if any(len(adj) > 3 for adj in graph):
        return False

    def shape(root, parent):
        children = [shape(v, root) for v in graph[root] if v != parent]
        if any(child is None for child in children):
            return None
        if not children:
            return 0, False
        height = 1 + max(child[0] for child in children)
        if len(children) == 1:
            return height, children[0][1]
        (h1, r1), (h2, r2) = children
        if h1 == h2 == 0:
            return height, True
        if h1 == h2:
            return None if r1 and r2 else (height, False)
        return height, r1 or r2

    centers = _centers(graph)
    if len(centers) == 2:
        a, b = centers
        return shape(a, b) is not None and shape(b, a) is not None
    center = centers[0]
    branches = [shape(v, center) for v in graph[center]]
    if any(branch is None for branch in branches):
        return False
    if not branches:
        return True
    top = max(h for h, _ in branches)
    if top == 0:
        return len(branches) <= 2
    return sum(h == top and restricted for h, restricted in branches) < 3


def _branch(graph, root, parent):
    """Return height, leaf count, restriction flag, and selected profiles."""
    children = [_branch(graph, v, root) for v in graph[root] if v != parent]
    if not children:
        return 0, 1, False, {(0, 0): frozenset(), (1, 0): frozenset((root,))}
    height = 1 + max(h for h, _, _, _ in children)
    leaves = sum(count for _, count, _, _ in children)
    if len(children) == 1:
        restricted = children[0][2]
    elif children[0][0] == children[1][0]:
        restricted = children[0][0] == 0
    else:
        restricted = any(child[2] for child in children)
    result = {}
    for choices in product(*(list(options.items()) for _, _, _, options in children)):
        shifted = []
        for (h, _, _, _), ((a, b), _) in zip(children, choices):
            gap = height - 1 - h
            shifted.append((a, b) if gap == 0 else (0, a) if gap == 1 else (0, 0))
        if len(set(shifted)) != len(shifted):
            continue
        marks = frozenset().union(*(choice[1] for choice in choices))
        for bit in (0, 1) if height <= 1 else (0,):
            key = (sum(pair[0] for pair in shifted),
                   sum(pair[1] for pair in shifted) + bit * (height == 1))
            selected = marks | ({root} if bit else set())
            if key not in result or len(selected) < len(result[key]):
                result[key] = frozenset(selected)
    if leaves == 1:
        return height, leaves, restricted, result

    # Restricted branches need only the matching pair of positive profiles.
    # Ordinary branches also keep a profile with a different first coordinate.
    # The cheapest positive-first profile supplies the strict budget witness.
    affordable = {key: marks for key, marks in result.items()
                  if key != (0, 0) and len(marks) <= leaves}
    positive = [(key, marks) for key, marks in affordable.items() if key[0] > 0]
    cheap = min(positive, key=lambda item: (len(item[1]), item[0]), default=None)
    if cheap is None or len(cheap[1]) > leaves - 1:
        raise RuntimeError("missing strict-budget branch profile")
    groups = {}
    for key in affordable:
        if key[0] > 0:
            groups.setdefault(key[0], []).append(key)
    triple = None
    for a, group in groups.items():
        other = next((key for key in affordable if key[0] != a), None)
        if len(group) >= 2 and (restricted or other is not None):
            triple = group[:2] if restricted else group[:2] + [other]
            break
    if triple is None:
        raise RuntimeError("missing required branch profiles")
    kept = {key: affordable[key] for key in triple}
    kept[cheap[0]] = cheap[1]
    return height, leaves, restricted, kept


def _distances(graph, start):
    dist = [-1] * len(graph)
    dist[start] = 0
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if dist[v] < 0:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def verify(n, edges, sensors):
    """Check the budget and all sorted distance vectors, raising on failure."""
    graph = _graph(n, edges)
    selected = set(sensors)
    if any(not isinstance(v, int) or not 0 <= v < n for v in selected):
        raise ValueError("invalid sensor")
    leaves = sum(len(neighbors) == 1 for neighbors in graph)
    if len(selected) > leaves:
        raise ValueError("sensor budget exceeded")
    distances = [_distances(graph, sensor) for sensor in selected]
    signatures = {tuple(sorted(dist[v] for dist in distances)) for v in range(n)}
    if len(signatures) != n:
        raise ValueError("distance signatures are not distinct")
    return True


def construct(n, edges):
    """Return a sensor set for a tree in the family recognized by eligible()."""
    edges = list(edges)
    graph = _graph(n, edges)
    if not eligible(n, edges):
        raise ValueError("tree is outside the supported family")
    if n == 1:
        sensors = set()
    elif max(map(len, graph)) <= 2:
        sensors = {next(i for i, adj in enumerate(graph) if len(adj) == 1)}
    else:
        centers = _centers(graph)
        if len(centers) == 1:
            center = centers[0]
            branches = [_branch(graph, v, center) for v in graph[center]]
            top = max(h for h, _, _, _ in branches)
            best = None
            for choices in product(*(list(options.items()) for _, _, _, options in branches)):
                pairs = []
                for (height, _, _, _), ((a, b), _) in zip(branches, choices):
                    gap = top - height
                    pairs.append((a, b) if gap == 0 else (0, a) if gap == 1 else (0, 0))
                if sum(a > 0 for a, _ in pairs) < 2 or len(set(pairs)) != len(pairs):
                    continue
                selected = frozenset().union(*(choice[1] for choice in choices))
                if best is None or len(selected) < len(best):
                    best = selected
            if best is None:
                raise RuntimeError("no valid center combination")
            sensors = set(best)
        else:
            left, right = centers
            halves = []
            for root, parent in ((left, right), (right, left)):
                _, _, _, options = _branch(graph, root, parent)
                candidates = [marks for (a, _), marks in options.items() if a > 0]
                if not candidates:
                    raise RuntimeError("no positive outer layer")
                halves.append(set(min(candidates, key=lambda s: (len(s), root in s))))
            sensors = halves[0] | halves[1]
            if len(sensors) % 2 == 0:
                root = next((v for v in centers if v in sensors), centers[0])
                sensors.symmetric_difference_update({root})
    verify(n, edges, sensors)
    return sensors


def canonical_code(n, edges):
    """An isomorphism invariant for an unrooted tree."""
    graph = _graph(n, edges)

    def rooted(u, parent):
        return "(" + "".join(sorted(rooted(v, u) for v in graph[u] if v != parent)) + ")"

    centers = _centers(graph)
    if len(centers) == 1:
        return rooted(centers[0], -1)
    a, b = centers
    return "[" + "".join(sorted((rooted(a, b), rooted(b, a)))) + "]"


def enumerate_trees(max_order):
    """Generate every unlabeled tree through max_order, once per order."""
    trees = [()]
    for n in range(1, max_order + 1):
        yield n, trees
        if n == max_order:
            break
        next_trees = {}
        for edges in trees:
            for parent in range(n):
                expanded = edges + ((parent, n),)
                next_trees.setdefault(canonical_code(n + 1, expanded), expanded)
        trees = list(next_trees.values())


def enumeration_report(max_order=14):
    total = total_accepted = total_twin_free = 0
    for n, trees in enumerate_trees(max_order):
        accepted = 0
        twin_free = 0
        for edges in trees:
            graph = _graph(n, edges)
            if not any(len(adj) > 3 or sum(len(graph[v]) == 1 for v in adj) > 1 for adj in graph):
                twin_free += 1
            if not eligible(n, edges):
                continue
            construct(n, edges)
            accepted += 1
        print(f"{n}: {len(trees)} trees, {twin_free} twin-free, {accepted} accepted")
        total += len(trees)
        total_accepted += accepted
        total_twin_free += twin_free
    print(f"Total: {total} trees, {total_twin_free} twin-free, {total_accepted} accepted")


if __name__ == "__main__":
    enumeration_report(int(sys.argv[1]) if len(sys.argv) > 1 else 14)

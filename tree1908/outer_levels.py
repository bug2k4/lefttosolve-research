"""Outer-level construction for trees, with independent verification.

The polynomial algorithm uses distinct_sums.py. Set max_assignments to
a positive integer for the bounded exhaustive comparison implementation.
See OuterLevels.md. OpenAI Codex with GPT-6.1 Terra and GPT-6.3 Astra.
"""

from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import combinations, product
from pathlib import Path
import importlib.util


_spec = importlib.util.spec_from_file_location("outer_levels_leaf_bound", Path(__file__).with_name("leaf_bound.py"))
_leaf_bound = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_leaf_bound)


_spec = importlib.util.spec_from_file_location("outer_level_sums", Path(__file__).with_name("distinct_sums.py"))
_sums = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_sums)


class SearchLimitError(RuntimeError):
    """The requested exhaustive search is larger than its configured limit."""


@dataclass
class Structure:
    graph: list
    roots: list
    radius: int
    diameter: int
    parent: list
    depth: list
    children: list
    core: set
    buds: list
    tips: dict
    weights: dict
    capacities: dict
    groups: list
    feasible: bool


def analyze(n, edges):
    """Validate the tree and its outer tips, then apply the capacity test."""
    graph = _leaf_bound._graph(n, edges)
    roots = _leaf_bound._centers(graph)
    parent = [-1] * n
    depth = [-1] * n
    queue = deque(roots)
    for root in roots:
        depth[root] = 0
    if len(roots) == 2:
        parent[roots[0]], parent[roots[1]] = roots[1], roots[0]
    while queue:
        u = queue.popleft()
        for v in graph[u]:
            if depth[v] == -1:
                depth[v] = depth[u] + 1
                parent[v] = u
                queue.append(v)
    radius = max(depth)
    if radius < 2:
        raise ValueError("requires half-diameter at least two")
    diameter = 2 * radius + (len(roots) == 2)
    children = [[] for _ in range(n)]
    for v in range(n):
        if v not in roots:
            children[parent[v]].append(v)
    core = {v for v in range(n) if depth[v] == radius}
    for u in sorted(range(n), key=depth.__getitem__, reverse=True):
        if any(v in core for v in children[u]):
            core.add(u)
    buds = sorted(v for v in core if depth[v] == radius - 1)
    tips = {v: children[v] for v in buds}
    if any(not 1 <= len(tips[v]) <= 2 for v in buds):
        raise ValueError("each bud must have one or two tips")

    weights = {}
    capacities = {}
    groups = []
    feasible = True
    for u in sorted(core, key=depth.__getitem__, reverse=True):
        if depth[u] == radius:
            continue
        if u in tips:
            weights[u] = capacities[u] = 1
            continue
        by_weight = defaultdict(list)
        for v in children[u]:
            if v in core:
                by_weight[weights[v]].append(v)
        weights[u] = sum(weights[v] for group in by_weight.values() for v in group)
        capacities[u] = 0
        for group in by_weight.values():
            groups.append(tuple(group))
            previous = len(buds) + 1
            chosen = []
            for v in sorted(group, key=lambda x: capacities[x], reverse=True):
                value = min(capacities[v], previous - 1)
                if value < 0:
                    feasible = False
                    break
                chosen.append(value)
                previous = value
            if len(chosen) == len(group):
                capacities[u] += sum(chosen) - len(group) * (len(group) - 1) // 2
    return Structure(graph, roots, radius, diameter, parent, depth, children,
                     core, buds, tips, weights, capacities, groups, feasible)


def verify(n, edges, sensors, budget=None):
    """Check all sorted distance vectors and the supplied or theorem budget."""
    graph = _leaf_bound._graph(n, edges)
    selected = set(sensors)
    if any(not isinstance(v, int) or not 0 <= v < n for v in selected):
        raise ValueError("invalid sensor")
    if budget is None:
        diameter = max(max(_leaf_bound._distances(graph, v)) for v in range(n))
        budget = n - diameter + 1
    if len(selected) > budget:
        raise ValueError("sensor budget exceeded")
    distances = [_leaf_bound._distances(graph, s) for s in selected]
    signatures = {tuple(sorted(dist[v] for dist in distances)) for v in range(n)}
    if len(signatures) != n:
        raise ValueError("distance signatures are not distinct")
    return True


def _resolves(graph, sensors):
    distances = [_leaf_bound._distances(graph, s) for s in sensors]
    return len({tuple(sorted(dist[v] for dist in distances)) for v in range(len(graph))}) == len(graph)


def _small_solution(graph, budget):
    for size in range(min(3, budget) + 1):
        for marks in combinations(range(len(graph)), size):
            if _resolves(graph, marks):
                return set(marks)
    return None


def _prepare_base(structure, W):
    """Keep the allowed input marks and count their outer-layer offsets."""
    base = {structure.tips[bud][0] for bud in structure.buds}
    local_offsets = {}
    for u in structure.core:
        if structure.depth[u] >= structure.radius - 1:
            continue
        off_children = [v for v in structure.children[u] if v not in structure.core]
        forest = set(off_children)
        todo = list(off_children)
        for v in todo:
            for child in structure.children[v]:
                forest.add(child)
                todo.append(child)
        retained = W & forest
        if forest and forest <= W:
            retained -= set(off_children)
        base.update(retained)
        local_offsets[u] = sum(structure.depth[v] == structure.radius - 1 for v in retained)

    return base, local_offsets


def _bud_plan(structure, offsets):
    """Build next-to-last level sums and witnesses from the leaves upwards."""
    tables = {}
    groups = defaultdict(list)
    for group in structure.groups:
        groups[structure.parent[group[0]]].append(group)
    for u in sorted(structure.weights, key=structure.depth.__getitem__, reverse=True):
        if u in structure.tips:
            tables[u] = {0: set(), 1: {u}}
            continue
        table = {offsets[u]: set()}
        for group in groups[u]:
            sums = _sums.distinct_sums([tables[v] for v in group])
            extra = {s: set().union(*(tables[v][b] for v, b in zip(group, witness)))
                     for s, witness in sums.items()}
            table = {s+t: a | b for s, a in table.items() for t, b in extra.items()}
        count = structure.capacities[u] + 1
        if len(table) < count:
            raise ArithmeticError("insufficient child sums")
        tables[u] = {s: table[s] for s in sorted(table)[:count]}
    chosen = set()
    for root in structure.roots:
        assignment = next(iter(tables[root].values()))
        # If every bud below this root was selected, switching them all
        # off preserves every comparison within an equal-weight group.
        if len(assignment) < structure.weights[root]:
            chosen |= assignment
    return chosen


def construct(n, edges, W, max_assignments=None):
    """Construct from resolving input W, or raise if a required step fails."""
    edges = list(edges)
    structure = analyze(n, edges)
    graph = structure.graph
    W = set(W)
    if any(not isinstance(v, int) or not 0 <= v < n for v in W):
        raise ValueError("invalid input mark")
    if not _resolves(graph, W):
        raise ValueError("input marks must resolve the tree")
    if not structure.feasible:
        raise ValueError("outer-level capacity test failed")
    if max_assignments is not None and 2 ** len(structure.buds) > max_assignments:
        raise SearchLimitError("bud assignments exceed the search limit")

    base, local_offsets = _prepare_base(structure, W)

    branch_buds = {}
    branch_fixed = {}
    for u in sorted(structure.core, key=structure.depth.__getitem__, reverse=True):
        if structure.depth[u] == structure.radius:
            continue
        if u in structure.tips:
            branch_buds[u] = {u}
            branch_fixed[u] = 0
        else:
            descendants = [v for v in structure.children[u] if v in branch_buds]
            branch_buds[u] = set().union(*(branch_buds[v] for v in descendants))
            # Count all retained marks at the next-to-outer depth, including
            # those in forests attached above that depth.
            branch_fixed[u] = local_offsets.get(u, 0) + sum(branch_fixed[v] for v in descendants)
    budget = n - structure.diameter + 1
    over_budget = False
    if max_assignments is None:
        assignments = [_bud_plan(structure, local_offsets)]
    else:
        assignments = ({v for v, bit in zip(structure.buds, bits) if bit}
                       for bits in product((0, 1), repeat=len(structure.buds)))
    for chosen in assignments:
        if any(branch_buds[root] <= chosen for root in structure.roots):
            continue
        if any(len({branch_fixed[v] + len(branch_buds[v] & chosen) for v in group}) < len(group)
               for group in structure.groups):
            continue
        sensors = base | chosen
        if len(structure.roots) == 2 and len(sensors) % 2 == 0:
            sensors.add(structure.roots[0])
        if len(sensors) > budget:
            over_budget = True
            continue
        if _resolves(graph, sensors):
            verify(n, edges, sensors, budget)
            return sensors
    if over_budget:
        result = _small_solution(graph, budget)
        if result is not None:
            verify(n, edges, result, budget)
            return result
    raise RuntimeError("no verified construction found for this input")


if __name__ == "__main__":
    print("Import analyze, construct and verify to inspect a tree.")

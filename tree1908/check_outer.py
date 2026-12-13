"""Cross-check both outer-level algorithms on small unlabeled trees."""
from itertools import combinations
from pathlib import Path
import runpy


def check(limit=9):
    module = runpy.run_path(str(Path(__file__).with_name("outer_levels.py")))
    trees = module["_leaf_bound"].enumerate_trees
    shapes = inputs = 0
    for n, layer in trees(limit):
        for edges in layer:
            try:
                info = module["analyze"](n, edges)
            except ValueError as exc:
                if str(exc) not in {"requires half-diameter at least two", "each bud must have one or two tips"}:
                    raise
                continue
            if not info.feasible:
                continue
            has_input = False
            for k in range(n+1):
                for W in combinations(range(n), k):
                    if not module["_resolves"](info.graph, W):
                        continue
                    has_input = True
                    inputs += 1
                    for cap in (None, 1 << len(info.buds)):
                        sensors = module["construct"](n, edges, W, max_assignments=cap)
                        module["verify"](n, edges, sensors)
            shapes += int(has_input)
    print("Passing shapes with resolving sets", shapes)
    print("Resolving inputs checked by both algorithms", inputs)


if __name__ == "__main__":
    check()

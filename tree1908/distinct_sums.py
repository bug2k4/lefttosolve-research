"""Construct distinct representatives with many different sums.

See OuterLevels.md for the polynomial argument. Nonnegative integer inputs.
OpenAI Codex with GPT-6.3 Astra for bug2k4, Python 3.11+ standard library.
"""
from math import isqrt, prod


def _prime_above(n):
    p = max(n + 1, 2)
    while any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        p += 1
    return p


def _det(matrix, p):
    """Gaussian elimination modulo p. Consume the supplied matrix."""
    n = len(matrix)
    det = 1
    for j in range(n):
        k = next((i for i in range(j, n) if matrix[i][j]), None)
        if k is None:
            return 0
        if k != j:
            matrix[j], matrix[k] = matrix[k], matrix[j]
            det = -det
        row = matrix[j]
        det = det * row[j] % p
        inv = pow(row[j], -1, p)
        for i in range(j + 1, n):
            factor = matrix[i][j] * inv % p
            for col in range(j + 1, n):
                matrix[i][col] = (matrix[i][col] - factor * row[col]) % p
    return det


def _row(values, width, p):
    """Each entry is a possible summand and its vector of weighted powers."""
    rows = []
    for x in values:
        weight = pow(prod(x-y for y in values if x != y), -1, p)
        rows.append((x, [weight * pow(x, j, p) % p for j in range(width)]))
    return rows


def _coefficients(rows, p, targets):
    """Select coefficients by averaging over the nonzero field elements."""
    result = dict.fromkeys(targets, 0)
    width = len(rows)
    for z in range(1, p):
        matrix = []
        for options in rows:
            v = [0] * width
            for x, vector in options:
                multiplier = pow(z, x, p)
                for i, a in enumerate(vector):
                    v[i] = (v[i] + multiplier*a) % p
            matrix.append(v)
        val = _det(matrix, p)
        if val:
            for k in result:
                result[k] = (result[k] - val * pow(z, -k, p)) % p
    return result


def distinct_sums(sets):
    """Map each certified sum to one compatible tuple, in original row order.

    If the sorted row sizes cannot accommodate distinct positive sizes,
    raise ValueError. This sufficient condition can reject a feasible instance.
    """
    options = [sorted(set(row)) for row in sets]
    m = len(options)
    if not m or any(not row or row[0] < 0 for row in options):
        raise ValueError("use nonempty rows of nonnegative integers")
    # Keep the largest possible strictly decreasing row sizes.
    previous = max(map(len, options)) + 1
    for i in sorted(range(m), key=lambda k: -len(options[k])):
        previous = min(previous - 1, len(options[i]))
        if previous == 0:
            raise ValueError("insufficient guaranteed sizes")
        options[i] = options[i][:previous]
    needed = 1 + sum(len(row)-1 for row in options) - m*(m-1)//2
    if m == 1:
        return {x: (x,) for x in options[0]}
    if m == 2:
        out = {x+y: (x, y) for x in options[0] for y in options[1] if x != y}
        if len(out) < needed:
            raise ArithmeticError("pair sum count below guarantee")
        return out
    # Degree is at most bound, strictly less than the size of the
    # multiplicative group. All interpolation denominators are invertible.
    bound = sum(max(row) for row in options)
    p = _prime_above(bound + 1)
    rows = [_row(row, m, p) for row in options]
    coeff = _coefficients(rows, p, range(bound+1))
    targets = [k for k, v in coeff.items() if v][:needed]
    if len(targets) != needed:
        raise ArithmeticError("support below the restricted sum bound")
    out = {}
    for k in targets:
        work = rows.copy()
        for i, choices in enumerate(rows):
            # Multilinearity ensures some row choice keeps the coefficient.
            for choice in choices:
                work[i] = [choice]
                if _coefficients(work, p, [k])[k]:
                    break
            else:
                raise ArithmeticError("no nonzero component")
        witness = tuple(row[0][0] for row in work)
        if len(set(witness)) != m or sum(witness) != k:
            raise ArithmeticError("invalid distinct representative tuple")
        out[k] = witness
    return out

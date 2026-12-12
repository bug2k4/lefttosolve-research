"""Integer upper certificate for the entropy expression in LayerMixing.md.

All entropy and log bounds are integer multiples of 2**-26.  No floating
point enters the certificate.  Python 3.11 or later, standard library only.
"""
from math import isqrt

# One convolution increment has masses 1, 99998, 1 divided by RATE.
RATE = 100_000
S = 1 << 58
RADIUS = 24
LOG_BITS = 26
Q = 1 << LOG_BITS
WORD = 1 << 72
# Initial layer count and probability numerator.
LAYERS = {70: 200, 900: 290, 4050: 275, 9300: 235}
MASS = sum(LAYERS.values())
END = 180_000


def ceil_ratio(x, y):
    return -(-x // y)


def log_upper(x, y):
    """Return an upper bound on Q*log2(y/x) for positive integers x<=y."""
    if not 0 < x <= y:
        raise ValueError("invalid log ratio")
    # Normalize x/y into [1,2), rounding down. Binary-log bits found by
    # repeated squaring give a lower bound on its log, even after flooring.
    shift = y.bit_length() - x.bit_length()
    if (x << shift) < y:
        shift += 1
    z = ((x << shift) * WORD) // y
    bits = 0
    for _ in range(LOG_BITS):
        z = z*z // WORD
        bits *= 2
        if z >= 2*WORD:
            z //= 2
            bits += 1
    return shift*Q - bits


def advance(z):
    """Symmetric lower masses in units 1/S at distances 0 through RADIUS."""
    sides = [z[1]] + z + [0]
    return [((RATE-2)*x + sides[i] + sides[i+2]) // RATE
            for i, x in enumerate(z)]


def overlap_lower(z):
    return 2 * sum(isqrt(x*y) for x, y in zip(z, z[1:]))


def entropy_upper(z, j):
    # Split off all unaccounted mass. Its entropy contribution is largest
    # when spread uniformly over the 2*j+1 possible positions.
    miss = S - z[0] - 2*sum(z[1:])
    if miss < 0:
        raise ArithmeticError("lower masses exceed one")
    cost = sum((1 if i == 0 else 2)*x*log_upper(x, S)
               for i, x in enumerate(z) if x)
    if miss:
        cost += miss*log_upper(miss, S*(2*j+1))
    return ceil_ratio(cost, S)


def certify():
    z = [S] + [0]*RADIUS
    bounds = []
    cost = 0
    for j in range(1, END+1):
        z = advance(z)
        bounds.append(overlap_lower(z))
        if j in LAYERS:
            cost += LAYERS[j]*entropy_upper(z, j)
    initial = ceil_ratio(2*cost, MASS)
    high = MASS
    high_overlap = sum(a*bounds[j-1] for j, a in LAYERS.items())
    pooled = 0
    # Keep one extra factor of Q in the weighted sum to avoid adding
    # one whole log rounding unit at every step.
    weighted = 0
    for j in range(min(LAYERS), END+1):
        if j in LAYERS:
            a = LAYERS[j]
            pooled += a*j
            high -= a
            high_overlap -= a*bounds[j-1]
        num = j*high_overlap + pooled*bounds[j-1]
        den = S*(j*high+pooled)
        loss = log_upper(num, den)
        if j < END:
            weighted += ceil_ratio(Q*pooled*loss, MASS*j*(j+1))
        else:
            if high != 0:
                raise ArithmeticError("unmerged layers")
            weighted += ceil_ratio(Q*pooled*loss, MASS*j)
    penalty = ceil_ratio(weighted, Q)
    return initial, penalty


if __name__ == "__main__":
    initial, penalty = certify()
    total = initial + penalty
    print("twice initial entropy <=", initial, "/", Q)
    print("weighted loss <=", penalty, "/", Q)
    print("total <=", total, "/", Q)
    print("certified coefficient in millionths >=", Q * 1_000_000 // total)
    if 570_560 * total >= Q * 1_000_000:
        raise ArithmeticError("coefficient threshold failed")

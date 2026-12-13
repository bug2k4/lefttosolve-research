"""Prespecified random test for the finite criterion in Protocol.md.

Python 3.11+, standard library. The default action reads the transcript.
Only --draw creates a fresh file. There is deliberately no overwrite mode.
OpenAI Codex with GPT-6.3 Astra for bug2k4.
"""
import argparse
from bisect import bisect_left
from hashlib import sha256
from math import comb
import os
from pathlib import Path

R = 16
SIDE = 2 * R
SIZE = SIDE**2
TRIALS = 2048
CUTOFF = 8
TRANSCRIPT = Path(__file__).with_name("trial.bits")
CENTRAL = tuple(y*SIDE + x for y in range(R//2, 3*R//2) for x in range(R//2, 3*R//2))


def neighborhood(i):
    y, x = divmod(i, SIDE)
    return tuple(ny*SIDE + nx for ny, nx in ((y-1,x), (y+1,x), (y,x-1), (y,x+1))
                 if 0 <= ny < SIDE and 0 <= nx < SIDE)


NEIGHBORS = tuple(map(neighborhood, range(SIZE)))


class Bits:
    """Little-endian bit stream. Newly drawn chunks are saved before use."""
    def __init__(self, data=b"", output=None):
        self.data = bytearray(data)
        self.position = 0
        self.output = output

    def take(self, width):
        start, offset = divmod(self.position, 8)
        end = (self.position + width + 7) // 8
        while end > len(self.data):
            if self.output is None:
                raise EOFError("transcript ends early")
            chunk = os.urandom(4096)
            if self.output.write(chunk) != len(chunk):
                raise OSError("incomplete transcript write")
            self.output.flush()
            self.data.extend(chunk)
        self.position += width
        return (int.from_bytes(self.data[start:end], "little") >> offset) & ((1 << width)-1)

    def index(self, n):
        width = (n-1).bit_length()
        while True:
            x = self.take(width)
            if x < n:
                return x


def trial(bits):
    word = bits.take(SIZE)
    low = bytearray((word >> i) & 1 for i in range(SIZE))
    high = low.copy()
    # Maintaining counts avoids rescanning the entire square at every step.
    a = [sum(low[j] for j in row) for row in NEIGHBORS]
    b = [v + 4-len(row) for v, row in zip(a, NEIGHBORS)]
    active = []

    def changes(v, s):
        return s < 2 if v else s > 2

    def refresh(i):
        j = bisect_left(active, i)
        present = j < len(active) and active[j] == i
        unstable = changes(low[i], a[i]) or changes(high[i], b[i])
        if present and not unstable:
            active.pop(j)
        elif unstable and not present:
            active.insert(j, i)

    for i in range(SIZE):
        refresh(i)
    steps = 0
    while active:
        i = active[bits.index(len(active))]
        for state, counts in ((low, a), (high, b)):
            if changes(state[i], counts[i]):
                state[i] ^= 1
                delta = 2*state[i]-1
                for j in NEIGHBORS[i]:
                    counts[j] += delta
        if low[i] > high[i]:
            raise ArithmeticError("order lost")
        steps += 1
        if steps > 2*SIDE*(SIDE+1):
            raise ArithmeticError("energy bound exceeded")
        refresh(i)
        for j in NEIGHBORS[i]:
            refresh(j)

    return any(low[i] != high[i] for i in CENTRAL), steps


def soundness():
    numerator = sum(comb(TRIALS, k) * 8**(TRIALS-k) for k in range(CUTOFF+1))
    denominator = 9**TRIALS
    if not numerator * 10**90 < denominator:
        raise ArithmeticError("soundness threshold")
    return numerator, denominator


def run(bits):
    soundness()
    bad, total = [], 0
    for i in range(TRIALS):
        differs, steps = trial(bits)
        if differs:
            bad.append(i+1)
        total += steps
    if len(bits.data) != ((bits.position+32767)//32768)*4096:
        raise ValueError("unexpected trailing data")
    print("trials", TRIALS, "bad", len(bad), "indices", bad)
    print("joint steps", total, "bits consumed", bits.position)
    print("transcript bytes", len(bits.data), "sha256", sha256(bits.data).hexdigest())
    print("statistical test", "PASS" if len(bad) <= CUTOFF else "INCONCLUSIVE")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--draw", action="store_true", help="create trial.bits once")
    args = parser.parse_args()
    if args.draw:
        with TRANSCRIPT.open("xb") as output:
            run(Bits(output=output))
    else:
        run(Bits(TRANSCRIPT.read_bytes()))

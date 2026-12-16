"""Small deterministic checks for the paper. Standard library, Python 3.10+.

This file is independent of the Lean files and consumes no inputs. It checks
finite illustrations and arithmetic. It cannot establish the asymptotics.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb


def need(ok, why):
    if not ok:
        raise ValueError(why)


def rank(matrix, p):
    """Row reduction over Q (p=0) or the indicated prime field."""
    pivots = {}
    for row in matrix:
        row = tuple(x % p if p else Fraction(x) for x in row)
        while any(row):
            i = next(j for j, x in enumerate(row) if x)
            if i not in pivots:
                a = pow(row[i], -1, p) if p else 1 / row[i]
                pivots[i] = tuple((a*x) % p if p else a*x for x in row)
                break
            row = tuple((x-row[i]*y) % p if p else x-row[i]*y
                        for x, y in zip(row, pivots[i], strict=True))
    return len(pivots)


def exceptional():
    # One block of three bits. Test evaluation of 1, x, y, z.
    rows = [(1, *bits) for bits in product(range(2), repeat=3)]
    full = outlier = 0
    for subset in combinations(rows, 4):
        over_q, over_two = rank(subset, 0), rank(subset, 2)
        need(over_two <= over_q, "rank increased")
        full += over_q == 4
        if over_two < over_q:
            outlier += 1
            need(all(sum(row[1:]) % 2 == sum(subset[0][1:]) % 2 for row in subset),
                 "unexpected drop")
    even = [row for row in rows if sum(row[1:]) % 2 == 0]
    need([rank(even, p) for p in (0, 2, 3)] == [4, 3, 4], "even labels")
    need(rank(even + [(1, 0, 0, 1)], 2) == 4, "extension")
    need((full, outlier) == (58, 2), "all four-subsets")
    print("Four labels in the three-cube: 58/70 full rank over Q, 2 of these fail over F2.")


def cancellations():
    # All two-part graphs with one bit per part, both labels active.
    pairs = list(product(range(2), repeat=2))
    ext = conn = fails = 0
    for mask in range(16):
        edges = [pair for i, pair in enumerate(pairs) if mask >> i & 1]
        if any({e[j] for e in edges} != {0, 1} for j in (0, 1)):
            continue
        ext += 1
        # Is there a nonzero function of the form a(x) + b(y) vanishing on all edges?
        bad = False
        for a0, a1, b0, b1 in product(range(2), repeat=4):
            support = {e for e in pairs if (a0, a1)[e[0]] ^ (b0, b1)[e[1]]}
            if support and support.isdisjoint(edges):
                bad = True
        need(bad == (len(edges) == 2), "matching obstruction")
        fails += bad
        conn += not bad
    need((ext, conn, fails) == (7, 5, 2), "extension vs cancellation")
    print("Seven graphs extend every label. Both matchings fail the cancellation test.")


def clauses():
    # All sets of signed literals, including empty clauses and tautologies.
    checks = 0
    for m in range(6):
        for mask in range(1 << (2*m)):
            literals = [(i//2, i % 2) for i in range(2*m) if mask >> i & 1]
            for x in product(range(2), repeat=m):
                f = 1
                for i, v in literals:
                    truth = x[i] if v else 1-x[i]
                    f *= 1 - truth
                need(f == int(not any(x[i] == v for i, v in literals)), "literal sign")
                checks += 1
    print(f"Falsity products: {checks} pairs of a clause and an assignment on 0 to 5 bits.")


def packing():
    tests = 0
    for k in range(2, 13):
        for b in range(1, 14):
            seen = set()
            for u, v in product(range(b), repeat=2):
                nodes = [(i, u+i*v) for i in range(k)]
                need(all(0 <= h < k*b for i, h in nodes), "prefix capacity")
                pairs = set(combinations(nodes, 2))
                need(not pairs & seen, "common edge")
                seen.update(pairs)
                tests += 1
            need(len(seen) == b*b*comb(k, 2), "pair count")
    # Replacing the integer construction by arithmetic modulo B is unsound.
    def residues(u, v):
        return {(j, (u+j*v) % 4) for j in range(3)}
    need(len(residues(0, 0) & residues(0, 2)) == 2, "bad modular example")
    print(f"Packing: {tests} integer lines checked. Modulo 4 two different lines can share an edge.")


def comparison():
    # Count bad t-subsets exactly for small instances of the union estimate.
    samples = 0
    for k, b in product(range(2, 5), range(1, 6)):
        n = k*b
        for ell in range(b):
            for t in range(n+1):
                good = [1] + [0]*t
                for _ in range(k):
                    good = [sum(comb(b, i)*good[j-i] for i in range(min(j, ell)+1))
                            for j in range(t+1)]
                count = comb(n, t)
                need((count-good[t])*n**(ell+1) <= count*k*comb(b, ell+1)*t**(ell+1),
                     "union estimate")
                if 2*t <= n:
                    need(count * (n-t)**t >= comb(n-t, t)*n**t, "ratio")
                samples += 1
    print(f"Rank comparison: {samples} exact subset counts and all applicable binomial ratios.")
    # A common period of the rounding errors for 2m/3, m/8, b/8,
    # b/32 and m^2 / 2^18. The inequalities themselves are not periodic.
    start, period = 2**23, 3 * 2**18
    for m in range(start, start+period):
        b, k, M, t = m//8, 3*m, 3*m*m+1, (m*m)//2**18
        free, delta = k*b, (b//8)*(b//32+1)
        need(k <= b*b and 2*b <= 2*m+1 <= t, "width")
        need(3*t+2 < 6*t < delta <= free <= m*m, "degrees")
        need(2**24*t >= 8*M and 2**19*t >= m*m, "multipliers")
        need(96*512*t <= free and 9*(b//32+1) > (6*m).bit_length(), "rank fraction")
        need(2*(2*m//3) >= m+b+1 and 2*b+2*m//3 <= m, "packing parameters")
        need(2**45*t*t >= (m*m+2*2**45)*free, "exponential factor")
    print(f"Arithmetic at {period} successive m values starting at {start}.")


if __name__ == "__main__":
    clauses()
    cancellations()
    exceptional()
    packing()
    comparison()
    print("Finite examples passed. No proof verification performed.")

"""Exact verifier for the four-candidate result. Python standard library only."""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import combinations, permutations, product
from math import lcm
from pathlib import Path

A, B, C, D = range(4)
OPTIONS = (A, D, C, D)
PREFIXES = tuple(permutations(range(3)))
BALANCE = tuple(1 if p.index(A) < p.index(B) else -1 for p in PREFIXES)
EXTENSIONS = tuple(tuple(p[:i] + (D,) + p[i:] for i in range(4)) for p in PREFIXES)
HARD = ((2, 1, 1, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 0, 1, 1))
# A column consists of the same voter's ballot in the two third-round branches.
SUPPORT = (
    ((D, A, B, C), (A, B, D, C)),
    ((A, B, C, D), (A, B, D, C)),
    ((B, C, D, A), (B, D, C, A)),
    ((C, D, A, B), (D, C, A, B)),
    ((C, D, A, B), (C, A, B, D)),
)
ROOT_LO = (1 + Q("3.76789470027")) / 2
ROOT_HI = (1 + Q("3.76789470028")) / 2


def basic_heights(w):
    binary = {h for h in product(range(2), repeat=4) if min(h) == 0 and h[w] == 1}
    ternary = {h for h in permutations((0, 1, 1, 2)) if h[w] == 2}
    return sorted(binary | ternary)


def score_components(ballot, h, w):
    suffix_min = min(h[c] for c in ballot[ballot.index(w):])
    drop = max(h[a] - h[b] for j, a in enumerate(ballot) for b in ballot[j:])
    return suffix_min, drop


def check_reduction():
    """Check common maximizers on the two cones of sorted heights."""
    for end in [(0, 1, 1, 1), (0, 0, 0, 1)]:
        rays = [(0, 1, 1, 2), (0, 0, 1, 1), end]
        for ballot in permutations(range(4)):
            drops = [tuple(h[a] - h[b] for h in rays)
                     for i, a in enumerate(ballot) for b in ballot[i:]]
            assert tuple(map(max, zip(*drops))) in drops


def rational_scores(w):
    rows = {}
    for h in basic_heights(w):
        by_prefix = []
        for refinements in EXTENSIONS:
            values = []
            for p in refinements:
                f, delta = score_components(p, h, w)
                values.append(8 * f - 11 * delta)
            by_prefix.append(values)
        rows[h] = by_prefix
    return rows


def branch_maxima(pairs, scores, old, new):
    """Maximize a dual-weighted pair of scores over each single-voter insertion."""
    return {
        (h, k): tuple(max(old * x + new * y for x, y in zip(r, s))
                      for r, s in zip(scores[h], rational_new[k]))
        for h, k in pairs
    }


rational_new = rational_scores(D)


def all_pairs(w):
    return list(product(basic_heights(w), basic_heights(D)))


def dual_covers(dual, remaining, left_scores, right_scores):
    a, b, c, d, z = map(Q, dual)
    assert min(a, b, c, d, z) >= 0 and a + b + c + d > 0
    # Clear denominators once so the 96 column checks use exact integer arithmetic.
    scale = lcm(*(x.denominator for x in (a, b, c, d, z)))
    a, b, c, d, z = [int(x * scale) for x in (a, b, c, d, z)]
    left = branch_maxima({i for i, j in remaining}, left_scores, a, b)
    right = branch_maxima({j for i, j in remaining}, right_scores, c, d)
    return {(i, j) for i, j in remaining
            if all(x + y + z * q <= 0 for x, y, q in zip(left[i], right[j], BALANCE))}


def check_rational_duals():
    remaining = set(product(all_pairs(A), all_pairs(C)))
    assert len(remaining) == 10000
    left_scores, right_scores = rational_scores(A), rational_scores(C)
    certificates = Path(__file__).with_name('dual_weights.txt').read_text().splitlines()
    assert len(certificates) == len(set(certificates)) == 44
    for line in certificates:
        remaining -= dual_covers(line.split(), remaining, left_scores, right_scores)
    assert remaining == {(HARD[:2], HARD[2:])}
    print(f'{len(certificates)} rational LP duals cover 9999 of 10000 height tuples at D=15/4.')


def polynomial(s):
    return s**4 - s**3 - 2*s**2 - s - 5


def critical_column(left, right):
    q = 1 if left.index(A) < left.index(B) else -1
    coeff = [3*q, q, q, 0, 0]  # opening multiplier 3+s+s^2
    for power, (p, h, w) in enumerate(zip((left, left, right, right), HARD, OPTIONS)):
        f, delta = score_components(p, h, w)
        coeff[power] += f + delta
        coeff[power + 1] -= delta
    # Replace s^4 by s^3+2s^2+s+5.
    top = coeff.pop()
    return tuple(c + top * k for c, k in zip(coeff, (5, 1, 2, 1)))


def check_critical_dual():
    assert polynomial(ROOT_LO) < 0 < polynomial(ROOT_HI)
    tight = set()
    checked = 0
    for refinements in EXTENSIONS:
        for left, right in product(refinements, repeat=2):
            coeff = critical_column(left, right)
            assert max(coeff) <= 0
            checked += 1
            if not any(coeff):
                tight.add((left, right))
    assert checked == 96 and tight == set(SUPPORT) and len(tight) == 5
    print('Remaining tuple: all 96 quartic dual inequalities pass; five support columns are equalities.')


def leaf_costs(ballots, weights, h):
    """Build and check a common pseudometric; zero-distance classes are locations."""
    m, groups = len(h), len(ballots)
    size = m + groups
    distances = [[Q(0) for _ in range(size)] for _ in range(size)]
    for a, b in permutations(range(m), 2):
        distances[a][b] = Q(max(h[a], h[b]))
    for i, p in enumerate(ballots, m):
        for a in range(m):
            f, delta = score_components(p, h, a)
            distances[i][a] = distances[a][i] = Q(delta, 2) + f
        assert [distances[i][a] for a in p] == sorted(distances[i][:m])
    for i, j in permutations(range(m, size), 2):
        distances[i][j] = min(distances[i][a] + distances[a][j] for a in range(m))
    for i, j in product(range(size), repeat=2):
        assert distances[i][i] == 0 and distances[i][j] == distances[j][i] >= 0
        assert all(distances[i][j] <= distances[i][k] + distances[k][j] for k in range(size))
    return tuple(sum(k * distances[m+i][a] for i, k in enumerate(weights)) for a in range(m))


def distance_rows(ballots):
    rows = []
    for a, b, c in combinations(range(4 + len(ballots)), 3):
        edges = ((a, b), (b, c), (a, c))
        for positive in range(3):
            rows.append([(edge, 1 if j == positive else -1) for j, edge in enumerate(edges)])
    for i, ballot in enumerate(ballots, 4):
        for a, b in zip(ballot, ballot[1:]):
            rows.append([((a, i), 1), ((b, i), -1)])
    return rows


def check_leaf_metric_dual(ballots, weights, w, reference, bound, certificate):
    """Check dual feasibility in the distance LP with SC(reference)=1."""
    rows = distance_rows(ballots)
    residual = defaultdict(Q)
    for i, count in enumerate(weights, 4):
        residual[reference, i] += bound * count
        residual[w, i] -= count
    for token in certificate.split():
        index, value = token.split('=')
        multiplier = Q(value)
        assert multiplier >= 0 and 0 <= int(index) < len(rows)
        for edge, sign in rows[int(index)]:
            residual[edge] += multiplier * sign
    assert min(residual.values()) >= 0


def check_lower():
    weights = (4, 2, 21, 13, 2)
    for left, right in SUPPORT:
        assert tuple(c for c in left if c != D) == tuple(c for c in right if c != D)
    assert sum(k if p.index(A) < p.index(B) else -k for k, (p, _) in zip(weights, SUPPORT)) == 0
    ratios = []
    certificates = Path(__file__).with_name('leaf_metric_duals.txt').read_text().splitlines()
    assert len(certificates) == len(OPTIONS)
    for leaf, (w, h) in enumerate(zip(OPTIONS, HARD)):
        ballots = [pair[leaf // 2] for pair in SUPPORT]
        costs = leaf_costs(ballots, weights, h)
        assert min(costs) == costs[h.index(0)] > 0
        ratios.append(costs[w] / min(costs))
        check_leaf_metric_dual(ballots, weights, w, h.index(0), ratios[-1], certificates[leaf])
        print(f'42-voter leaf {leaf+1}: SC(A,B,C,D)={",".join(map(str,costs))}; ratio={ratios[-1]}')
    assert min(ratios) == Q(109, 29) > Q(15, 4)
    print('All four 36-variable distance LPs: exact feasible metric and matching Fraction dual.')

    # Check the coefficient table for the analytic limiting electorate.
    f_rows = ((1,0,2,1,1), (0,1,1,1,1), (1,1,1,1,0), (1,1,1,0,1))
    d_rows = ((1,2,1,1,1), (1,1,1,0,0), (1,1,1,0,1), (1,1,0,1,1))
    for i, (h, w) in enumerate(zip(HARD, OPTIONS)):
        assert [score_components(pair[i//2], h, w) for pair in SUPPORT] == list(zip(f_rows[i], d_rows[i]))

    # Positivity of a,b,c,d,e throughout the isolating interval.
    b = lambda s: (5-2*s)/(2*s)
    d = lambda s: (3-s)/2
    e = lambda s: 1-(s-1)**2/2
    assert min(b(ROOT_HI), d(ROOT_HI), e(ROOT_HI)) > 0
    assert Q(1, 2) - b(ROOT_LO) - d(ROOT_LO) - e(ROOT_LO) > 0
    print('Four-candidate optimum: 2s-1 for s^4-s^3-2s^2-s-5=0; '
          '3.76789470027 < 2s-1 < 3.76789470028.')


def main():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled.')
    check_reduction()
    print('Height reduction: 24 ballots on each of two cones; 10 basic heights per selectable winner.')
    check_rational_duals()
    check_critical_dual()
    check_lower()


if __name__ == '__main__':
    main()

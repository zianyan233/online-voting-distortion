"""Optimal four-candidate rule. Ballots list the arrived labels from best to worst.

At the second arrival keep a pairwise majority winner. Relabel this incumbent 0,
the discarded option 1, and the next two arrivals 2 and 3. Pass only the current
prefix to the corresponding function below. Functions accept ballot counts.
"""
from functools import cmp_to_key, lru_cache
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from metric_probe import (A, C, D, PREFIXES, EXTENSIONS, HARD, ROOT_LO, ROOT_HI,
                          all_pairs, basic_heights, branch_maxima, polynomial,
                          rational_scores, score_components)


def root_sign(coefficients):
    """Sign of a polynomial of degree at most two at the positive quartic root."""
    if not any(coefficients):
        return 0
    lo, hi = ROOT_LO, ROOT_HI
    while True:
        lower = sum(c * (lo if c > 0 else hi)**i for i, c in enumerate(coefficients))
        upper = sum(c * (hi if c > 0 else lo)**i for i, c in enumerate(coefficients))
        if lower > 0:
            return 1
        if upper < 0:
            return -1
        mid = (lo + hi) / 2
        if polynomial(mid) > 0:
            hi = mid
        else:
            lo = mid


@lru_cache(maxsize=2)
def tests(w):
    duals = [list(map(int, line.split())) for line in
             Path(__file__).with_name('dual_weights.txt').read_text().splitlines()]
    side = 0 if w == A else 2
    slopes = {tuple(row[side:side+2]) for row in duals}
    slopes.discard((0, 0))
    pairs = all_pairs(w)
    scores = rational_scores(w)
    by_pair = {pair: [] for pair in pairs}
    for a, b in sorted(slopes):
        for pair, vector in branch_maxima(pairs, scores, a, b).items():
            by_pair[pair].append(vector)
    return by_pair


def possible_pairs(w, counts):
    """Pairs of simultaneous bad height witnesses surviving the rational dual tests."""
    return [pair for pair, vectors in tests(w).items()
            if all(sum(k * v for k, v in zip(counts, vector)) > 0 for vector in vectors)]


def critical_left_sign(counts):
    weighted_sum = [0, 0, 0]
    def compare(x, y):
        return root_sign([a-b for a, b in zip(x, y)])
    for count, refinements in zip(counts, EXTENSIONS):
        polynomials = []
        for p in refinements:
            f, delta = score_components(p, HARD[0], A)
            g, eta = score_components(p, HARD[1], D)
            polynomials.append((f + delta, g + eta - delta, -eta))
        largest = max(polynomials, key=cmp_to_key(compare))
        for i, coefficient in enumerate(largest):
            weighted_sum[i] += count * coefficient
    return root_sign(weighted_sum)


def choose_third(ballot_counts):
    """Return 0 or 2, using triple rankings only; 0 held a weak majority over 1."""
    counts = [ballot_counts.get(p, 0) for p in PREFIXES]
    if not possible_pairs(A, counts):
        return A
    if not possible_pairs(C, counts):
        return C
    return A if critical_left_sign(counts) <= 0 else C


def certified_winner(w, ballot_counts):
    for h in basic_heights(w):
        total_f = total_delta = 0
        for ballot, count in ballot_counts.items():
            f, delta = score_components(ballot, h, w)
            total_f += count * f
            total_delta += count * delta
        if not total_delta:
            if total_f:
                return False
        elif polynomial(Q(total_f + total_delta, total_delta)) > 0:
            return False
    return True


def choose_fourth(incumbent, ballot_counts):
    """Return the incumbent or 3 after observing the full rankings."""
    return incumbent if certified_winner(incumbent, ballot_counts) else D


def check_rule():
    from collections import Counter
    from metric_probe import BALANCE, SUPPORT

    # Irreducibility over F_3 guarantees termination of root_sign.
    for degree in (1, 2):
        for low in product(range(3), repeat=degree):
            divisor = (*low, 1)
            remainder = [-5, -1, -2, -1, 1]
            for i in range(4, degree-1, -1):
                lead = remainder[i] % 3
                for j, v in enumerate(divisor):
                    remainder[i-degree+j] -= lead * v
            assert any(v % 3 for v in remainder)

    weights = [4, 2, 21, 13, 2]
    prefix = Counter()
    for pair, count in zip(SUPPORT, weights):
        prefix[tuple(c for c in pair[0] if c != D)] += count
    incumbent = choose_third(prefix)
    full = Counter()
    for pair, count in zip(SUPPORT, weights):
        full[pair[0 if incumbent == A else 1]] += count
    w = choose_fourth(incumbent, full)
    assert certified_winner(w, full)
    # Exercise both canonical outcomes at round three with unanimous prefixes.
    for p, majority in zip(PREFIXES, BALANCE):
        if majority == 1:
            assert choose_third({p: 1}) == p[0]
    print(f'Online rule replay at n=42: round three {incumbent}, round four {w} (A=0, C=2, D=3).')


def check_small_profiles():
    from collections import Counter
    from itertools import combinations_with_replacement, permutations
    decisions = {}
    checked = 0
    for n in range(1, 5):
        for profile in combinations_with_replacement(tuple(permutations(range(4))), n):
            if 2 * sum(p.index(A) < p.index(1) for p in profile) < n:
                continue
            prefix = tuple(sorted(tuple(c for c in p if c != D) for p in profile))
            if prefix not in decisions:
                decisions[prefix] = choose_third(Counter(prefix))
            counts = Counter(profile)
            assert certified_winner(choose_fourth(decisions[prefix], counts), counts)
            checked += 1
    print(f'All n=1..4 canonical full profiles pass: {checked} profiles, {len(decisions)} triple prefixes.')


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all-small', action='store_true', help='also exhaust electorates of sizes 1 through 4')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled.')
    check_rule()
    if args.all_small:
        check_small_profiles()

"""Optional SciPy discovery run. The independent proof replay needs only Python."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm

import numpy as np
from scipy.optimize import linprog
from metric_probe import (A, C, BALANCE, EXTENSIONS, OPTIONS, HARD, SUPPORT, all_pairs,
                          check_leaf_metric_dual, distance_rows, dual_covers, leaf_costs,
                          rational_scores, score_components)


def joint_columns(pair_a, pair_c):
    heights = pair_a + pair_c
    for q, refinements in zip(BALANCE, EXTENSIONS):
        for left, right in product(refinements, repeat=2):
            ballots = (left, left, right, right)
            scores = [score_components(p, h, w) for p, h, w in zip(ballots, heights, OPTIONS)]
            yield left, right, q, scores


def discover():
    left_scores, right_scores = rational_scores(A), rational_scores(C)
    remaining = set(product(all_pairs(A), all_pairs(C)))
    exceptions, weights = [], []
    while remaining:
        pair_a, pair_c = min(remaining)
        columns = [[*(8*f-11*d for f, d in scores), q]
                   for _, _, q, scores in joint_columns(pair_a, pair_c)]
        lp = linprog([0, 0, 0, 0, 1], A_ub=columns, b_ub=[0]*len(columns),
                     A_eq=[[1, 1, 1, 1, 0]], b_eq=[1])
        if lp.status == 2:
            exceptions.append((pair_a, pair_c))
            remaining.remove((pair_a, pair_c))
            continue
        if not lp.success:
            raise RuntimeError(lp.message)
        fractions = [Q(float(x)).limit_denominator(10**6) for x in lp.x]
        denominator = lcm(*(x.denominator for x in fractions))
        dual = [int(x * denominator) for x in fractions]
        covered = dual_covers(dual, remaining, left_scores, right_scores)
        assert (pair_a, pair_c) in covered
        remaining -= covered
        weights.append(dual)
    return weights, exceptions


def balanced_adversary(hard):
    columns = list(joint_columns(*hard))
    f = np.array([[v for v, _ in c[3]] for c in columns]).T
    delta = np.array([[d for _, d in c[3]] for c in columns]).T
    q = [c[2] for c in columns]
    lower, upper = 3.7, 3.8
    for _ in range(35):
        target = (lower + upper) / 2
        margins = 2*f - (target-1)*delta
        lp = linprog([0]*96+[-1], A_ub=np.column_stack((-margins, np.ones(4))),
                     b_ub=np.zeros(4), A_eq=[[*q,0], [1]*96+[0]], b_eq=[0,1],
                     bounds=[(0,None)]*96+[(None,None)])
        if not lp.success:
            raise RuntimeError(lp.message)
        if lp.x[-1] > 0:
            lower = target
        else:
            upper = target
    print(f'Numerical search seed only: D approximately {lower:.10f}. Positive columns:')
    for i, mass in enumerate(lp.x[:-1]):
        if mass > 1e-7:
            print(columns[i][:2], f'{mass:.8f}')


def solve_leaf_metrics():
    counts = (4, 2, 21, 13, 2)
    edges = list(combinations(range(9), 2))

    def social_cost(candidate):
        row = np.zeros(len(edges), dtype=int)
        for voter, count in enumerate(counts, 4):
            row[edges.index((candidate, voter))] = count
        return row

    bounds = []
    for index, (w, h) in enumerate(zip(OPTIONS, HARD)):
        ballots = [pair[index//2] for pair in SUPPORT]
        rows = distance_rows(ballots)
        matrix = np.zeros((len(rows), len(edges)), dtype=int)
        for i, row in enumerate(rows):
            for edge, sign in row:
                matrix[i, edges.index(edge)] = sign
        reference = h.index(0)
        lp = linprog(-social_cost(w), A_ub=matrix, b_ub=np.zeros(len(rows)),
                     A_eq=[social_cost(reference)], b_eq=[1])
        if not lp.success:
            raise RuntimeError(lp.message)
        dual = [Q(float(-x)).limit_denominator(10**6) for x in lp.ineqlin.marginals]
        certificate = ' '.join(f'{i}={y}' for i, y in enumerate(dual) if y)
        bound = Q(float(-lp.eqlin.marginals[0])).limit_denominator(10**6)
        check_leaf_metric_dual(ballots, counts, w, reference, bound, certificate)
        costs = leaf_costs(ballots, counts, h)
        assert bound == costs[w] / costs[reference]
        bounds.append(str(bound))
    print('Independent distance-LP search, exact optimal values: ' + ', '.join(bounds))


def main():
    weights, exceptions = discover()
    print(f'Exact-checked certificates discovered: {len(weights)}. Residual tuple(s): {exceptions}')
    assert len(exceptions) == 1
    balanced_adversary(exceptions[0])
    solve_leaf_metrics()


if __name__ == '__main__':
    main()

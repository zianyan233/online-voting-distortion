"""Exact finite checks for the fixed-electorate binary-tree proof in paper/main.pdf."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def instance(node, level, levels, pointers, n, nodes):
    """Merge the two ranked lists. Every node has an independent fair pointer."""
    if level == len(levels):
        leaf = node - (1 << level)
        result = ([(leaf,)] * n, leaf)
    else:
        left, c_left = instance(2 * node, level+1, levels, pointers, n, nodes)
        right, c_right = instance(2 * node+1, level+1, levels, pointers, n, nodes)
        rankings = []
        exceptional = levels[level]
        for i, (a, b) in enumerate(zip(left, right)):
            cut = 0 if i == exceptional else a.index(c_left) + 1
            rankings.append(a[:cut] + b + a[cut:])
        champion = c_right if pointers & (1 << (node-1)) else c_left
        result = (rankings, champion)
    nodes[node] = result
    return result


def finite_game(n, levels):
    """Optimal Bayes cost by exact backward induction on observed ballot prefixes."""
    m = 2**len(levels)
    histories = {}
    hidden = {}
    for pointers in range(1 << (m-1)):
        nodes = {}
        rankings, champion = instance(1, 0, levels, pointers, n, nodes)
        costs = histories.setdefault(tuple(rankings), [0]*m)
        for c in range(m):
            costs[c] += sum(1 if p.index(c) <= p.index(champion) else 3 for p in rankings)
        for node in range(1, m):
            ballots, target = nodes[node]
            level = node.bit_length()-1
            color = levels[level]
            last = max(ballots[0])
            observed = tuple(tuple(c for c in p if c <= last) for p in rankings)
            deleted_pointer = pointers & ~(1 << (node-1))
            key = (node, deleted_pointer)
            assert hidden.setdefault(key, observed) == observed
            for c in ballots[0]:
                child = 2*node if c in nodes[2*node][0][0] else 2*node+1
                child_ballots, child_champion = nodes[child]
                for i, j in combinations(range(n), 2):
                    succeeds = all(ballots[k].index(c) <= ballots[k].index(target) for k in (i, j))
                    if succeeds:
                        assert all(child_ballots[k].index(c) <= child_ballots[k].index(child_champion)
                                   for k in (i, j))
                        if color in (i, j):
                            assert child % 2 == ((pointers >> (node-1)) & 1)

    count = len(histories)
    for t in range(m, 1, -1):
        previous = defaultdict(lambda: [0]*(t-1))
        for rankings, costs in histories.items():
            prefix = tuple(tuple(c for c in p if c < t-1) for p in rankings)
            for incumbent in range(t-1):
                previous[prefix][incumbent] += min(costs[incumbent], costs[-1])
        histories = previous
    total_cost = next(iter(histories.values()))[0]
    return count, Q(total_cost, n * (1 << (m-1)))


def main():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled.')
    count, value = finite_game(3, (0, 1, 2))
    assert (count, value) == (12, Q(331, 192))
    print(f'Pointer construction replay: n=3, m=8, 128 pointer assignments, {count} ordinal profiles.')
    print(f'All prefix-hiding and pair implications pass; exact Bayes distortion of this small distribution = {value}.')
    # M_l <= 2/(l+2). The report proves this for every depth, including these blocks.
    first, second = 24, 32 * (2**24) - 2
    pair_sum = 2 * Q(2, first+2) + 2**first * Q(2, second+2)
    three_lower = 3 - Q(2, 3) * (1 + pair_sum)
    assert three_lower == Q(683, 312)
    print(f'n=3 finite analytic example: m=2^{first+second}, lower bound {three_lower}.')
    # Using L = 128*2^k-2 for each block makes every pair probability <= 1/64.
    five_lower = 3 - Q(2, 5) * (1 + Q(comb(5, 2), 64))
    assert five_lower == Q(203, 80) > Q(5, 2)
    print(f'n=5 finite analytic example: four recursively specified blocks, lower bound {five_lower} > 5/2.')
    print('General fixed-n supremum over horizons: 3-2/n (analytic proof in paper/main.pdf).')


if __name__ == '__main__':
    main()

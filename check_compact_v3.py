"""Finite stress tests for compact_v3.tex. Python 3.9+, no dependencies.
They check finite raw costs F, not eventual costs s or infinite-order claims.
Run: python -I -B -S check_compact_v3.py
"""
from fractions import Fraction
from functools import lru_cache

LIMIT = 200_000
LO, HI = Fraction(16, 9), Fraction(2)


def require(ok, data):
    if not ok:
        raise ArithmeticError(data)


def by_value(N, seeds):
    """Propagate a finalized cost to its successor and all forward products."""
    cost = [N+1]*(N+1)
    cost[1] = 1
    for n, w in seeds:
        if n <= N:
            cost[n] = min(cost[n], w)
    for v in range(1, N):
        cost[v+1] = min(cost[v+1], cost[v]+1)
        for u in range(2, min(v, N//v)+1):
            cost[u*v] = min(cost[u*v], cost[u]+cost[v])
    return cost


def by_cost(N, seeds):
    """Build sorted layers of first occurrence, using no data from by_value."""
    layer = [[]]
    cost = [0]*(N+1)
    missing, w = N, 0
    while missing:
        w += 1
        require(w <= 1+3*(N.bit_length()-1), ('binary bound', w))
        new = {1} if w == 1 else set()
        new.update(n for n, weight in seeds if weight == w and n <= N)
        new.update(v+1 for v in layer[w-1] if v < N and not cost[v+1])
        for j in range(1, w//2+1):
            for u in layer[j]:
                if u == 1:
                    continue
                for v in layer[w-j]:
                    if u*v > N:
                        break
                    if not cost[u*v]:
                        new.add(u*v)
        fresh = sorted(v for v in new if not cost[v])
        for v in fresh:
            cost[v] = w
        missing -= len(fresh)
        layer.append(fresh)
    return cost


def top(cost):
    # For each v use the least denominator exponent with F(v)-3k <= 2.
    # Larger exponents divide that point by at least 3.
    out = set()
    for v in range(1, len(cost)):
        denom = 3**(cost[v]//3)
        if 9*v >= 16*denom:
            out.add(Fraction(v, denom))
    return out


def test_model(name, chosen, other=(), negative=False):
    seeds = tuple(chosen)+tuple(other)
    # Exactly compare charges with eta and 4*eta, without floating point.
    if not negative:
        for n, w in seeds:
            require(n >= 6 and 3**(w-2)*8 >= n**3, ('eta', n, w))
        for n, w in other:
            require(3**(w-8)*2**12 >= n**3, ('4 eta', n, w))
    vcost, wcost = by_value(LIMIT, seeds), by_cost(LIMIT, seeds)
    for n in range(1, LIMIT+1):
        require(vcost[n] == wcost[n], (name, n, vcost[n], wcost[n]))
    got = top(vcost)
    want = {LO, HI}
    for n, w in chosen:
        require(w % 3 == 2, (n, w))
        z = Fraction(n, 3**(w//3))
        require(LO < z < HI, z)
        want.add(z)
    if negative:
        require(Fraction(19, 9) in got, 'failed negative control')
    else:
        require(got == want, (name, got, want))
    print(name, 'costs agree up to', LIMIT, 'top:', ', '.join(map(str, sorted(got, reverse=True))))


# Exhaust small product/successor trees. A state is (old, new, ratio, drops).
# For a legal marking, every successor ancestor of a marked node is marked.
# Multiple parse trees giving the same state are merged.
@lru_cache(None)
def cases(nodes):
    if nodes == 1:
        return {(v, v, Fraction(1), 0) for v in (2, 3, 17)}
    states = set()
    for a, b, r, d in cases(nodes-1):
        states.add((a+1, b, r*Fraction(a, a+1), d+1))
        if d == 0:
            states.add((a+1, b+1, r, 0))
    for i in range(1, (nodes-1)//2+1):
        for a, b, r, d in cases(i):
            for x, y, s, e in cases(nodes-1-i):
                states.add((a*x, b*y, r*s, d+e))
    return states



def test_inclusion():
    """Five optional top points. Test every ordered pair of the 32 finite models."""
    # In descending order of R(p), with 17/9 = 51/27.
    atoms = [(53, 11), (52, 11), (17, 8), (50, 11), (49, 11)]
    z = [Fraction(m, 3**(w//3)) for m, w in atoms]
    require(all(hi > lo for hi, lo in zip(z, z[1:])), "order")
    N = 10000
    # F(v)//3 is the first admissible denominator exponent for raw numerator v.
    # If one model allows a smaller exponent, test the largest point it gains
    # for that numerator, including points below the prescribed interval.
    models = []
    counts = 0
    for mask in range(1 << len(atoms)):
        selected = [p for i, p in enumerate(atoms) if mask & (1 << i)]
        costs = by_value(N, selected)
        require(costs[1:] == by_cost(N, selected)[1:], ("cost disagreement", mask))
        expected = {HI, LO} | {z[i] for i in range(len(z)) if mask & (1 << i)}
        require(top(costs) == expected, ("prescription", mask))
        models.append(([w//3 for w in costs], top(costs)))
    for i, (a, u) in enumerate(models):
        for j, (b, v) in enumerate(models):
            require((u <= v) == ((i & j) == i), ("inclusion", i, j))
            if i != j:
                difference = max(z[h] for h in range(len(z)) if (i ^ j) & (1 << h))
                require(max(u ^ v) == difference, ("largest difference", i, j))
            new = [z[h] for h in range(len(z)) if i & ~j & (1 << h)]
            high = max(new, default=Fraction(0))
            for n in range(1, N+1):
                if a[n] < b[n]:
                    require(n*high.denominator <= high.numerator*3**a[n],
                            ("defect cutoff", i, j, n))
                    counts += 1
    print("Inclusion and largest difference: 32 models, 1024 ordered pairs.")
    print("Strict denominator improvements tested:", counts)

if __name__ == '__main__':
    require(2**12*5**3 > 3**7*6**3, 'lambda > 4 eta')
    require(2**12 > 5**3 * 3**3 and 2**12 > 3**7, 'small leaves')
    require(16**3 > 3*9**3 and 3**2 > 2**3, 'normalization')
    require(3**19 > 2**30, 'eta > 1/10')
    count = 0
    for j in range(1, 11):
        for a, b, r, d in cases(j):
            require(b*r.denominator == a*r.numerator and (b < a) == (d > 0), (a, b, r, d))
            count += 1
    print('Deletion identity:', count, 'states across sizes 1,...,10')
    basic = [(17, 8)]
    several = [(49, 11), (50, 11), (52, 11), (53, 11)]
    test_model('empty', [])
    test_model('17', basic)
    test_model('multiple', basic+several)
    test_model('higher-defect', basic+several, [(23, 9), (17, 9), (71, 13)])
    # Below eta: 19 at cost 8 puts 19/9 above 2. Only finite behavior is tested.
    test_model('outside hypotheses', [], [(19, 8)], negative=True)
    test_inclusion()
    print('Finite checks passed. Infinite statements require the proof.')

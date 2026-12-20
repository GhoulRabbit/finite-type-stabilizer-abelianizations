"""Binary depth-two example: recursion with a nonabelian kernel.
Compare against exhaustive homomorphism enumeration on permutation groups.
The only local import is the independent v2 finite permutation check.
"""
from collections import Counter
from itertools import product

import verify as tree


def require(test):
    if not test:
        raise ArithmeticError("kernel comparison failed")


class Target:
    """Order 2*order. Normal form x^i y^j, yxy^-1=x^-1, y^2=x^square."""

    def __init__(self, square, order=8):
        self.G = tuple(range(2*order))
        self.H = self.G[::2]
        self.mul = [[((a % order + (-b if a >= order else b)
                      + square * (a // order) * (b // order)) % order) + ((a ^ b) & order)
                     for b in self.G] for a in self.G]
        m = self.mul
        self.inv = [next(b for b in self.G if m[a][b] == 0) for a in self.G]
        require(all(m[a][m[b][c]] == m[m[a][b]][c]
                    for a, b, c in product(self.G, repeat=3)))
        if order >= 8:
            require(any(m[a][b] != m[b][a] for a, b in product(self.H, repeat=2)))
        self.conj = [[m[m[a][b]][self.inv[a]] for b in self.G] for a in self.G]
        self.cache = {}

    def closure(self, alphabet):
        key = frozenset(alphabet)
        if key not in self.cache:
            found, todo = {0}, [0]
            while todo:
                x = todo.pop()
                for a in key:
                    v = self.mul[x][a]
                    if v not in found:
                        todo.append(v)
                        found.add(v)
            self.cache[key] = frozenset(found)
        return self.cache[key]

    def commute(self, A, B):
        return all(self.mul[a][b] == self.mul[b][a] for a in A for b in B)


def direct_maps(group, target, options):
    """A Cayley graph test, with no section, orbit or extension recursions."""
    identity = tuple(range(len(group[0])))
    generators, generated = [], {identity}
    for a in sorted(group):
        if a not in generated:
            generators.append(a)
            generated = tree.closure(identity, generators)
    require(len(generated) == len(group))
    for a in tuple(generators):
        others = [b for b in generators if b != a]
        if a in tree.closure(identity, others):
            generators = others
    require(len(tree.closure(identity, generators)) == len(group))
    m = target.mul
    trans = {x: tuple(tree.mul(z, x) for z in generators) for x in group}
    for values in product(*(options(z) for z in generators)):
        tab, todo = {identity: 0}, [identity]
        valid = True
        while todo and valid:
            x = todo.pop()
            for y, v in zip(trans[x], values):
                w = m[v][tab[x]]
                if y in tab:
                    if tab[y] != w:
                        valid = False
                        break
                else:
                    tab[y] = w
                    todo.append(y)
        if valid:
            require(len(tab) == len(group))
            yield tab, generators


def direct(group, t, E):
    """Tabulate the exact records for K and the lifts above the root map."""
    K = [a for a in group if tree.root(a) == 0]
    d = tree.mul(t, t)
    totals = Counter()
    for tab, gen in direct_maps(K, E, lambda _: E.H):
        im = frozenset(tab.values())
        totals[im, tab[d], None] += 1
        for a in E.G:
            if all(tab[tree.conj(t, k)] == E.conj[a][tab[k]] for k in gen):
                totals[im, tab[d], a] += 1
    lifts = Counter()
    for tab, _ in direct_maps(group, E, lambda x: E.G[tree.root(x)::2]):
        lifts[frozenset(tab.values())] += 1
    return totals, lifts


def initial(E):
    # K/St(1) = 1. The third field is a positive requirement of
    # equivariance for conjugation by t, or None if none is requested.
    return Counter({(frozenset([0]), 0, b): 1 for b in (*E.G, None)})


def step(counts, E):
    """K = K^2 <d>, with d=t^2=(t,t), d^2=(d,d), t=(1,t) swap.
    A parent taking d to u requires Ad(u) on both children.
    With Ad(b) requested on the parent, the second child is determined
    and the remaining transport loop compares Ad(b^2) with Ad(u).
    """
    new = Counter()
    m, c = E.mul, E.conj
    for u in E.H:
        choices = [(A, v, n) for (A, v, a), n in counts.items() if a == u]
        for A, v, n in choices:
            for B, w, r in choices:
                if m[v][w] == m[u][u] and E.commute(A, B):
                    new[E.closure(A | B | {u}), u, None] += n*r
            for b in E.G:
                if c[b][u] != u or m[v][c[b][v]] != m[u][u]:
                    continue
                if any(c[m[b][b]][a] != c[u][a] for a in A):
                    continue
                B = frozenset(c[b][a] for a in A)
                if E.commute(A, B):
                    new[E.closure(A | B | {u}), u, b] += n
    return new


def extend(counts, E):
    answer = Counter()
    # Lifts to E of G -> C2, where the kernel is the index-two subgroup H.
    for (A, u, b), n in counts.items():
        if b is not None and b % 2 == 1 and E.mul[b][b] == u:
            answer[E.closure(A | {b})] += n
    return answer


def example(square, name):
    E = Target(square)
    P = {w for w in product(range(2), repeat=3) if sum(w) % 2 == 0}
    counts, t = initial(E), (0,)
    for level, group in enumerate(tree.build(P, 4), 1):
        t = tree.join(1, tuple(range(len(t))), t)
        require(t in group)
        if level > 1:
            counts = step(counts, E)
        want, lifts = direct(group, t, E)
        require(counts == want)
        require(extend(counts, E) == lifts)
        require(sum(lifts.values()) == (2**level if level >= 2 else (4 if not square else 0)))
        print(name, "level", level, "records", len(counts), "lifts", sum(lifts.values()),
              "proper", lifts[frozenset(E.G)], "exact image counts agree")
    while True:
        nxt = step(counts, E)
        level += 1
        require(all(nxt[z] >= c for z, c in counts.items()))
        if set(nxt) == set(counts):
            require(extend(counts, E)[frozenset(E.G)] == 0)
            require((level-1) == (5 if square == 0 else 4))
            print(name, "record support stable from level", level-1)
            break
        counts = nxt
    counts = nxt
    while level < 12:
        counts = step(counts, E)
        level += 1
        require(sum(extend(counts, E).values()) == 2**level)
    lifts = extend(counts, E)
    print(name, "level", level, "by recursion", sum(lifts.values()),
          "proper", lifts[frozenset(E.G)])


def threshold():
    """A direct check for the order-eight counterexample."""
    E = Target(0, 4)
    P = {w for w in product(range(2), repeat=3) if sum(w) % 2 == 0}
    counts = initial(E)
    for n, group in enumerate(tree.build(P, 4), 1):
        if n > 1:
            counts = step(counts, E)
        images = Counter(frozenset(tab.values()) for tab, _ in
                         direct_maps(group, E, lambda x: E.G[tree.root(x)::2]))
        require(images == extend(counts, E))
        proper = images[frozenset(E.G)]
        require((proper > 0) == (n == 4))
        print("D8 level", n, "lifts", sum(images.values()), "proper", proper)


if __name__ == "__main__":
    example(0, "D16")
    example(4, "Q16")
    threshold()

#!/usr/bin/env python3
"""Checker for: ten cyclic difference sets that do not exist.

Pure Python 3 (standard library only), exact integer arithmetic throughout.  Mathematics:
https://generalised.si/research/open-cyclic-difference-sets

  python3 check.py                run everything (about one minute); exit status 0 only if every check passes
  python3 check.py --skip-search  leave out the one exhaustive enumeration (the orbit unions for (1111,186,31))

What it checks: the arithmetic hypotheses of every argument in the paper, the finite steps of the two hand proofs,
every list in data/ against the definition, the image counts of (1925,260,35) at the quotients C_5, C_7 and C_11, and
the enumeration of unions of orbits of the multiplier 31 for (1111,186,31).  What it does NOT reproduce is printed at
the end of the output ([10]).

Conventions.  Z_v is the cyclic group of order v.  An element of Z[zeta_p] is stored as an integer vector c of length p,
x = sum_j c_j zeta^j; c and c + t(1,...,1) are the same element (1 + zeta + ... + zeta^(p-1) = 0).
"""
import sys, os, hashlib, math, time
from math import gcd, comb

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, 'data')
FAIL = []

# (v, k, lambda), in the order of the table in the paper
CASES = [(1785, 224, 28), (1925, 260, 35), (639, 232, 84), (1801, 225, 28), (2160, 255, 30),
         (781, 300, 115), (1111, 186, 31), (2869, 240, 20), (469, 208, 92), (1093, 169, 26)]


def say(*a):
    print(*a, flush=True)


def require(cond, msg):
    if not cond:
        FAIL.append(msg)
        say('  FAILED:', msg)
    return cond


# ------------------------------------------------------------------------------------------------------ number theory
def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors(n):
    ds = [1]
    for p, e in factor(n).items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return sorted(ds)


def phi(n):
    r = n
    for p in factor(n):
        r = r // p * (p - 1)
    return r


def order(a, m):
    """multiplicative order of a modulo m (gcd(a, m) = 1)"""
    if m == 1:
        return 1
    x, k = a % m, 1
    while x != 1:
        x = x * a % m
        k += 1
    return k


def subgroup(a, m):
    out, x = [1 % m], a % m
    while x != 1 % m:
        out.append(x)
        x = x * a % m
    return out


def self_conjugate(p, w):
    """complex conjugation fixes the primes of Z[zeta_w] above p: p^j = -1 (mod w) for some j (always, for w <= 2)"""
    return w <= 2 or (w - 1) in set(subgroup(p, w))


def ideal_patterns(w, n):
    """Ideals I of Z[zeta_w] with I conj(I) = (n), each prime p | n treated separately.  Returns (rows, total).
    p^a || w, wp = w / p^a, e = v_p(n): the primes P above p have ramification phi(p^a), residue degree f = ord_wp(p),
    g = phi(wp)/f of them; v_P(n) = m = phi(p^a) e.  If p is self-conjugate modulo wp every P is fixed by conjugation
    and v_P(I) = m/2 is forced (no ideal if m is odd); otherwise the g primes form g/2 pairs {P, conj P}, v_P(I) is any
    of 0..m on one of the pair and m - v_P(I) on the other, giving (m + 1)^(g/2) ideals."""
    rows, total = [], 1
    for p, e in factor(n).items():
        a, wp = 0, w
        while wp % p == 0:
            wp //= p
            a += 1
        ram = phi(p ** a) if a else 1
        f = order(p, wp) if wp > 1 else 1
        g = phi(wp) // f if wp > 1 else 1
        sc = self_conjugate(p, wp)
        m = ram * e
        cnt = (1 if m % 2 == 0 else 0) if sc else (m + 1) ** (g // 2)
        rows.append((p, e, a, f, g, sc, cnt))
        total *= cnt
    return rows, total


def hilbert(a, b, p):
    """Hilbert symbol (a, b)_p of non-zero integers; p = 0 is the real place."""
    if p == 0:
        return -1 if a < 0 and b < 0 else 1

    def split(x):
        c = 0
        while x % p == 0:
            x //= p
            c += 1
        return x, c

    u, al = split(a)
    w, be = split(b)
    if p == 2:
        eps = lambda x: ((x - 1) // 2) % 2
        om = lambda x: ((x * x - 1) // 8) % 2
        return -1 if (eps(u) * eps(w) + al * om(w) + be * om(u)) % 2 else 1
    leg = lambda x: 1 if pow(x % p, (p - 1) // 2, p) == 1 else -1
    s = -1 if (al * be) % 2 and p % 4 == 3 else 1
    if be % 2:
        s *= leg(u)
    if al % 2:
        s *= leg(w)
    return s


def bruck_ryser_chowla(v, k, lam):
    """necessary condition for a symmetric (v, k, lambda) design"""
    n = k - lam
    if v % 2 == 0:
        return math.isqrt(n) ** 2 == n
    c = (-1) ** ((v - 1) // 2) * lam
    ps = {2} | set(factor(n)) | set(factor(lam))
    return hilbert(n, c, 0) == 1 and all(hilbert(n, c, p) == 1 for p in ps)


def mann_violations(v, n):
    """(w, p): w | v, p | n to an odd power, p does not divide w, p self-conjugate modulo w: Mann's test excludes v"""
    out = []
    for w in divisors(v):
        if w > 1:
            for p, e in factor(n).items():
                if e % 2 == 1 and w % p and self_conjugate(p, w):
                    out.append((w, p))
    return out


def classical_multipliers(v, k, lam):
    """Second multiplier theorem: n1 | n, gcd(n1, v) = 1, n1 > lambda, t in the intersection of the groups <p> (p | n1)
    modulo v.  Returns the rows (n1, n1 > lambda, |A(n1)|) and the group generated by the A(n1) with n1 > lambda."""
    n = k - lam
    rows, gens = [], set()
    for n1 in divisors(n):
        if n1 == 1 or gcd(n1, v) != 1:
            continue
        A = None
        for p in factor(n1):
            S = set(subgroup(p, v))
            A = S if A is None else A & S
        rows.append((n1, n1 > lam, len(A)))
        if n1 > lam:
            gens |= A
    G = {1}
    while True:
        new = G | {a * g % v for a in G for g in gens}
        if len(new) == len(G):
            break
        G = new
    return rows, G


def orbits_of(group, v):
    seen, orbs = [-1] * v, []
    for a in range(v):
        if seen[a] < 0:
            o = sorted({a * g % v for g in group})
            for y in o:
                seen[y] = len(orbs)
            orbs.append(o)
    return orbs, seen


def sizes_of(orbs):
    c = {}
    for o in orbs:
        c[len(o)] = c.get(len(o), 0) + 1
    return sorted(c.items())


# ------------------------------------------------------------------------------------------------ contractions, images
def autocorr(b):
    w = len(b)
    return [sum(b[j] * b[(j + s) % w] for j in range(w)) for s in range(w)]


def is_image(b, v, k, lam):
    """b in Z^w is the contraction onto Z_w (w | v, w = len(b)) of a (v,k,lam) difference set, as far as the quotient can
    tell: 0 <= b_j <= v/w, sum b = k, sum_j b_j b_{j+s} = lam v/w for s != 0 (and k + lam (v/w - 1) for s = 0)."""
    w = len(b)
    A = autocorr(b)
    return (v % w == 0 and sum(b) == k and min(b) >= 0 and max(b) <= v // w
            and all(A[s] == lam * (v // w) for s in range(1, w)) and A[0] == k + lam * (v // w - 1))


def canon(b):
    w = len(b)
    return min(tuple(b[(i + s) % w] for i in range(w)) for s in range(w))


def act(b, u):
    w = len(b)
    return tuple(b[(u * j) % w] for j in range(w))


def read_lists(name):
    with open(os.path.join(DATA, name)) as f:
        return [tuple(int(x) for x in line.split()) for line in f if line.strip()]


# --------------------------------------------------------------------------------------------------------- Z[zeta_p]
def zmul(x, y):
    p = len(x)
    r = [0] * p
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                r[(i + j) % p] += a * b
    return r


def zconj(x):
    p = len(x)
    return [x[(-j) % p] for j in range(p)]


def znorm_eq(x, n):
    """x conj(x) = n in Z[zeta_p]"""
    c = zmul(x, zconj(x))
    d = c[0] - n
    return all(c[j] == d for j in range(1, len(x)))


def zdet(M):
    """exact determinant (Bareiss)"""
    M = [row[:] for row in M]
    n, sign, prev = len(M), 1, 1
    for i in range(n - 1):
        if M[i][i] == 0:
            for r in range(i + 1, n):
                if M[r][i] != 0:
                    M[i], M[r] = M[r], M[i]
                    sign = -sign
                    break
            else:
                return 0
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                M[r][c] = (M[r][c] * M[i][i] - M[r][i] * M[i][c]) // prev
        prev = M[i][i]
    return sign * M[n - 1][n - 1]


def znorm(x):
    """norm of x from Q(zeta_p) to Q: determinant of multiplication by x on the basis 1, zeta, ..., zeta^(p-2)"""
    p = len(x)
    cols = []
    for i in range(p - 1):
        y = [x[(j - i) % p] for j in range(p)]          # x * zeta^i
        cols.append([y[j] - y[p - 1] for j in range(p - 1)])
    return zdet([[cols[i][j] for i in range(p - 1)] for j in range(p - 1)])


def ones_mod(d, m):
    """d (a vector) is congruent modulo m to a multiple of (1,...,1)?  Then x lies in m Z[zeta]."""
    return len({t % m for t in d}) == 1


# ------------------------------------------------------------------------------------------------------------ [0]
def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        h.update(f.read())
    return h.hexdigest()


def step0_hashes():
    say('[0] files against SHA256SUMS')
    ok = 0
    with open(os.path.join(HERE, 'SHA256SUMS')) as f:
        for line in f:
            h, name = line.split(None, 1)
            name = name.strip().lstrip('*')
            fp = os.path.join(HERE, name)
            ok += require(os.path.exists(fp) and sha256(fp) == h, 'sha256 of ' + name)
    say('  %d files match' % ok)


# ------------------------------------------------------------------------------------------------------------ [1]
def step1_parameters():
    say('[1] the ten parameter sets: k(k-1) = lam(v-1); n; gcd(v, n); Bruck-Ryser-Chowla; Mann at every divisor of v')
    say('  controls: BRC rejects (43,7,1) (order 6): %s; accepts (31,6,1) (order 5): %s'
        % (not bruck_ryser_chowla(43, 7, 1), bruck_ryser_chowla(31, 6, 1)))
    require(not bruck_ryser_chowla(43, 7, 1) and bruck_ryser_chowla(31, 6, 1), 'BRC controls')
    for v, k, lam in CASES:
        n = k - lam
        ok1 = k * (k - 1) == lam * (v - 1)
        brc = bruck_ryser_chowla(v, k, lam)
        mv = mann_violations(v, n)
        fv = ' '.join('%d^%d' % (p, e) if e > 1 else str(p) for p, e in factor(v).items())
        fn = ' '.join('%d^%d' % (p, e) if e > 1 else str(p) for p, e in factor(n).items())
        say('  (%d,%d,%d): v = %s, n = %d = %s, gcd(v,n) = %d, identity %s, BRC %s, Mann violations %s'
            % (v, k, lam, fv, n, fn, gcd(v, n), 'ok' if ok1 else 'FALSE', 'ok' if brc else 'FAILS', mv or 'none'))
        require(ok1 and brc and not mv, 'parameters and classical tests of (%d,%d,%d)' % (v, k, lam))
    sqf = sorted(v for v, k, lam in CASES if all(e == 1 for e in factor(v).values()))
    say('  v squarefree, so Z_v is the only abelian group of order v: %s' % sqf)
    require(sqf == [469, 781, 1093, 1111, 1785, 1801, 2869], 'squarefree v')


# ------------------------------------------------------------------------------------------------------------ [2]
def step2_multipliers():
    say('[2] classical multipliers (second multiplier theorem: n1 | n, gcd(n1,v) = 1, n1 > lam, t in the intersection of <p>)')
    res = {}
    for v, k, lam in CASES:
        rows, G = classical_multipliers(v, k, lam)
        orbs, _ = orbits_of(G, v)
        res[v] = (rows, G, orbs)
        big = [r[0] for r in rows if r[1]]
        say('  (%d,%d,%d): n1 > lam usable: %s; group of order %d, orbits on Z_v by size %s'
            % (v, k, lam, big or 'none', len(G), sizes_of(orbs)))
    G = res[1801][1]
    require(len(G) == 25 and 197 in G and sizes_of(res[1801][2]) == [(1, 1), (25, 72)], '1801: <197> of order 25, 72 cosets')
    G = res[1093][1]
    require(len(G) == 13 and 11 in G and sizes_of(res[1093][2]) == [(1, 1), (13, 84)], '1093: <11> of order 13, 84 cosets')
    G = res[639][1]
    require(len(G) == 7 and 37 in G, '639: 37 is a multiplier of order 7')
    require(len(res[1111][1]) == 5 and len(res[1111][2]) == 231, '1111: classical group of order 5, 231 orbits')
    for v in (781, 469, 1785, 1925, 2160):
        require(len(res[v][1]) == 1, '%d: no classical multiplier' % v)
    A55 = set(subgroup(5, 2869)) & set(subgroup(11, 2869))
    say('  (2869,240,20): |<5>| = %d, |<11>| = %d, |<5> meet <11>| = %d (n1 = 55 > 20)'
        % (order(5, 2869), order(11, 2869), len(A55)))
    require(len(A55) == 25, '2869: <5> meet <11> has order 25')
    say('  not classical, used below: 31 for (1111,186,31) and 29 for (469,208,92)')


# ------------------------------------------------------------------------------------------------------------ [3]
def step3_ideals():
    say('[3] ideals I of Z[zeta_w] with I conj(I) = (n), per prime p | n: p^e, f, g, self-conjugate or pairs, number of ideals')
    jobs = [(1785, 51, 196), (1925, 5, 225), (1925, 7, 225), (1925, 11, 225), (1925, 77, 225), (1925, 385, 225),
            (639, 213, 148), (2160, 108, 225), (2160, 270, 225),
            (469, 7, 16), (469, 67, 16), (469, 469, 16), (781, 781, 37 ** 2), (1111, 11, 25), (1111, 101, 25),
            (1111, 1111, 25), (1111, 1111, 31 ** 2)]
    totals = {}
    for v, w, n in jobs:
        rows, total = ideal_patterns(w, n)
        totals[(v, w, n)] = total
        desc = '; '.join('%d^%d: f=%d g=%d %s -> %d' % (p, e, f, g, 'self-conj' if sc else '%d pair%s' % (g // 2, '' if g == 2 else 's'), c)
                         for p, e, a, f, g, sc, c in rows)
        say('  v=%d, w=%d, n=%d: %s; ideals: %d' % (v, w, n, desc, total))
    say('  consistency with the records quoted in the paper:')
    for key, want in [((469, 7, 16), 5), ((469, 67, 16), 1), ((469, 469, 16), 125), ((781, 781, 37 ** 2), 59049),
                      ((1111, 11, 25), 3), ((1111, 1111, 25), 3 ** 20), ((1111, 1111, 31 ** 2), 3 ** 20),
                      ((2160, 270, 225), 1)]:
        require(totals[key] == want, 'ideal count %s = %d' % (key, want))
    say('  ok: 5 and 1 and 125 (469), 3^10 = 59049 (781), 3 and 3^20 (1111), 1 at (2160, 270)')


# ------------------------------------------------------------------------------------------------------------ [4]
def step4_1925():
    say('[4] (1925,260,35): the images at C_5, C_7, C_11 from explicit generators of the ideals')
    v, k, lam = 1925, 260, 35
    n = k - lam
    qr = {x * x % 11 for x in range(1, 11)}
    eta0 = [1 if j in qr else 0 for j in range(11)]
    pi3 = [eta0[j] + (1 if j == 0 else 0) for j in range(11)]        # (1 + sqrt(-11))/2, norm 3
    pi5 = [eta0[j] + (2 if j == 0 else 0) for j in range(11)]        # (3 + sqrt(-11))/2, norm 5
    require(znorm_eq(pi3, 3) and znorm_eq(pi5, 5), 'pi3, pi5 have norms 3 and 5')
    gens = {5: [[15, 0, 0, 0, 0]], 7: [[15] + [0] * 6]}
    g11 = []
    for e1 in range(3):
        for e2 in range(3):
            x = [1] + [0] * 10
            for fac, mult in [(pi3, e1), (zconj(pi3), 2 - e1), (pi5, e2), (zconj(pi5), 2 - e2)]:
                for _ in range(mult):
                    x = zmul(x, fac)
            require(znorm_eq(x, n), 'generator of norm 225')
            g11.append(x)
    gens[11] = g11
    expect = {5: 2, 7: 1, 11: 9}
    for p in (5, 7, 11):
        rows, total = ideal_patterns(p, n)
        # distinct generators up to +- zeta^a: one for each ideal
        gcl = set()
        for x in gens[p]:
            gcl.add(min(tuple(t - y[0] for t in y) for y in
                        ([sgn * x[(j - a) % p] for j in range(p)] for sgn in (1, -1) for a in range(p))))
        imgs = set()
        for x in gens[p]:
            for sgn in (1, -1):
                y = [sgn * t for t in x]
                S = sum(y)
                if (k - S) % p:
                    continue
                b = [t + (k - S) // p for t in y]
                if min(b) >= 0 and max(b) <= v // p:
                    require(is_image(b, v, k, lam), 'image from the definition')
                    imgs.add(canon(b))
        say('  C_%d: %d ideals, %d generators distinct up to +-zeta^a; %d images up to translation:'
            % (p, total, len(gcl), len(imgs)))
        for b in sorted(imgs):
            say('    ' + ' '.join(map(str, b)))
        require(total == len(gcl), 'every ideal at C_%d has a generator in the list' % p)
        require(len(imgs) == expect[p], 'images of (1925,260,35) at C_%d: %d' % (p, expect[p]))
    say('  completeness uses: Q(zeta_p) has class number 1 for p = 5, 7, 11, and Kronecker (a unit with all conjugates of'
        ' absolute value 1 is a root of unity); b_j = (k + trace(x zeta^-j))/p')


# ------------------------------------------------------------------------------------------------------------ [5]
def step5_2869():
    say('[5] (2869,240,20): hand proof, every finite step')
    v, k, lam = 2869, 240, 20
    n = k - lam
    require(v == 19 * 151 and n == 4 * 5 * 11 and gcd(55, v) == 1 and 55 > lam and n % 55 == 0, 'n1 = 55 | n, n1 > lam')
    A5, A11 = set(subgroup(5, v)), set(subgroup(11, v))
    t = 20
    say('  |<5>| = %d, |<11>| = %d, |<5> meet <11>| = %d; t = 20 = 5^171 = 11^33 mod %d: %s'
        % (len(A5), len(A11), len(A5 & A11), v, pow(5, 171, v) == 20 and pow(11, 33, v) == 20))
    require(t in A5 and t in A11 and pow(5, 171, v) == t and pow(11, 33, v) == t, 't = 20 lies in <5> and <11>')
    say('  order of t mod 2869: %d; t mod 19 = %d; order of t mod 151: %d' % (order(t, v), t % 19, order(t, 151)))
    require(order(t, v) == 25 and t % 19 == 1 and order(t, 151) == 25, 'order of t')
    orbs, _ = orbits_of([pow(t, i, v) for i in range(25)], v)
    fixed = [o[0] for o in orbs if len(o) == 1]
    inside = all(len({x % 19 for x in o}) == 1 for o in orbs)
    say('  orbits of x -> 20x: %s; the fixed points are the multiples of 151: %s, one in each of the 19 fibres of Z_2869 -> Z_19:'
        ' %s; every orbit lies in one fibre: %s'
        % (sizes_of(orbs), all(x % 151 == 0 for x in fixed) and len(fixed) == 19,
           sorted(x % 19 for x in fixed) == list(range(19)), inside))
    require(sizes_of(orbs) == [(1, 19), (25, 114)] and inside and sorted(x % 19 for x in fixed) == list(range(19)),
            'orbit structure of 20')
    # D is a union of orbits.  Fibre sizes b_j = r_j + 25 m_j with r_j = [the fixed point of fibre j is in D], m_j >= 0.
    # sum b = 240 forces f = sum r = 15 and sum m = 9.  Minimise sum b_j^2 over all such (r, m): dynamic programming.
    INF = 10 ** 9
    best = {(0, 0, 0): 0}          # (fibres done, ones used, m used) -> minimal sum of squares
    for j in range(19):
        nxt = {}
        for (jj, f, mm), c in best.items():
            for r in (0, 1):
                for m in range(0, 10 - mm):
                    key = (jj + 1, f + r, mm + m)
                    if key[1] <= 19 and key[2] <= 9:
                        cost = c + (r + 25 * m) ** 2
                        if nxt.get(key, INF) > cost:
                            nxt[key] = cost
        best = nxt
    feasible = {(f, mm): c for (jj, f, mm), c in best.items() if f + 25 * mm == k}
    need = k + lam * (151 - 1)
    mn = min(feasible.values())
    say('  sum b_j = 240 = f + 25 m with f <= 19: (f, m) = %s; the minimum of sum b_j^2 over all b is %d; the identity gives '
        'sum b_j^2 = k + lam (151 - 1) = %d' % (sorted(feasible), mn, need))
    require(sorted(feasible) == [(15, 9)] and mn == 5890 and need == 3240 and mn > need, '2869 counting contradiction')
    say('  the multiples of 25 alone give 9 * 625 = 5625 > 3240 as in the paper; the true minimum is 5890')


# ------------------------------------------------------------------------------------------------------------ [6]
def step6_469():
    say('[6] (469,208,92): hand proof, finite steps')
    v, k, lam = 469, 208, 92
    n = k - lam
    require(v == 7 * 67 and n == 4 * 29 and gcd(4, v) == 1, 'v, n, gcd(m, v) with m = 4')
    say('  ord_7(2) = %d, ord_67(2) = %d = phi(67) = %d, ord_469(2) = %d; ord_7(29) = %d, ord_67(29) = %d, ord_469(29) = %d'
        % (order(2, 7), order(2, 67), phi(67), order(2, 469), order(29, 7), order(29, 67), order(29, 469)))
    require(order(2, 7) == 3 and order(2, 67) == 66 and order(29, 7) == 1 and order(29, 67) == 3, 'orders')
    A116 = set(subgroup(2, v)) & set(subgroup(29, v))
    say('  29 is not a classical multiplier: <2> meet <29> mod 469 has order %d, 29 in <2>: %s' % (len(A116), 29 in set(subgroup(2, v))))
    require(len(A116) == 1, '<2> meet <29> trivial')
    # slice sizes over Z_7 (67 slices); sum b = 208, sum b^2 = k + lam (7 - 1) = n + lam 7
    s2 = k + lam * 6
    require(s2 == n + lam * 7 == 760, 'sum of squares 760')
    sols = []
    for c6 in range(0, 68):
        for c4 in range(0, 68 - c6):
            for c2 in range(0, 68 - c6 - c4):
                c0 = 67 - c2 - c4 - c6
                if 2 * c2 + 4 * c4 + 6 * c6 == 208 and 4 * c2 + 16 * c4 + 36 * c6 == 760:
                    sols.append((c0, c2, c4, c6))
    want = [(6 - t, 18 + 3 * t, 43 - 3 * t, t) for t in range(7)]
    say('  67 even sizes in {0,2,4,6} with the two sums: %d solutions (c0,c2,c4,c6) = (6-t, 18+3t, 43-3t, t), t = 0..6: %s'
        % (len(sols), sorted(sols) == sorted(want)))
    require(sorted(sols) == sorted(want), 'slice size counts')
    say('  so there are at least 18 slices of size 2 and, for t <= 5, an empty slice (6 - t >= 1), for t = 6 a slice of size 6')
    # Z[zeta_7]
    p = 7
    pi = [0, 1, 1, 0, 1, 0, 0]                       # zeta + zeta^2 + zeta^4 = (-1 + sqrt(-7))/2
    require(znorm_eq(pi, 2), 'pi conj(pi) = 2')
    Npi = abs(znorm(pi))
    say('  pi = zeta + zeta^2 + zeta^4: pi conj(pi) = 2, |N(pi)| = %d, so |N(pi^2)| = %d' % (Npi, Npi ** 2))
    require(Npi == 8, 'norm of pi')
    e = lambda E: [1 if j in E else 0 for j in range(7)]
    n2, n3 = set(), set()
    for a in range(7):
        for b in range(a + 1, 7):
            n2.add(abs(znorm(e({a, b}))))
            for j in range(7):
                v3 = [0] * 7
                v3[a] += 1
                v3[b] += 1
                v3[j] += 1
                n3.add(abs(znorm(v3)))
    say('  norms of zeta^a + zeta^b (slice of size 2 against an empty slice): %s; of zeta^a + zeta^b + zeta^j (against a slice '
        'of size 6, whose sum is -zeta^j): %s; 64 divides none: %s' % (sorted(n2), sorted(n3), all(x % 64 for x in n2 | n3)))
    require(n2 == {1} and n3 == {1, 8, 43} and all(x % 64 for x in n2 | n3), 'norms 1, 8, 43')
    # modulo 2: subsets of Z_7 with equal images modulo 2 are equal or complementary
    subsets = [frozenset(j for j in range(7) if m >> j & 1) for m in range(128)]
    bad = 0
    for E in subsets:
        for F in subsets:
            d = [e(E)[j] - e(F)[j] for j in range(7)]
            if ones_mod(d, 2) != (E == F or E == frozenset(range(7)) - F):
                bad += 1
    say('  e(E) = e(F) mod 2 in Z[zeta_7] iff E = F or E is the complement of F (all 128 x 128 pairs): %s' % (bad == 0))
    require(bad == 0, 'congruence modulo 2')
    say('  all sizes are even and a complement has odd size, so equal modulo 2 means equal; b would be constant, but 67 does '
        'not divide 208: 208 mod 67 = %d' % (208 % 67))
    require(208 % 67 != 0, '67 does not divide 208')
    # lists in the data folder
    L67, L7 = read_lists('images_469_C67.txt'), read_lists('images_469_C7.txt')
    ok67 = all(len(b) == 67 and is_image(b, v, k, lam) for b in L67)
    ok7 = all(len(b) == 7 and is_image(b, v, k, lam) for b in L7)
    dist = {tuple(sorted((x, b.count(x)) for x in set(b))) for b in L67}
    say('  data: %d images at C_67 and %d at C_7, each checked against the definition: %s and %s; distinct up to translation: '
        '%d and %d; slice sizes of the C_67 images: %s' % (len(L67), len(L7), ok67, ok7,
                                                         len({canon(b) for b in L67}), len({canon(b) for b in L7}), sorted(dist)))
    require(ok67 and ok7 and len(L67) == 22 and len(L7) == 24 and len({canon(b) for b in L67}) == 22
            and len({canon(b) for b in L7}) == 24, '469 image lists')
    require(dist == {((0, 6), (2, 18), (4, 43))}, 'C_67 images have the slice sizes t = 0')


# ------------------------------------------------------------------------------------------------------------ [7]
def step7_781():
    say('[7] (781,300,115): arithmetic of the argument, the norm bound, the images at C_71')
    v, k, lam = 781, 300, 115
    n = k - lam
    require(v == 11 * 71 and n == 5 * 37 and gcd(37, v) == 1 and gcd(5, v) == 1, 'v, n')
    say('  ord_781(5) = %d, ord_11(5) = %d, ord_71(5) = %d, ord_781(37) = %d, ord_71(37) = %d; entries of F\' are >= -lam/n1 = '
        '-%d' % (order(5, v), order(5, 11), order(5, 71), order(37, v), order(37, 71), lam // 5))
    require(order(5, v) == 5 and order(37, 71) == 7 and order(37, v) == 35 and lam // 5 == 23, 'orders at 781')
    require(set(subgroup(5, v)) & set(subgroup(37, v)) == {1}, '<5> meet <37> trivial: no classical multiplier')
    # top-level argument: a 0/1 vector d on Z_71 with s ones has sum over the 70 non-trivial characters of |d(chi)|^2 equal
    # to 71 s - s^2 (Parseval); by AM-GM |N(d(zeta))| <= ((71 s - s^2)/70)^35.  Compare with the index 37^35 of the ideal.
    best = max(71 * s - s * s for s in range(72))
    say('  max over s of 71 s - s^2 = %d (s = %s), so |N(d(zeta))| <= (%d/70)^35 = 18^35 < 37^35; log_37(18^35) = %.2f '
        '(the index 37^35 or 37^70 of the ideal is a computed input, not recomputed here)'
        % (best, [s for s in range(72) if 71 * s - s * s == best], best, 35 * math.log(18) / math.log(37)))
    require(best == 1260 and 1260 // 70 == 18 and 1260 % 70 == 0 and 18 < 37, 'norm bound')
    say('  d(zeta) = 0 forces d constant (the kernel of Z^71 -> Z[zeta_71] is Z (1,...,1)); then |D| = 71 j, but 300 mod 71 = %d'
        % (300 % 71))
    require(300 % 71 != 0, '71 does not divide 300')
    L = read_lists('images_781_C71.txt')
    okL = all(len(b) == 71 and is_image(b, v, k, lam) for b in L)
    cl = {canon(b) for b in L}
    u0 = next(iter(cl))
    one_class = {canon(act(u0, u)) for u in range(1, 71)} == cl
    fixed = {t: all(canon(act(b, t)) == canon(b) for b in L) for t in (5, 37)}
    say('  data: %d images at C_71 against the definition: %s; distinct up to translation: %d; entries %s; one class under the 70 '
        'units: %s; each fixed by j -> 37j up to translation: %s, by j -> 5j: %s'
        % (len(L), okL, len(cl), sorted({x for b in L for x in b}), one_class, fixed[37], fixed[5]))
    require(okL and len(L) == 10 and len(cl) == 10 and one_class and fixed[37] and not fixed[5], '781 image list')


# ------------------------------------------------------------------------------------------------------------ [8]
class Orbits:
    """difference counts of unions of orbits of a group of multipliers"""

    def __init__(self, v, group):
        self.v = v
        self.orbs, self.cls = orbits_of(group, v)
        self.no = no = len(self.orbs)
        self.sizes = [len(o) for o in self.orbs]
        self.zero = self.cls[0]
        R = [[None] * no for _ in range(no)]
        for i in range(no):
            for j in range(no):
                cnt = [0] * no
                for x in self.orbs[i]:
                    for y in self.orbs[j]:
                        d = (x - y) % v
                        if d:
                            cnt[self.cls[d]] += 1
                R[i][j] = [cnt[m] // self.sizes[m] if m != self.zero else 0 for m in range(no)]
        self.R = R
        self.D = [R[i][i] for i in range(no)]
        self.P = [[[a + b for a, b in zip(R[i][j], R[j][i])] for j in range(no)] for i in range(no)]

    def add(self, vec, i, chosen):
        r = [x + y for x, y in zip(vec, self.D[i])]
        P = self.P[i]
        for j in chosen:
            r = [x + y for x, y in zip(r, P[j])]
        return r

    def search(self, k, lam, must=()):
        """all unions of orbits, with the orbits of `must` included, of size k in which every non-zero difference occurs
        lam times.  Counts are cut at lam; returns (solutions, nodes)."""
        order_ = sorted((i for i in range(self.no) if i not in must), key=lambda i: -self.sizes[i])
        reach = [set() for _ in range(len(order_) + 1)]
        reach[len(order_)] = {0}
        for pos in range(len(order_) - 1, -1, -1):
            s = self.sizes[order_[pos]]
            reach[pos] = reach[pos + 1] | {x + s for x in reach[pos + 1]}
        vec, chosen, rem = [0] * self.no, [], k
        for i in must:
            vec = self.add(vec, i, chosen)
            chosen.append(i)
            rem -= self.sizes[i]
        sols, nodes = [], [0]
        zero, no = self.zero, self.no

        def dfs(pos, vec, chosen, rem):
            nodes[0] += 1
            if rem == 0:
                if all(vec[m] == lam for m in range(no) if m != zero):
                    sols.append(tuple(sorted(chosen)))
                return
            if pos == len(order_) or rem not in reach[pos]:
                return
            i = order_[pos]
            if self.sizes[i] <= rem:
                nv = self.add(vec, i, chosen)
                if max(nv[m] for m in range(no) if m != zero) <= lam:
                    dfs(pos + 1, nv, chosen + [i], rem - self.sizes[i])
            dfs(pos + 1, vec, chosen, rem)

        dfs(0, vec, chosen, rem)
        return sols, nodes[0]


def is_difference_set(D, v, lam):
    cnt = [0] * v
    D = list(D)
    for x in D:
        for y in D:
            cnt[(x - y) % v] += 1
    return all(cnt[d] == lam for d in range(1, v))


def brute_unions(v, k, lam, t):
    """definition only: every union of orbits of x -> tx with k elements that is a difference set"""
    orbs, _ = orbits_of(subgroup(t, v), v)
    out = []
    for mask in range(1 << len(orbs)):
        D = [x for i, o in enumerate(orbs) if mask >> i & 1 for x in o]
        if len(D) == k and is_difference_set(D, v, lam):
            out.append(tuple(i for i in range(len(orbs)) if mask >> i & 1))
    return out


def step8_1111(skip):
    say('[8] (1111,186,31): the multiplier 31 and the unions of its orbits')
    v, k, lam = 1111, 186, 31
    n = k - lam
    require(v == 11 * 101 and n == 5 * 31 and gcd(5, v) == 1 and gcd(31, v) == 1, 'v, n')
    say('  ord_1111(31) = %d, ord_11(31) = %d, ord_101(31) = %d; ord_1111(5) = %d; n1 = 31 <= lam = 31 (not classical), '
        'm = 5, gcd(m, v) = 1, entries of F\' >= -lam/n1 = -%d' % (order(31, v), order(31, 11), order(31, 101),
                                                                 order(5, v), lam // 31))
    require(order(31, v) == 25 and gcd(5, v) == 1, 'order of 31')
    # integer F' on C_11 with F' F'^* = 25, sum 5, entries >= -1: the classification used in the paper
    sols = set()

    def rec(pref, s, q):
        j = len(pref)
        if j == 11:
            if s == 5 and q == 25:
                F = tuple(pref)
                A = autocorr(F)
                if all(A[t] == 0 for t in range(1, 11)):
                    sols.add(canon(F))
            return
        for x in range(-1, 6):
            if q + x * x <= 25:
                rec(pref + [x], s + x, q + x * x)

    rec([], 0, 0)
    QR = {x * x % 11 for x in range(1, 11)}
    q2n = tuple(2 if j in QR else (-1 if j else 0) for j in range(11))       # 2Q - N (the 0 entry is 0)
    n2q = tuple(2 if (j and j not in QR) else (-1 if j in QR else 0) for j in range(11))
    five = tuple([5] + [0] * 10)
    say('  integer F on C_11 with F F* = 25, sum 5, entries >= -1: %d up to translation: 5g, 2Q-N, 2N-Q: %s'
        % (len(sols), sols == {canon(five), canon(q2n), canon(n2q)}))
    require(sols == {canon(five), canon(q2n), canon(n2q)}, 'F on C_11')
    # 31 is a square mod 11, so it fixes Q and N: the product of the conjugates of 2Q-N under <31> is its 25th power.  The
    # character value of 2Q - N is (-1 + 3 sqrt(-11))/2 = pi^2, pi = (3 + sqrt(-11))/2; pi^2/5 = pi/conj(pi) has infinite order:
    require(pow(31, 5, 11) == 1 and 31 % 11 in QR, '31 is a square mod 11')
    num, ok = (1, 0), True          # numerators of ((-1 + 3 s)/10)^j, s^2 = -11
    for j in range(1, 51):
        a0, b0 = num
        num = (-a0 - 33 * b0, 3 * a0 - b0)
        if num[1] == 0 and abs(num[0]) == 10 ** j:
            ok = False              # +-1: a root of unity
    say('  F = 2Q-N has character value pi^2 with pi/conj(pi) = (-1 + 3 sqrt(-11))/10 of infinite order (no power up to 50 is +-1):'
        ' %s, so the product over the orbit of 31 is not 5^25 g' % ok)
    require(ok, 'pi/conj(pi) is not a root of unity')
    # orbits of 31
    t = 31
    G = subgroup(t, v)
    O = Orbits(v, G)
    sz = sizes_of(O.orbs)
    units = [i for i, o in enumerate(O.orbs) if gcd(o[0], v) == 1]
    nonunit_big = [i for i, o in enumerate(O.orbs) if len(o) == 25 and gcd(o[0], v) != 1]
    say('  orbits of <31> on Z_1111 by size: %s; 186 = 25 a + 5 b + c: %s; orbits of units %d, big orbits that are not units %d'
        % (sz, [(a, b, c) for a in range(45) for b in range(3) for c in range(2) if 25 * a + 5 * b + c == 186], len(units),
           len(nonunit_big)))
    require(sz == [(1, 1), (5, 2), (25, 44)] and len(units) == 40 and len(nonunit_big) == 4, 'orbit structure of 31')
    # controls for the enumerator: planted sets with their multipliers, against the definition
    ctl = [(7, 3, 1, 2), (13, 4, 1, 3), (21, 5, 1, 2), (31, 15, 7, 2), (73, 9, 1, 2)]
    for cv, ck, cl, ct in ctl:
        Oc = Orbits(cv, subgroup(ct, cv))
        got, _ = Oc.search(ck, cl)
        ref = brute_unions(cv, ck, cl, ct)
        say('  control (%d,%d,%d), multiplier %d: %d unions of orbits found by the enumerator, %d by the definition' %
            (cv, ck, cl, ct, len(got), len(ref)))
        require(sorted(got) == sorted(ref) and len(ref) > 0, 'enumerator control %s' % ((cv, ck, cl),))
    # the normalisation used below (one orbit forced into D) against the definition
    Oc = Orbits(73, subgroup(2, 73))
    got, _ = Oc.search(9, 1, must=[Oc.cls[1]])
    ref = [r for r in brute_unions(73, 9, 1, 2) if Oc.cls[1] in r]
    say('  control (73,9,1), orbit of 1 forced: %d unions found by the enumerator, %d by the definition' % (len(got), len(ref)))
    require(sorted(got) == sorted(ref) and len(ref) > 0, 'enumerator control with a forced orbit')
    # a negative control: (21,5,1) with the wrong lambda
    got, _ = Orbits(21, subgroup(2, 21)).search(5, 2)
    require(got == [], 'enumerator negative control')
    if skip:
        say('  enumeration for 1111 skipped (--skip-search)')
        return
    # D is a union of orbits of 31 (a translate is fixed by 31: McFarland-Rice).  D has 186 > 11 elements, so it contains
    # 7 big orbits, at most 4 of them non-units, so after multiplication by a unit it contains the orbit of 1.
    must = [O.cls[1]]
    t0 = time.time()
    sols, nodes = O.search(k, lam, must=must)
    say('  unions of orbits of 31 with 186 elements, orbit of 1 included, in which every non-zero difference occurs 31 times: %d'
        % len(sols))
    say('  (7 big orbits, both orbits of size 5 and the point 0 are forced by the size count; %.0f s)' % (time.time() - t0))
    require(len(sols) == 0, 'no union of orbits of 31 is a (1111,186,31) difference set')


# ------------------------------------------------------------------------------------------------------------ [9]
def step9_orbit_structures():
    say('[9] (1801,225,28), (1093,169,26), (639,232,84): orbit structures of the multipliers (the enumerations are not run here)')
    require(all(1801 % p for p in range(2, 43)), '1801 is prime')
    v = 1801
    G = subgroup(197, v)
    say('  1801 is prime; n = 197 is prime > lam = 28; ord(197) = %d; 225 = 25 * 9 and 225 mod 25 = 0, so 0 is not in D and D is '
        'a union of 9 of the %d cosets of <197>: C(72,9) = %d' % (len(G), (v - 1) // len(G), comb(72, 9)))
    require(len(G) == 25 and 225 % 25 == 0, '1801 orbit sizes')
    v = 1093
    require(all(1093 % p for p in range(2, 34)), '1093 is prime')
    say('  1093 is prime; n = 143 = 11 * 13 > lam = 26; ord(11) = %d, ord(13) = %d, 11 in <13>: %s; 169 = 13 * 13, so D is a '
        'union of 13 of the %d cosets of <11>: C(84,13) = %d'
        % (order(11, v), order(13, v), 11 in set(subgroup(13, v)), (v - 1) // 13, comb(84, 13)))
    require(order(11, v) == 13 and order(13, v) == 39 and 11 in set(subgroup(13, v)) and 169 == 13 * 13, '1093')
    v = 639
    G = subgroup(37, v)
    orbs, _ = orbits_of(G, v)
    say('  639 = 9 * 71, n = 148 = 4 * 37, n1 = 148 > lam = 84, 37 in <2> meet <37>: %s, ord_639(37) = %d; orbits %s; 232 = 7 a + c with '
        'c fixed points (c <= 9): %s'
        % (37 in set(subgroup(2, v)), len(G), sizes_of(orbs), [(a, 232 - 7 * a) for a in range(34) if 0 <= 232 - 7 * a <= 9]))
    require(37 in set(subgroup(2, v)) and len(G) == 7, '639')
    say('  2160 = 2^4 3^3 5, n = 225: gcd(n1, 2160) = 1 only for n1 = 1, so no multiplier theorem applies; the quotients 108 and 270 '
        'are the ones of the paper; entries of an image lie in [0, %d] and [0, %d]' % (2160 // 108, 2160 // 270))


def step10_scope():
    say('[10] what this run does not reproduce')
    for line in [
        'the exclusions at a quotient: (1785,224,28) at C_51, (1925,260,35) at C_385, (639,232,84) at C_213, (2160,255,30) at '
        'C_108 and C_270 (solutions of x conj(x) = n in the cyclotomic rings, class groups, gluing);',
        'the enumerations of unions of orbits for (1801,225,28) and (1093,169,26), and for (639,232,84) with its multiplier;',
        'Lemma 1 at conductor 469, the lemma on x conj(x) = 25 in Z[zeta_1111] (a field of degree 40), the list of 53 elements '
        'F\' for (781,300,115) and the indices of the ideals in the top-level argument for (781,300,115);',
        'the multiplier theorems, the fixed translate (McFarland-Rice), Kronecker\'s theorem, class numbers 1 of Q(zeta_p), p <= 11.',
    ]:
        say('  - ' + line)


def main():
    t0 = time.time()
    skip = '--skip-search' in sys.argv
    say('Checker: ten cyclic difference sets.  Python %s' % sys.version.split()[0])
    step0_hashes()
    step1_parameters()
    step2_multipliers()
    step3_ideals()
    step4_1925()
    step5_2869()
    step6_469()
    step7_781()
    step8_1111(skip)
    step9_orbit_structures()
    step10_scope()
    say('total %.1f s, %s' % (time.time() - t0, 'ALL CHECKS PASSED' if not FAIL else '%d FAILURES: %s' % (len(FAIL), FAIL)))
    sys.exit(1 if FAIL else 0)


if __name__ == '__main__':
    main()

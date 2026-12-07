for q, d in [(3, 6), (2, 8), (11, 4), (13, 4)]:
    m, k, lam = [(q ** (d - i) - 1) // (q - 1) for i in (0, 1, 2)]
    assert k * (k - 1) == lam * (m - 1)
    primes = [p for p in range(2, lam + 1) if lam % p == 0 and all(p % r for r in range(2, p))]
    print((m, k, lam), "Singer, PG(%d,%d); primes dividing %d:" % (d - 1, q, lam), primes)
m, n, k = 2380, 7, 183
print("49 | mn:", m * n % 49 == 0, "; 49 | m:", m % 49 == 0, "; 3^21 mod 49 =", pow(3, 21, 49), "; 3 | 183:", k % 3 == 0, "; 9 | 183:", k % 9 == 0)
order = lambda a, q: next(t for t in range(1, q) if pow(a, t, q) == 1)
print("Theorem 5, q = 7: 7 mod 4 =", 7 % 4, "; 183 = 3 * 61:", k == 3 * 61, "; orders mod 7 of 3 and 61:", order(3, 7), order(61, 7), "; solutions of x^2 + 7y^2 = 732:", [(x, y) for x in range(28) for y in range(11) if x * x + 7 * y * y == 732])

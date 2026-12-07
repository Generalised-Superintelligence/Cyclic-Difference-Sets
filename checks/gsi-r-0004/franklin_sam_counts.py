rows = lambda f: [tuple(map(int, l.split())) for l in open(f)]
reps, S = rows('data/L31_orbit_reps.txt'), rows('data/S31.txt')
const = lambda c, m: len({x % m for x in c}) == 1
print(sum(const(c, 2) for c in reps), len(reps))
print(sum(const([x - 5 for x in b], 2) for b in S), sum(const([x - 5 for x in b], 10) for b in S), len(S))

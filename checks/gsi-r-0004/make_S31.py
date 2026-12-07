import hashlib
reps = [tuple(map(int, l.split())) for l in open('data/L31_orbit_reps.txt')]
full = set()
for c in reps:
    for k in range(31):
        s = c[k:] + c[:k]
        full.add(s)
        full.add(tuple(-x for x in s))
S = sorted(tuple(5 + y for y in c) for c in full if sum(c) == -10)
S = [b for b in S if min(b) >= 0 and max(b) <= 15]
with open('data/S31.txt', 'w') as f:
    f.write(''.join(' '.join(map(str, b)) + '\n' for b in S))
print(len(reps), len(full), len(S), hashlib.sha256(open('data/S31.txt', 'rb').read()).hexdigest())

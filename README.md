# Cyclic difference sets

Checkers and data for three GSI papers on cyclic difference sets and cyclic relative difference
sets. [GSI-R-0020](https://generalised.si/research/open-cyclic-difference-sets): no cyclic
difference set exists for ten parameter sets with k ≤ 300 listed open in the La Jolla repository,
from (469, 208, 92) to (2869, 240, 20).
[GSI-R-0004](https://generalised.si/research/cyclic-difference-set-465): no cyclic (465, 145, 45)
difference set exists, and so none exists in any abelian group of order 465.
[GSI-R-0012](https://generalised.si/research/singer-relative-difference-sets): no cyclic relative
difference set with nontrivial kernel lifts a cyclic (364, 121, 40), (255, 127, 63), (1464, 133, 12)
or (2380, 183, 14) difference set.

A (v, k, λ) difference set in ℤ/v is a k-subset D in which every non-zero residue is a difference
d₁ − d₂ of elements of D in exactly λ ways; n = k − λ is its order. The ten parameter sets of
GSI-R-0020 are (v, k, λ) = (469, 208, 92), (639, 232, 84), (781, 300, 115), (1093, 169, 26),
(1111, 186, 31), (1785, 224, 28), (1801, 225, 28), (1925, 260, 35), (2160, 255, 30) and
(2869, 240, 20). For v = 469, 781, 1093, 1111, 1785, 1801 and 2869, which are squarefree, ℤ/v is the
only abelian group of order v, so none exists in any abelian group; for the other three nothing is
claimed outside ℤ/v. GSI-R-0004 also re-derives, as a correction to a table and not as a new
result, the non-existence of cyclic (1561, 105, 7), (2185, 105, 5) and (1111, 111, 11) difference
sets, which Vera López and García Sánchez state in 1997 and the La Jolla repository lists as open.
A cyclic (m, n, k, λ) relative difference set is a k-subset R of ℤ/mn whose non-zero differences
cover each element outside the kernel N, of order n, exactly λ times and no element of N; it lifts
its reduction modulo m, an (m, k, nλ) difference set. GSI's discovery engine found these results.

| Path | What it checks | Command | Time |
|---|---|---|---|
| `checks/gsi-r-0020/check.py` | the parameters and classical tests of the ten cases, multiplier groups and orbits, ideal counts, the images of (1925, 260, 35) at ℤ/5, ℤ/7 and ℤ/11, the finite steps of the hand proofs for (2869, 240, 20) and (469, 208, 92), the three lists in `data/`, and the unions of orbits for (1111, 186, 31), with controls | `python3 check.py` | 37 s |
| `checks/gsi-r-0020/check.py` | the same without the one enumeration | `python3 check.py --skip-search` | 4.4 s |
| `checks/gsi-r-0004/make_S31.py` | rebuilds `data/S31.txt`, the 21,328 candidates, from the 729 representatives; prints `729 45198 21328` and the digest listed in `SHA256SUMS` | `python3 make_S31.py` | 0.2 s |
| `checks/gsi-r-0004/check.py` | the hypotheses of Theorem B, the solutions of x·conj(x) = 100 in ℤ[ζ₅] and ℤ[ζ₃₁], the completeness certificate, the candidates and the test, with controls | `python3 check.py` | 3.5 s |
| `checks/gsi-r-0004/franklin_sam_counts.py` | the counts used against the argument of Franklin and Sam: 81 of 729; 2480 and 0 of 21,328 | `python3 franklin_sam_counts.py` | 0.1 s |
| `checks/gsi-r-0004/ds3/ds1561.py` | (1561, 105, 7): the argument at level 223 | `python3 ds3/ds1561.py` | under 0.1 s |
| `checks/gsi-r-0004/ds3/ds2185.py` | (2185, 105, 5): the argument at level 23 | `python3 ds3/ds2185.py` | 0.7 s |
| `checks/gsi-r-0004/ds3/ds1111.py` | (1111, 111, 11): the unions of orbits of the multiplier 5 | `python3 ds3/ds1111.py` | 3.7 s |
| `checks/gsi-r-0012/step1.py` | the four Singer parameter sets, the primes dividing λ, and the arithmetic of (2380, 183, 14) with n = 7 | `python3 step1.py` | under 0.1 s |
| `checks/gsi-r-0012/verify_objects.py` | a (364, 2, 243, 81) relative difference set in ℤ/728 and its projection, a (364, 243, 162) difference set; a control, not one of the eight cases | `python3 verify_objects.py` | under 0.1 s |

## The checkers

Run each command in the folder of the file. Both `check.py` files need only the Python 3 standard
library, exit with status 0 if every check passes and verify the digests in `SHA256SUMS`. The
recorded outputs are in `check.out` and `ds3/ds3.out`. `make_S31.py`, `franklin_sam_counts.py` and
`step1.py` are the scripts printed in the papers, saved as files.

`checks/gsi-r-0004/check.py` reads `data/S31.txt`, which is not stored here: run `make_S31.py`
first. `ds3/ds1111.py` and `verify_objects.py` also need NumPy. The times of these two are with
Python 3.11.14 and NumPy 1.26.4; the others are with Python 3.15.0. Times are wall-clock on one
macOS machine.

`checks/gsi-r-0004/aux/lajolla_smallest.py` reads the version 1.3 release archive of the La Jolla
repository (github.com/dmgordo/difference-sets, Zenodo doi:10.5281/zenodo.19740740), which is not
included. Its recorded output is `aux/lajolla_smallest.out`.

## Not covered

- GSI-R-0020: no one outside the lab has reviewed the result. The exclusions at a quotient (ℤ/51,
  ℤ/385, ℤ/213, ℤ/108, ℤ/270) and the enumerations for (1801, 225, 28) and (1093, 169, 26) are not
  reproduced by the files. Lemmas 1 and 2 and the computed steps for (781, 300, 115) are not proved
  by hand; `check.py` counts their ideals only. The second checks for (1785, 224, 28),
  (781, 300, 115) and (1111, 186, 31), and one route of the second check for (639, 232, 84), assume
  GRH, that is, use a class group that is not certified. (1093, 169, 26) rests on one derivation.
  (2160, 255, 30) was claimed by Franklin and Sam in 2006; no priority is asserted for it.
- GSI-R-0004: no one outside the lab has reviewed the result, and no machine-checked proof of the
  full result exists. The structure step rests on Theorem B and Lemma 3.5 of Leung and Schmidt,
  whose hypotheses the checker verifies and whose theorems it does not re-prove. The exhaustive
  enumeration of generators behind the completeness of the list of 45,198 elements is not
  reproduced by the files; completeness rests on the certificate and on h⁺(ℚ(ζ₃₁)) = 1. For the
  three parameter sets of the table correction, the derivations for (1561, 105, 7) and
  (1111, 111, 11) rest on a multiplier theorem, and all three lack review outside the lab.
- GSI-R-0012: six of the eight cases are closed by new computations that rest on the lab's
  programs. Five were not re-derived by a separate verifier, and none of the six can be checked from
  the published files; the files cover (2380, 183, 14) with n = 7 and a control. (364, 121, 40) with
  n = 5 has no human-readable proof. Non-cyclic abelian groups of order mn are not treated.
- The discovery engine that found these results is not published.
- Lean 4 proofs are in preparation.

## Citation

Kishan Kumar, No cyclic difference set exists for ten open parameter sets with k ≤ 300, GSI-R-0020, https://generalised.si/research/open-cyclic-difference-sets, 2026.

Kishan Kumar, Non-existence of a cyclic (465, 145, 45) difference set, GSI-R-0004, https://generalised.si/research/cyclic-difference-set-465, 2026.

Kishan Kumar, Non-existence of cyclic relative difference sets lifting four Singer difference sets, GSI-R-0012, https://generalised.si/research/singer-relative-difference-sets, 2026.

## License

Apache License 2.0.

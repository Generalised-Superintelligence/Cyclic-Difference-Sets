# Cyclic difference sets

Checkers and data for two GSI papers and two notes on cyclic difference sets, cyclic relative
difference sets and the rows of the La Jolla table marked “Open”, and Lean proofs of two cases:
(2869, 240, 20), assuming the Second Multiplier Theorem, and (2380, 183, 14) with n = 7.
[GSI-R-0020](https://generalised.si/research/open-cyclic-difference-sets): no cyclic difference set
exists for ten parameter sets with k ≤ 300 listed open in the La Jolla repository, from
(469, 208, 92) to (2869, 240, 20).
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

[GSI-R-0024](https://generalised.si/research/difference-set-table): of the 30,100 rows (v, k, λ)
that the La Jolla difference set table (commit e936aab) marks “Open” for ℤ/v, 7,720 admit no
difference set, and of its 1,072 “Open” rows for non-cyclic abelian groups with v ≤ 6000, 40
admit none in the group named; 21 more cyclic rows are settled in GSI-R-0004, GSI-R-0019 and
GSI-R-0020. Each of the 7,760 exclusions carries a certificate, a divisor w of the exponent at
which classical theorems (Turyn's congruences, the w-multipliers of Baumert and Gordon, the sums of
the image) leave no image of D in ℤ/w; the checker re-derives each one. `checks/gsi-r-0024/data/`
gives every row; nothing is claimed for the rows marked undecided.

| Path | What it checks | Command | Time |
|---|---|---|---|
| `lean/` | in Lean 4: no cyclic (2869, 240, 20) difference set, assuming the Second Multiplier Theorem; no cyclic (2380, 7, 183, 2) relative difference set, that is (2380, 183, 14) with n = 7 | `lake build` | 5 s |
| `checks/gsi-r-0020/check.py` | the parameters and classical tests of the ten cases, multiplier groups and orbits, ideal counts, the images of (1925, 260, 35) at ℤ/5, ℤ/7 and ℤ/11, the finite steps of the hand proofs for (2869, 240, 20) and (469, 208, 92), the three lists in `data/`, and the unions of orbits for (1111, 186, 31), with controls | `python3 check.py` | 37 s |
| `checks/gsi-r-0020/check.py` | the same without the one enumeration | `python3 check.py --skip-search` | 4.4 s |
| `checks/gsi-r-0004/make_S31.py` | rebuilds `data/S31.txt`, the 21,328 candidates, from the 729 representatives; prints `729 45198 21328` and the digest listed in `SHA256SUMS` | `python3 make_S31.py` | 0.2 s |
| `checks/gsi-r-0004/check.py` | the hypotheses of Theorem B, the solutions of x·conj(x) = 100 in ℤ[ζ₅] and ℤ[ζ₃₁], the completeness certificate, the candidates and the test, with controls | `python3 check.py` | 3.5 s |
| `checks/gsi-r-0004/franklin_sam_counts.py` | the counts used against the argument of Franklin and Sam: 81 of 729; 2480 and 0 of 21,328 | `python3 franklin_sam_counts.py` | 0.1 s |
| `checks/gsi-r-0004/ds3/ds1561.py` | (1561, 105, 7): the argument at level 223 | `python3 ds3/ds1561.py` | under 0.1 s |
| `checks/gsi-r-0004/ds3/ds2185.py` | (2185, 105, 5): the argument at level 23 | `python3 ds3/ds2185.py` | 0.7 s |
| `checks/gsi-r-0004/ds3/ds1111.py` | (1111, 111, 11): the unions of orbits of the multiplier 5 | `python3 ds3/ds1111.py` | 3.7 s |
| `checks/gsi-r-0024/check.py` | the rows of `data/cyclic_open.csv` and `data/abelian_open.csv`, that no row has a Mann certificate, the 7,760 certificates, and controls on 60 Paley, twin-prime and Singer sets built by the script | `python3 check.py` | 30 s |
| `checks/gsi-r-0024/check.py` | the same, and that the rows are exactly the “Open” rows of the table, with the controls on the 165 cyclic sets it lists with v ≤ 5000 | `python3 check.py --table ds.json` | 40 s |
| `checks/gsi-r-0012/step1.py` | the four Singer parameter sets, the primes dividing λ, and the arithmetic of (2380, 183, 14) with n = 7 | `python3 step1.py` | under 0.1 s |
| `checks/gsi-r-0012/verify_objects.py` | a (364, 2, 243, 81) relative difference set in ℤ/728 and its projection, a (364, 243, 162) difference set; a control, not one of the eight cases | `python3 verify_objects.py` | under 0.1 s |

## The Lean proofs

```lean
namespace CyclicDifferenceSets

theorem V2869.no_cyclic_difference_set (hMT : SecondMultiplierTheorem) :
    ¬ ∃ D : Nat → Bool, IsCyclicDifferenceSet 2869 240 20 D

theorem V2869.no_difference_set_of_multiplier {D : Nat → Bool}
    (hD : IsCyclicDifferenceSet 2869 240 20 D) (h20 : IsMultiplier 2869 20 D) : False

theorem RDS2380.no_relative_difference_set :
    ¬ ∃ R : Nat → Bool, IsCyclicRDS 2380 7 183 2 R
```

A subset of ℤ/v is a function `Nat → Bool`. `IsCyclicDifferenceSet` and `IsCyclicRDS` are the
definitions above, stated in [`Basic.lean`](lean/CyclicDifferenceSets/Basic.lean); the kernel of
`IsCyclicRDS m n k λ` is the subgroup of multiples of m. `SecondMultiplierTheorem` states the
Second Multiplier Theorem (Hall 1956, Menon 1960; Result 1.3 of Gordon and Schmidt, A survey of the
multiplier conjecture, Des. Codes Cryptogr. 78 (2016) 221–236) for cyclic groups. It is a
hypothesis, not proved, and the first theorem uses no other published result; the second is the
same proof from the multiplier property alone, without the Second Multiplier Theorem. The third has
no hypothesis. The proofs are described in [`docs/proofs.md`](docs/proofs.md).

| File | Content |
|---|---|
| `Sum.lean` | finite sums of natural numbers and their rearrangements |
| `Basic.lean` | difference sets, relative difference sets, multipliers, the Second Multiplier Theorem |
| `Image.lean` | images in a quotient ℤ/w, their sums and autocorrelations; fixed translates; orbit tables |
| `GroupRing.lean` | the group ring R[ℤ/m]: conjugation, the Frobenius map, reduction modulo p |
| `V2869.lean` | (2869, 240, 20) |
| `RDS2380.lean` | (2380, 7, 183, 2) |

The proofs use core Lean 4.35.0 and nothing else: no Mathlib, no `sorry`, no `native_decide`. The
finite checks are run by the kernel with `decide` or `decide +kernel`. Every main theorem depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`; `lake build` prints the list for each.
`Sum.lean`, `Image.lean` and `GroupRing.lean` follow the Lean proofs in
[Cyclic-Hadamard](https://github.com/Generalised-Superintelligence/Cyclic-Hadamard).

## The checkers

Run each command in the folder of the file. The three `check.py` files need only the Python 3
standard library, exit with status 0 if every check passes and verify the digests in `SHA256SUMS`. The
recorded outputs are in `check.out` and `ds3/ds3.out`. `make_S31.py`, `franklin_sam_counts.py` and
`step1.py` are the scripts printed in GSI-R-0004 and GSI-R-0012, saved as files.

`checks/gsi-r-0004/check.py` reads `data/S31.txt`, which is not stored here: run `make_S31.py`
first. `ds3/ds1111.py` and `verify_objects.py` also need NumPy. The times of these two are with
Python 3.11.14 and NumPy 1.26.4; the others are with Python 3.15.0. Times are wall-clock on one
macOS machine.

`checks/gsi-r-0024/check.py --table` reads `ds.json` of the La Jolla difference set repository,
which is not included: github.com/dmgordo/difference-sets at commit
e936aaba9374a96feb02fb2c1e8e5b68b135c421, SHA-256
94324d16db357e77c1fda82d2ecccaf458373f1350ac163d8aa3b36a53feb062. The recorded output is
`check.out`; the columns of the two data files are described in its docstring.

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
- GSI-R-0024: nothing is claimed for the 22,359 cyclic and 1,032 abelian rows marked undecided.
  No per-row literature search was made, and no priority is claimed for any row.
- Lean 4: only (2869, 240, 20), assuming the Second Multiplier Theorem, and (2380, 183, 14) with
  n = 7 are formalised. The other results of GSI-R-0004, GSI-R-0012 and GSI-R-0020, the Second
  Multiplier Theorem and the reduction of Elliott and Butson to a kernel of prime order are not.
- The discovery engine that found these results is not published.

## Citation

Kishan Kumar, No cyclic difference set exists for ten open parameter sets with k ≤ 300, GSI-R-0020, https://generalised.si/research/open-cyclic-difference-sets, 2026.

Kishan Kumar, Non-existence of a cyclic (465, 145, 45) difference set, GSI-R-0004, https://generalised.si/research/cyclic-difference-set-465, 2026.

Kishan Kumar, Non-existence of cyclic relative difference sets lifting four Singer difference sets, GSI-R-0012, https://generalised.si/research/singer-relative-difference-sets, 2026.

Kishan Kumar, The rows of the La Jolla difference set table marked Open, GSI-R-0024, https://generalised.si/research/difference-set-table, 2026.

## License

Apache License 2.0.

# The Lean proofs

The proofs are in `lean/CyclicDifferenceSets/`. Lean names are in brackets. They use core Lean
4.35.0 and nothing else: no Mathlib, no `sorry`, no `native_decide`. They cover two results:
(2869, 240, 20) of GSI-R-0020, assuming the Second Multiplier Theorem, and (2380, 183, 14) with
n = 7 of GSI-R-0012, with no hypothesis. Nothing else in the three papers is formalised.

**The definitions.** A subset of ℤ/v is a function D : ℕ → Bool, read on 0, …, v − 1. For
0 < g < v, the number of pairs (d₁, d₂) ∈ D × D with d₁ − d₂ = g is the number of x with x ∈ D and
x + g ∈ D. D is a cyclic (v, k, λ) difference set if it has k elements and this number is λ for
every such g [`IsCyclicDifferenceSet`]. R ⊆ ℤ/mn is a cyclic (m, n, k, λ) relative difference set
if it has k elements and this number is 0 when m divides g and λ otherwise
[`IsCyclicRDS`]; the multiples of m are the kernel N, of order n. Two examples show that the
definitions can be met: {1, 2, 4} is a (7, 3, 1) difference set, and {1, 2, 3, 6, 7, 9, 11, 18, 21}
is a (13, 2, 9, 3) relative difference set in ℤ/26. t is a multiplier of D if, for some s,
tx + s ∈ D exactly when x ∈ D [`IsMultiplier`].

**The Second Multiplier Theorem.** It is stated for cyclic groups and not proved
[`SecondMultiplierTheorem`]: if D is a cyclic (v, k, λ) difference set with 0 < λ < k < v, n₁
divides n = k − λ, gcd(n₁, v) = 1, n₁ > λ, gcd(t, v) = 1, and t ≡ p^f (mod v) for some f for every
prime p dividing n₁, then t is a multiplier of D. This is Result 1.3 of Gordon and Schmidt, *A
survey of the multiplier conjecture*, Des. Codes Cryptogr. 78 (2016) 221–236, due to Hall (1956)
and Menon (1960), specialised to ℤ/v, whose exponent is v. The condition gcd(t, v) = 1 follows
from the others and 0 < λ < k < v only restricts the statement. The survey assumes k < v/2; for
k > v/2 the complement has the same multipliers, the same n and a smaller λ.

## (2869, 240, 20)

v = 19 · 151 and n = 220. The proof is in `V2869.lean`; the lemmas about images are in
`Image.lean`.

**1. 20 is a multiplier.** Take n₁ = 55, which divides 220, is prime to v and exceeds λ = 20. The
primes dividing 55 are 5 and 11, and 20 ≡ 5¹⁷¹ ≡ 11³³ (mod 2869). By the Second Multiplier
Theorem, D(20x + s) = D(x) for some s. [`multiplier`]

**2. 19 divides s.** 20 ≡ 1 (mod 19), so the image b(z) = #{j < 151 : z + 19j ∈ D} on ℤ/19
satisfies b(z + s) = b(z) [`img_shift`]. If 19 ∤ s, the autocorrelation of b at the shift s would
be Σ b². But it is 151 · 20 = 3020 at every nonzero shift, and Σ b² = 240 + 150 · 20 = 3240.
[`shift_dvd`, `img_corr_value`]

**3. A fixed translate.** Write s = 19s′. Then g ≡ −s′ (mod 151) satisfies 19g + s ≡ 0
(mod 2869), so E(x) = D(x + g) is a (2869, 240, 20) difference set with E(20x) = E(x).
[`shiftOf_spec`, `fixed_translate`]

**4. The image of E in ℤ/19 is ≡ 0 or 1 (mod 25).** x ↦ 20x maps each fibre {z + 19j} to itself.
Its fixed point in the fibre is the multiple of 151 there, and it sends that point plus 19r to that
point plus 19 · 20r, where 20 has order 25 modulo 151. The orbits of r ↦ 20r on ℤ/151 are {0} and
six of length 25, so each fibre is one fixed point and six 25-cycles, and E is constant on each
cycle. [`fib_mul`, `orbit_cert`, `counts`, `img_mod25`]

**5. Arithmetic.** For 0 ≤ b ≤ 151 with b ≡ 0 or 1 (mod 25), 25b ≤ b² + 24 [`sq_table`]. Summing
over ℤ/19 with Σ b = 240 and Σ b² = 3240 gives 6000 ≤ 3240 + 19 · 24 = 3696, which is false.
[`no_fixed`, `no_difference_set_of_multiplier`, `no_cyclic_difference_set`]

**Relation to the paper.** The paper takes the fixed translate from the theory of multipliers;
steps 2 and 3 derive it here. For the last step the paper writes Σ b = 240 = 15 + 9 · 25 and
bounds Σ b² ≥ 9 · 25² = 5625; the pointwise bound of step 5 gives the same contradiction.

## (2380, 7, 183, 2)

A cyclic relative difference set with kernel of order 7 that lifts a cyclic (2380, 183, 14)
difference set has k = 183 and 7λ = 14, so it is a cyclic (2380, 7, 183, 2) relative difference
set R in ℤ/16660, with kernel N = 2380ℤ/16660. The proof is in `RDS2380.lean`; the group rings
are in `GroupRing.lean`. Write T for the sum of the elements of ℤ/49, T₇ for the sum of the
elements of the subgroup 7ℤ/49, and ū for the element with ū(z) = u(−z).

**1. The image in ℤ/49.** Let b(y) = #{j < 340 : y + 49j ∈ R}. Its autocorrelation at s is the
number of pairs in R × R whose difference is ≡ s (mod 49). Each class s + 49ℤ of ℤ/16660
contains 0 only for s = 0, and one element of N when 7 divides s; so the autocorrelation is
183 + 339 · 2 = 861 at 0, 339 · 2 = 678 at the other multiples of 7, and 340 · 2 = 680 elsewhere.
[`pairs_eq`, `pairs_sum`, `corr_b`] As an element B of ℤ[ℤ/49], with B̄ the conjugate, B B̄ is
the element W with these coefficients [`corr_bZ`]:

  B B̄ = W = 183 + 680 T − 2 T₇.

**2. Modulo 3.** Modulo 3, B B̄ ≡ 2(T − T₇), which e = 1 − T₇ annihilates in F₃[ℤ/49]; e is fixed
by conjugation [`e3_W`, `e3_rev`]. So α = eB satisfies α ᾱ = e² B B̄ = 0. In F₃[ℤ/49], u³ is u with
its indices multiplied by 3 [`frob3`], and 3²¹ ≡ −1, 3⁴² ≡ 1 (mod 49); hence α^(3²¹) = ᾱ and
α^(3⁴²) = α [`pow_21`, `pow_42`]. Then α = α^(3⁴²) = α ᾱ α^(3⁴² − 1 − 3²¹) = 0
[`eq_zero_of_mul_rev`, `e3_mul`]. So every coefficient of (1 − T₇)B is divisible by 3
[`three_dvd`].

**3. Back in ℤ[ℤ/49].** Write B = T₇B + 3C [`eq_third`]. Then B̄ = T₇B̄ + 3C̄, since T₇ is fixed by
conjugation, and

  B B̄ = T₇ (B B̄ + 3 B C̄) + 9 C C̄.

Let L(u) = u(0) − u(7). Since x⁷T₇ = T₇, L vanishes on every multiple of T₇ [`T7_mono`, `L_T7`],
and L(B B̄) = 861 − 678 = 183. So 183 = 9 L(C C̄), which is impossible.
[`no_relative_difference_set`]

**Relation to the paper.** The paper applies Turyn's lemma to χ(R) for a character χ of order 49:
|χ(R)|² = 183 = 3 · 61, 3²¹ ≡ −1 (mod 49), and 3 divides 183 only once. Step 2 is the group-ring
form of the lemma, for this case: it shows that χ(B) is divisible by 3 for every character χ of
order 49, without using characters. Step 3 then finds 9 in 183.

## What the kernel computes

These are evaluated with `decide` or `decide +kernel`; everything else is ordinary proof.

- (2869, 240, 20): the primes dividing 55 and the powers 5¹⁷¹ and 11³³ modulo 2869 [`multiplier`],
  the action of x ↦ 20x on the 2869 points [`fib_mul`], the orbit of each of the 151 points of
  ℤ/151 [`orbit_cert`], the sizes of the seven orbits [`counts`] and the bound of step 5 for
  b ≤ 151 [`sq_table`].
- (2380, 7, 183, 2): the 49 sums of 340 pair counts and the symmetry of their values
  [`pairs_sum`, `corrVal_neg`]; in F₃[ℤ/49], e (B B̄) = 0, ē = e and the conditions of the
  Frobenius lemma [`e3_W`, `e3_rev`, `frob3`]; with 33 = 3⁻¹ mod 49, 33²¹ ≡ −1 and 33⁴² ≡ 1 (mod 49) [`pow_21`,
  `pow_42`]; and x⁷T₇ = T₇ and T̄₇ = T₇ in ℤ[ℤ/49] [`T7_mono`, `T7_rev`].

`lake build` in `lean/` builds everything in a few seconds and prints the axioms of the three main
theorems: `propext`, `Classical.choice` and `Quot.sound`.

## Not proved

The Second Multiplier Theorem. The other nine parameter sets of GSI-R-0020, the (465, 145, 45)
result of GSI-R-0004 and the three parameter sets of its table correction. The other seven cases of
GSI-R-0012, and the reduction by which a relative difference set with kernel of order n gives one
with kernel of prime order p dividing n (Elliott and Butson); the theorem here is stated for n = 7
directly. Non-cyclic groups.

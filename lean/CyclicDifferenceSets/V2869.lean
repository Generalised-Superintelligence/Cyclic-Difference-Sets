import CyclicDifferenceSets.Image

/-!
# `(2869, 240, 20)`

`2869 = 19 · 151` and `n = k - λ = 220`. With `n₁ = 55`, which divides `n`, is prime to `v` and
exceeds `λ`, the Second Multiplier Theorem makes 20 a multiplier, since
`20 ≡ 5^171 ≡ 11^33 (mod 2869)`. Also `20 ≡ 1 (mod 19)` and 20 has order 25 modulo 151, so
multiplication by 20 fixes the subgroup of order 19 pointwise and moves every other point in a
cycle of length 25.

1. `shift_dvd`: the multiplier `x ↦ 20 x + s` shifts the image of `D` in ℤ/19 by `s`. That image
   has no period `s ≢ 0 (mod 19)`: its autocorrelation is 3020 at every nonzero shift and 3240 at
   0. So `19 ∣ s`.
2. `shiftOf_spec`, `fixed_translate`: hence a translate `E` of `D` is fixed by `x ↦ 20 x`.
3. `img_mod25`: each class mod 19 is one fixed point and six 25-cycles, so every value of the
   image `b` of `E` in ℤ/19 is `≡ 0` or `1 (mod 25)`.
4. `no_fixed`: such a `b ≤ 151` satisfies `25 b ≤ b² + 24`. Summing over ℤ/19 with `∑ b = 240`
   and `∑ b² = 240 + 150 · 20 = 3240` gives `6000 ≤ 3240 + 19 · 24 = 3696`.
-/

namespace CyclicDifferenceSets
namespace V2869

variable {D E : Nat → Bool}

/-- The Second Multiplier Theorem, with `n₁ = 55`, makes 20 a multiplier. -/
theorem multiplier (hMT : SecondMultiplierTheorem) (hD : IsCyclicDifferenceSet 2869 240 20 D) :
    IsMultiplier 2869 20 D := by
  refine hMT 2869 240 20 55 20 D hD (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_
  intro p ⟨hp2, hp⟩ hdvd
  have key : ∀ p, p < 56 → p ∣ 55 → 2 ≤ p → p % 5 = 0 ∨ p % 11 = 0 := by decide
  rcases key p (by have := Nat.le_of_dvd (by decide) hdvd; omega) hdvd hp2 with h | h
  · rcases hp 5 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · omega
    · subst h'; exact ⟨171, by decide +kernel⟩
  · rcases hp 11 (Nat.dvd_of_mod_eq_zero h) with h' | h'
    · omega
    · subst h'; exact ⟨33, by decide +kernel⟩

/-! ### A translate fixed by the multiplier -/

theorem img_shift (s : Nat) (hs : ∀ x, x < 2869 → D ((20 * x + s) % 2869) = D x)
    (z : Nat) (hz : z < 19) : img 151 19 D ((z + s) % 19) = img 151 19 D z := by
  have h1 : ∀ j, j < 151 → (D (z + 19 * j)).toNat =
      (fun J => (D ((z + s) % 19 + 19 * J)).toNat) (((20 * z + s) / 19 + 20 * j) % 151) := by
    intro j hj
    show _ = (D ((z + s) % 19 + 19 * (((20 * z + s) / 19 + 20 * j) % 151))).toNat
    rw [← hs (z + 19 * j) (by omega)]
    congr 2
    omega
  unfold img
  rw [sumTo_congr h1]
  exact (sumTo_affine 151 20 68 _ _ (by decide) (by decide)).symm

/-- If `x ↦ 20 x + s` is a multiplier, then `19 ∣ s`. Otherwise the image in ℤ/19 is invariant
under the shift by `s ≢ 0`, so its autocorrelation at `s` would equal the one at 0, 3240, instead
of `151 · 20 = 3020`. -/
theorem shift_dvd (hD : IsCyclicDifferenceSet 2869 240 20 D) (s : Nat)
    (hs : ∀ x, x < 2869 → D ((20 * x + s) % 2869) = D x) : s % 19 = 0 := by
  have hD' : IsCyclicDifferenceSet (19 * 151) 240 20 D := hD
  by_cases h0 : s % 19 = 0
  · exact h0
  exfalso
  have c0 := img_corr_value (by decide) (by decide) hD' 0 (by decide)
  have cs := img_corr_value (by decide) (by decide) hD' (s % 19) (Nat.mod_lt _ (by decide))
  simp only [↓reduceIte] at c0
  simp only [h0, ↓reduceIte] at cs
  have e : ∀ y, y < 19 → img 151 19 D y * img 151 19 D ((y + s % 19) % 19) =
      img 151 19 D y * img 151 19 D ((y + 0) % 19) := by
    intro y hy
    rw [show (y + s % 19) % 19 = (y + s) % 19 by omega, img_shift s hs y hy,
      show (y + 0) % 19 = y by omega]
  rw [sumTo_congr e, c0] at cs
  omega

/-- For `19 ∣ s`, `20 g + s ≡ g (mod 2869)` with `g = shiftOf s`. -/
def shiftOf (s : Nat) : Nat := (151 - s / 19 % 151) % 151

theorem shiftOf_spec (s : Nat) (h : s % 19 = 0) :
    (20 * shiftOf s + s) % 2869 = shiftOf s % 2869 := by
  unfold shiftOf; omega

/-! ### The fibres of ℤ/2869 → ℤ/19 -/

/-- The `j < 151` with `z + 19 j ≡ 0 (mod 151)`; 8 is the inverse of 19 modulo 151. -/
def jstar (z : Nat) : Nat := (151 - z) * 8 % 151

/-- The point with coordinate `r` in the fibre over `z`. The point `fib z 0` is the multiple of 151
in the fibre, fixed by `x ↦ 20 x`, and the map acts as `r ↦ 20 r` on `r` modulo 151. -/
def fib (z r : Nat) : Nat := z + 19 * ((jstar z + r) % 151)

theorem fib_mul : ∀ z, z < 19 → ∀ r, r < 151 → 20 * fib z r % 2869 = fib z (20 * r % 151) := by
  decide +kernel

/-- The orbits of `r ↦ 20 r` on ℤ/151 are `{0}` and six of length 25; `reps` lists one element of
each. -/
def reps : List Nat := [0, 1, 2, 3, 4, 6, 12]

def rep (c : Nat) : Nat := reps.getD c 0

/-- The exponent `e < 25` with `20 ^ e · rep c ≡ r (mod 151)`, if there is one. -/
def logIn (c r : Nat) : Option Nat := (List.range 25).find? (fun e => 20 ^ e * rep c % 151 == r)

/-- The orbit of `r`, and `r` as a power of 20 times its representative. -/
def cls (r : Nat) : Nat := ((List.range 7).find? (fun c => (logIn c r).isSome)).getD 0

def expo (r : Nat) : Nat := (logIn (cls r) r).getD 0

def cnts : List Nat := [1, 25, 25, 25, 25, 25, 25]

theorem orbit_cert : ∀ r, r < 151 →
    cls r < 7 ∧ rep (cls r) < 151 ∧ 20 ^ expo r * rep (cls r) % 151 = r := by
  decide +kernel

theorem counts : ∀ c, c < 7 → sumTo 151 (fun r => (c == cls r).toNat) = cnts.getD c 0 := by
  decide +kernel

theorem sum7 (g : Nat → Nat) : sumTo 7 (fun c => cnts.getD c 0 * g c) % 25 = g 0 % 25 := by
  simp only [sumTo_succ, sumTo_zero, cnts, List.getD_cons_zero, List.getD_cons_succ]
  omega

theorem img_mod25 (hE : ∀ x, E (20 * x % 2869) = E x) (z : Nat) (hz : z < 19) :
    img 151 19 E z % 25 ≤ 1 := by
  have hrot : img 151 19 E z = sumTo 151 (fun r => (E (fib z r)).toNat) := by
    unfold img fib
    rw [← sumTo_rotate 151 (jstar z) (fun j => (E (z + 19 * j)).toNat)]
    apply sumTo_congr; intro r _
    rw [Nat.add_comm r]
  have hf : ∀ r, r < 151 → (fun r => (E (fib z r)).toNat) (20 * r % 151) =
      (fun r => (E (fib z r)).toNat) r := by
    intro r hr
    show (E (fib z (20 * r % 151))).toNat = (E (fib z r)).toNat
    rw [← fib_mul z hz r hr, hE]
  rw [hrot, sumTo_orbit_classes 151 7 20 cls expo rep _ (by decide) hf orbit_cert,
    sumTo_congr (fun c hc => by rw [counts c hc]), sum7]
  have := toNat_le_one (E (fib z (rep 0)))
  omega

/-! ### Arithmetic -/

/-- For `b ≤ 151` with `b ≡ 0` or `1 (mod 25)`, `25 b ≤ b² + 24`. -/
theorem sq_table : ∀ b, b < 152 → b % 25 ≤ 1 → 25 * b ≤ b * b + 24 := by
  decide

theorem no_fixed (hE : IsCyclicDifferenceSet 2869 240 20 E)
    (hfix : ∀ x, E (20 * x % 2869) = E x) : False := by
  have hE' : IsCyclicDifferenceSet (19 * 151) 240 20 E := hE
  have hsum := img_sum hE'
  have hsq := img_corr_value (by decide) (by decide) hE' 0 (by decide)
  simp only [↓reduceIte] at hsq
  have hsq' : sumTo 19 (fun y => img 151 19 E y * img 151 19 E y) = 3240 := by
    rw [← sumTo_congr (fun y hy => by rw [Nat.add_zero, Nat.mod_eq_of_lt hy])] at hsq
    exact hsq
  have hle : sumTo 19 (fun y => 25 * img 151 19 E y) ≤
      sumTo 19 (fun y => img 151 19 E y * img 151 19 E y + 24) :=
    sumTo_mono (fun y hy => sq_table _ (by have := img_le 151 19 E y; omega) (img_mod25 hfix y hy))
  rw [sumTo_mul_left, sumTo_add, sumTo_const, hsum, hsq'] at hle
  omega

/-- If 20 is a multiplier of a cyclic `(2869, 240, 20)` difference set, we reach a contradiction.
No other assumption is used. -/
theorem no_difference_set_of_multiplier (hD : IsCyclicDifferenceSet 2869 240 20 D)
    (h20 : IsMultiplier 2869 20 D) : False := by
  obtain ⟨s, hs⟩ := h20
  have h19 := shift_dvd hD s hs
  exact no_fixed (hD.translate' (shiftOf s))
    (fun x => fixed_translate (by decide) 20 s (shiftOf s) hs (shiftOf_spec s h19) x)

/-- **`(2869, 240, 20)`.** Assuming the Second Multiplier Theorem, there is no cyclic
`(2869, 240, 20)` difference set. -/
theorem no_cyclic_difference_set (hMT : SecondMultiplierTheorem) :
    ¬ ∃ D : Nat → Bool, IsCyclicDifferenceSet 2869 240 20 D := by
  rintro ⟨D, hD⟩
  exact no_difference_set_of_multiplier hD (multiplier hMT hD)

end V2869
end CyclicDifferenceSets

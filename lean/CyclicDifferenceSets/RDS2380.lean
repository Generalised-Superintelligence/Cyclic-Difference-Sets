import CyclicDifferenceSets.Image
import CyclicDifferenceSets.GroupRing

/-!
# `(2380, 7, 183, 2)`

A cyclic relative difference set with kernel of order 7 that lifts a cyclic `(2380, 183, 14)`
difference set has `k = 183` and `7 λ = 14`, so it is a cyclic `(2380, 7, 183, 2)` relative
difference set `R ⊆ ℤ/16660`, with kernel `N = 2380ℤ/16660`. The paper excludes it by Turyn's
lemma: a character `χ` of order 49 is nontrivial on `N`, so `|χ(R)|² = 183 = 3 · 61`, while
`3^21 ≡ -1 (mod 49)` and 3 divides 183 only once. The proof here runs the same argument in the
group rings of ℤ/49, without characters.

Write `T` for the sum of the elements of ℤ/49 and `T₇` for that of the subgroup `7ℤ/49`.

1. `corr_bZ`: the image `B` of `R` in `ℤ[ℤ/49]` satisfies `B B̄ = W`, where `W` has coefficients
   861 at 0, 678 at the other multiples of 7 and 680 elsewhere; that is, `W = 183 + 680 T - 2 T₇`.
2. `three_dvd`: modulo 3, `B B̄ ≡ 2 (T - T₇)`, which `e = 1 - T₇` annihilates, so `α = e B` has
   `α ᾱ = 0` in `F₃[ℤ/49]`. As `3^21 ≡ -1` and `3^42 ≡ 1 (mod 49)`, Frobenius gives
   `α^(3^21) = ᾱ` and `α^(3^42) = α`; so `α = α^(3^42) = α ᾱ α^(3^42 - 1 - 3^21) = 0`. Hence
   every coefficient of `(1 - T₇) B` is divisible by 3.
3. `no_relative_difference_set`: write `B = T₇ B + 3 C`. Then
   `B B̄ = T₇ (B B̄ + 3 B C̄) + 9 C C̄`. The map `L(u) = u(0) - u(7)` vanishes on every multiple of
   `T₇`, since `x^7 T₇ = T₇`, and `L(B B̄) = 861 - 678 = 183`. So `183 = 9 L(C C̄)`, which is
   false.
-/

namespace CyclicDifferenceSets

open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

namespace RDS2380

open GR

/-! ### The image in ℤ/49 -/

/-- The number of pairs `(x, x + g)` in `R × R`: `k = 183` for `g = 0`, none for the other
elements of `N`, and `λ = 2` for the elements outside `N`. -/
def pairs (g : Nat) : Nat := if g = 0 then 183 else if g % 2380 = 0 then 0 else 2

/-- The autocorrelation of the image: 861 at 0, 678 at the other multiples of 7, 680 elsewhere. -/
def corrVal (s : Nat) : Nat := if s = 0 then 861 else if s % 7 = 0 then 678 else 680

/-- Each class `s + 49ℤ` of `ℤ/16660` contains `0` only for `s = 0`, and one element of `N` when
`7 ∣ s`. -/
theorem pairs_sum : ∀ s, s < 49 → sumTo 340 (fun l => pairs (s + 49 * l)) = corrVal s := by
  decide +kernel

theorem corrVal_neg : ∀ s, s < 49 → corrVal ((49 - s) % 49) = corrVal s := by
  decide

variable {R : Nat → Bool}

/-- The image of `R` in ℤ/49. -/
def b (R : Nat → Bool) (y : Nat) : Nat := img 340 49 R y

theorem pairs_eq (hR : IsCyclicRDS 2380 7 183 2 R) (g : Nat) (hg : g < 16660) :
    sumTo 16660 (fun x => (R x && R ((x + g) % 16660)).toNat) = pairs g := by
  unfold pairs
  by_cases h0 : g = 0
  · subst h0
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ← hR.card]
    apply sumTo_congr
    intro x hx
    rw [Nat.add_zero, Nat.mod_eq_of_lt hx, Bool.and_self]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    exact hR.diff g (by omega) hg

theorem corr_b (hR : IsCyclicRDS 2380 7 183 2 R) (s : Nat) (hs : s < 49) :
    sumTo 49 (fun y => b R y * b R ((y + s) % 49)) = corrVal s := by
  unfold b
  rw [img_corr (by decide) s, ← pairs_sum s hs]
  exact sumTo_congr (fun l hl => pairs_eq hR _ (by omega))

/-! ### The image in `ℤ[ℤ/49]` -/

/-- The image of `R` as an element of `ℤ[ℤ/49]`. -/
def bZ (R : Nat → Bool) : GR Int 49 := ⟨fun z => (b R z.val : Int)⟩

/-- The value of `B B̄`: 861 at 0, 678 at the other multiples of 7, 680 elsewhere; that is,
`183 + 680 T - 2 T₇`. -/
def W : GR Int 49 := ⟨fun z => (corrVal z.val : Int)⟩

/-- `T₇`, the sum of the elements of `7ℤ/49`. -/
def T7 : GR Int 49 := ⟨fun z => if z.val % 7 = 0 then 1 else 0⟩

/-- The coefficient of `B B̄` at `z` is the autocorrelation of the image at `-z`. -/
theorem corr_bZ (hR : IsCyclicRDS 2380 7 183 2 R) : bZ R * rev (bZ R) = W := by
  ext z
  rw [mul_val]
  have key : ∀ i : Fin 49, (bZ R).val i * (rev (bZ R)).val (z - i) =
      ((b R i.val * b R ((i.val + (49 - z.val) % 49) % 49) : Nat) : Int) := by
    intro i
    show (b R i.val : Int) * (b R ((-1) * (z - i)).val : Int) = _
    rw [Int.natCast_mul, show (-1 : Fin 49) * (z - i) = i - z by grind, Fin.val_sub]
    congr 3; have := z.isLt; omega
  rw [fsum_congr key]
  unfold fsum
  rw [show rsum 49 (fun i => ((b R (Fin.ofNat 49 i).val *
      b R (((Fin.ofNat 49 i).val + (49 - z.val) % 49) % 49) : Nat) : Int)) =
      ((sumTo 49 (fun y => b R y * b R ((y + (49 - z.val) % 49) % 49)) : Nat) : Int) by
    rw [← rsum_natCast]; apply rsum_congr; intro i hi; rw [Fin.val_ofNat, Nat.mod_eq_of_lt hi]]
  rw [corr_b hR _ (Nat.mod_lt _ (by decide)), corrVal_neg z.val z.isLt]
  rfl

/-! ### Modulo 3 -/

/-- `e = 1 - T₇` in `F₃[ℤ/49]`. -/
def e3 : GR (Fin 3) 49 := map (red 3) (1 - T7)

theorem e3_W : e3 * map (red 3) W = 0 := by decide +kernel

theorem e3_rev : rev e3 = e3 := by decide +kernel

/-- In `F₃[ℤ/49]`, `u³` is `u` with its indices multiplied by 3, and `33 · 3 ≡ 1 (mod 49)`. -/
theorem frob3 (u : GR (Fin 3) 49) : u ^ 3 = pull 33 u :=
  frob (p := 3) (by decide) 33 (by decide +kernel) (fun _ _ => by grind) (by decide +kernel) u

theorem pow_21 : (33 : Fin 49) ^ 21 = -1 := by decide +kernel

theorem pow_42 : (33 : Fin 49) ^ 42 = 1 := by decide +kernel

/-- In `F₃[ℤ/49]`, `α ᾱ = 0` forces `α = 0`: `α^(3^21) = ᾱ` and `α^(3^42) = α`, so `α` is a multiple
of `α ᾱ`. -/
theorem eq_zero_of_mul_rev (α : GR (Fin 3) 49) (h : α * rev α = 0) : α = 0 := by
  have h21 : α ^ (3 ^ 21) = rev α := by rw [frob_iter 33 frob3 α 21, pow_21]
  have h42 : α ^ (3 ^ 42) = α := by rw [frob_iter 33 frob3 α 42, pow_42, pull_id]
  have e : (3 : Nat) ^ 42 = (1 + 3 ^ 21) + (3 ^ 42 - 1 - 3 ^ 21) := by decide
  generalize (3 : Nat) ^ 42 - 1 - 3 ^ 21 = N at e
  generalize (3 : Nat) ^ 21 = q at h21 e
  generalize (3 : Nat) ^ 42 = Q at h42 e
  subst e
  rw [Semiring.pow_add, Semiring.pow_add, h21, show α ^ 1 = α by grind, h] at h42
  rw [← h42]
  grind

/-- If `β β̄ = B B̄` modulo 3, then `e β = 0`. -/
theorem e3_mul (β : GR (Fin 3) 49) (hβ : β * rev β = map (red 3) W) : e3 * β = 0 := by
  apply eq_zero_of_mul_rev
  rw [rev_mul, e3_rev, show e3 * β * (e3 * rev β) = e3 * (e3 * (β * rev β)) by grind, hβ, e3_W]
  grind

/-- **Turyn's step.** Every coefficient of `(1 - T₇) B` is divisible by 3. -/
theorem three_dvd (hR : IsCyclicRDS 2380 7 183 2 R) (z : Fin 49) :
    ((1 - T7) * bZ R).val z % 3 = 0 := by
  have h0 : map (red 3) ((1 - T7) * bZ R) = 0 := by
    rw [map_red_mul]
    exact e3_mul (map (red 3) (bZ R)) (by rw [← map_rev, ← map_red_mul, corr_bZ hR])
  have := congrArg (fun u : GR (Fin 3) 49 => u.val z) h0
  simp only [map_val, zero_val] at this
  have := (red_eq_iff 3 _ 0).mp (this.trans (red_zero 3).symm)
  simpa using this

/-! ### Back in `ℤ[ℤ/49]` -/

/-- Multiplying by `c x^a` translates by `a` and scales by `c`. -/
theorem mono_mul_val (c : Int) (a : Fin 49) (u : GR Int 49) (z : Fin 49) :
    (mono c a * u).val z = c * u.val (z - a) := by
  rw [mul_val]
  have : ∀ i, (mono c a : GR Int 49).val i * u.val (z - i) =
      if i = a then c * u.val (z - a) else 0 := by
    intro i
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  rw [fsum_congr this, fsum_delta]

theorem val_add (u w : GR Int 49) (z : Fin 49) : (u + w).val z = u.val z + w.val z := rfl

theorem val_nine (u : GR Int 49) (z : Fin 49) : ((9 : GR Int 49) * u).val z = 9 * u.val z :=
  C_mul_val 9 u z

/-- `u / 3`, coefficientwise. -/
def third (u : GR Int 49) : GR Int 49 := ⟨fun z => u.val z / 3⟩

theorem eq_third (u : GR Int 49) (h : ∀ z, u.val z % 3 = 0) :
    u = third u + third u + third u := by
  ext z
  show u.val z = u.val z / 3 + u.val z / 3 + u.val z / 3
  have := h z
  omega

theorem T7_mono : mono 1 7 * T7 = T7 := by decide +kernel

theorem T7_rev : rev T7 = T7 := by decide +kernel

/-- `L(u) = u(0) - u(7)` vanishes on the multiples of `T₇`. -/
theorem L_T7 (Y : GR Int 49) : (T7 * Y).val 0 - (T7 * Y).val 7 = 0 := by
  have h := mono_mul_val 1 7 (T7 * Y) 7
  rw [← mul_assoc', T7_mono, show (7 - 7 : Fin 49) = 0 by decide] at h
  omega

/-- **`(2380, 7, 183, 2)`.** There is no cyclic `(2380, 7, 183, 2)` relative difference set: no
cyclic relative difference set with kernel of order 7 lifts a cyclic `(2380, 183, 14)` difference
set. -/
theorem no_relative_difference_set : ¬ ∃ R : Nat → Bool, IsCyclicRDS 2380 7 183 2 R := by
  rintro ⟨R, hR⟩
  have hC := eq_third _ (three_dvd hR)
  have hW := corr_bZ hR
  generalize third ((1 - T7) * bZ R) = C at hC
  generalize bZ R = B at hC hW
  have h1 : B = T7 * B + (C + C + C) := by rw [← hC]; grind
  have h2 : rev B = T7 * rev B + (rev C + rev C + rev C) := by
    have := congrArg rev h1
    rwa [rev_add, rev_add, rev_add, rev_mul, T7_rev] at this
  have hBB : B * rev B = T7 * (B * rev B + 3 * (B * rev C)) + 9 * (C * rev C) := by grind
  rw [hW] at hBB
  have e0 := congrArg (fun u : GR Int 49 => u.val 0) hBB
  have e7 := congrArg (fun u : GR Int 49 => u.val 7) hBB
  simp only [val_add, val_nine] at e0 e7
  have hL := L_T7 (W + 3 * (B * rev C))
  have w0 : W.val 0 = 861 := rfl
  have w7 : W.val 7 = 678 := rfl
  omega

end RDS2380
end CyclicDifferenceSets

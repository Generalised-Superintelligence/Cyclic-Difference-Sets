import CyclicDifferenceSets.Sum

/-!
# Definitions

A subset of `ℤ/v` is a function `D : Nat → Bool`; only its values on `0, …, v - 1` matter.
-/

namespace CyclicDifferenceSets

/-- `D ⊆ ℤ/v` is a cyclic `(v, k, λ)` difference set: `D` has `k` elements, and every nonzero
`g ∈ ℤ/v` equals `d₁ - d₂` for exactly `λ` pairs `(d₁, d₂)` of elements of `D`. -/
structure IsCyclicDifferenceSet (v k lam : Nat) (D : Nat → Bool) : Prop where
  card : sumTo v (fun x => (D x).toNat) = k
  diff : ∀ g, 0 < g → g < v → sumTo v (fun x => (D x && D ((x + g) % v)).toNat) = lam

/-- `R ⊆ ℤ/(m n)` is a cyclic `(m, n, k, λ)` relative difference set: `R` has `k` elements, no
nonzero element of the subgroup `N = mℤ/(m n)`, of order `n`, equals `r₁ - r₂` for elements
`r₁, r₂` of `R`, and every element outside `N` does so for exactly `λ` pairs `(r₁, r₂)`. -/
structure IsCyclicRDS (m n k lam : Nat) (R : Nat → Bool) : Prop where
  card : sumTo (m * n) (fun x => (R x).toNat) = k
  diff : ∀ g, 0 < g → g < m * n →
    sumTo (m * n) (fun x => (R x && R ((x + g) % (m * n))).toNat) = if g % m = 0 then 0 else lam

/-- The definitions are not vacuous: `{1, 2, 4}` is a cyclic `(7, 3, 1)` difference set. -/
example : IsCyclicDifferenceSet 7 3 1 (fun x => x == 1 || x == 2 || x == 4) where
  card := by decide
  diff := by
    have h : ∀ g, g < 7 → 0 < g →
        sumTo 7 (fun x => ((x == 1 || x == 2 || x == 4) &&
          ((x + g) % 7 == 1 || (x + g) % 7 == 2 || (x + g) % 7 == 4)).toNat) = 1 := by decide
    exact fun g h0 hg => h g hg h0

/-- `{1, 2, 3, 6, 7, 9, 11, 18, 21}` is a cyclic `(13, 2, 9, 3)` relative difference set in `ℤ/26`:
the indices `i < 26` with `Tr(α^i) = 1` for a suitable primitive element `α` of `GF(27)`. -/
example : IsCyclicRDS 13 2 9 3 (fun x => [1, 2, 3, 6, 7, 9, 11, 18, 21].contains x) where
  card := by decide
  diff := by
    have h : ∀ g, g < 26 → 0 < g →
        sumTo 26 (fun x => ([1, 2, 3, 6, 7, 9, 11, 18, 21].contains x &&
          [1, 2, 3, 6, 7, 9, 11, 18, 21].contains ((x + g) % 26)).toNat) =
          if g % 13 = 0 then 0 else 3 := by decide
    exact fun g h0 hg => h g hg h0

/-- `t` is a multiplier of `D ⊆ ℤ/v`: for some `s`, `t x + s ∈ D` exactly when `x ∈ D`. When
`gcd(t, v) = 1`, the only case used, this is the usual `t D = D + g`, with `g = -s`. -/
def IsMultiplier (v t : Nat) (D : Nat → Bool) : Prop :=
  ∃ s, ∀ x, x < v → D ((t * x + s) % v) = D x

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- The Second Multiplier Theorem, stated for cyclic groups, where the exponent is `v`:
M. Hall, *A survey of difference sets*, Proc. Amer. Math. Soc. 7 (1956) 975–986;
P. K. Menon, *Difference sets in Abelian groups*, Proc. Amer. Math. Soc. 11 (1960) 368–376.
It is Result 1.3 in D. M. Gordon and B. Schmidt, *A survey of the multiplier conjecture*,
Des. Codes Cryptogr. 78 (2016) 221–236.

It is not proved here. The theorem for `(2869, 240, 20)` takes it as a hypothesis, so it is the
only published result that proof relies on. This version follows from the published one: the
exponent of ℤ/v is `v`; `t` and `f` are natural numbers; `gcd(t, v) = 1` follows from the other
hypotheses, since a prime dividing `n₁` is prime to `v`, and is kept for clarity; `0 < λ < k < v`
only restricts the statement. The survey assumes `k < v / 2`; for `k > v / 2` pass to the
complement, which has the same multipliers, the same `n` and a smaller `λ`. -/
def SecondMultiplierTheorem : Prop :=
  ∀ (v k lam n₁ t : Nat) (D : Nat → Bool), IsCyclicDifferenceSet v k lam D →
    0 < lam → lam < k → k < v →
    n₁ ∣ k - lam → Nat.gcd n₁ v = 1 → lam < n₁ → Nat.gcd t v = 1 →
    (∀ p, IsPrime p → p ∣ n₁ → ∃ f : Nat, t % v = p ^ f % v) →
    IsMultiplier v t D

theorem toNat_and (a b : Bool) : (a && b).toNat = a.toNat * b.toNat := by
  cases a <;> cases b <;> rfl

theorem toNat_le_one (a : Bool) : a.toNat ≤ 1 := by
  cases a <;> decide

end CyclicDifferenceSets

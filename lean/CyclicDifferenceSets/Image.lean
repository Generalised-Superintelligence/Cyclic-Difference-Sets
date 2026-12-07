import CyclicDifferenceSets.Basic

/-!
# Images in a quotient of ℤ/v, for any `v = w m`

For `E ⊆ ℤ/(w m)` the image of `E` in ℤ/w counts the elements of `E` in each class mod `w`:
`img m w E y = #{j < m : y + w j ∈ E}`.

* `img_corr`: the autocorrelation of the image at `s` is the number of pairs in `E` whose
  difference is `≡ s (mod w)`.
* `img_sum`, `img_corr_value`: the image of a cyclic `(w m, k, λ)` difference set has sum `k`
  and autocorrelation `k + (m - 1) λ` at shift 0 and `m λ` at every other shift.
* `fixed_translate`: from a multiplier to a translate fixed by `x ↦ t x`.
* `sumTo_orbit_classes`: a sum of a function constant on the orbits of `r ↦ t r`, regrouped by
  an orbit table.
-/

namespace CyclicDifferenceSets

/-! ### Rearranging sums -/

theorem sumTo_perm (m : Nat) (σ τ f : Nat → Nat)
    (hσ : ∀ i, i < m → σ i < m) (hτ : ∀ j, j < m → τ j < m)
    (hστ : ∀ j, j < m → σ (τ j) = j) (hτσ : ∀ i, i < m → τ (σ i) = i) :
    sumTo m (fun i => f (σ i)) = sumTo m f := by
  have h1 : ∀ i, i < m → f (σ i) = sumTo m (fun j => (j == σ i).toNat * f j) :=
    fun i hi => (sumTo_delta m (σ i) f (hσ i hi)).symm
  rw [sumTo_congr h1, sumTo_comm m m (fun i j => (j == σ i).toNat * f j)]
  apply sumTo_congr
  intro j hj
  have h2 : ∀ i, i < m → (j == σ i).toNat * f j = (i == τ j).toNat * f j := by
    intro i hi
    by_cases h : i = τ j
    · subst h; rw [hστ j hj]; simp
    · have h' : j ≠ σ i := fun e => h (by rw [e, hτσ i hi])
      have e1 : (j == σ i) = false := by simp [h']
      have e2 : (i == τ j) = false := by simp [h]
      rw [e1, e2]
  rw [sumTo_congr h2]
  exact sumTo_delta m (τ j) (fun _ => f j) (hτ j hj)

theorem mul_inv_mod (m t u y : Nat) (htu : t * u % m = 1) : t * (u * y % m) % m = y % m := by
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_mod, htu, Nat.one_mul, Nat.mod_mod]

/-- `j ↦ a + t j` permutes ℤ/m when `t` is invertible mod `m`. -/
theorem sumTo_affine (m t u a : Nat) (f : Nat → Nat) (hm : 0 < m) (htu : t * u % m = 1) :
    sumTo m (fun j => f ((a + t * j) % m)) = sumTo m f := by
  have ha : a % m < m := Nat.mod_lt _ hm
  have hdiv := Nat.mod_add_div a m
  apply sumTo_perm m (fun j => (a + t * j) % m) (fun j => u * (j + (m - a % m)) % m) f
  · intro i _; exact Nat.mod_lt _ hm
  · intro j _; exact Nat.mod_lt _ hm
  · intro j hj
    show (a + t * (u * (j + (m - a % m)) % m)) % m = j
    rw [Nat.add_mod, mul_inv_mod m t u _ htu, ← Nat.add_mod]
    have e : a + (j + (m - a % m)) = j + m * (a / m + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  · intro i hi
    show u * ((a + t * i) % m + (m - a % m)) % m = i
    rw [Nat.mul_mod, Nat.mod_add_mod, ← Nat.mul_mod]
    have e : u * (a + t * i + (m - a % m)) = u * t * i + m * (u * (a / m + 1)) := by
      have e' : a + t * i + (m - a % m) = t * i + m * (a / m + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [e', Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm u m]
    rw [e, Nat.add_mul_mod_self_left, Nat.mul_comm u t, Nat.mul_mod, htu, Nat.one_mul, Nat.mod_mod,
      Nat.mod_eq_of_lt hi]

/-- Regroup a sum by a labelling `cls` of its terms. -/
theorem sumTo_classes (m C : Nat) (cls g : Nat → Nat) (hcls : ∀ r, r < m → cls r < C) :
    sumTo m (fun r => g (cls r)) =
      sumTo C (fun c => sumTo m (fun r => (c == cls r).toNat) * g c) := by
  have h1 : ∀ r, r < m → g (cls r) = sumTo C (fun c => (c == cls r).toNat * g c) :=
    fun r hr => (sumTo_delta C (cls r) g (hcls r hr)).symm
  rw [sumTo_congr h1, sumTo_comm m C (fun r c => (c == cls r).toNat * g c)]
  apply sumTo_congr
  intro c _
  rw [Nat.mul_comm, ← sumTo_mul_left]
  exact sumTo_congr (fun r _ => Nat.mul_comm _ _)

/-! ### Translates and multipliers -/

variable {v k lam : Nat} {D E : Nat → Bool}

theorem IsCyclicDifferenceSet.translate' (hD : IsCyclicDifferenceSet v k lam D) (a : Nat) :
    IsCyclicDifferenceSet v k lam (fun x => D ((x + a) % v)) where
  card := (sumTo_rotate v a (fun z => (D z).toNat)).trans hD.card
  diff g hg0 hg := by
    have e : ∀ x, ((x + g) % v + a) % v = ((x + a) % v + g) % v := by
      intro x; rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
    simp only [e]
    exact (sumTo_rotate v a (fun z => (D z && D ((z + g) % v)).toNat)).trans (hD.diff g hg0 hg)

/-- If `t x + s ∈ D ⟺ x ∈ D` and `t g + s ≡ g`, the translate `D - g` is fixed by `x ↦ t x`. -/
theorem fixed_translate (hv : 0 < v) (t s g : Nat)
    (hs : ∀ x, x < v → D ((t * x + s) % v) = D x) (hg : (t * g + s) % v = g % v) (x : Nat) :
    D ((t * x % v + g) % v) = D ((x + g) % v) := by
  rw [← hs ((x + g) % v) (Nat.mod_lt _ hv), Nat.mod_add_mod]
  congr 1
  symm
  calc (t * ((x + g) % v) + s) % v = (t * (x + g) + s) % v := by
        rw [Nat.add_mod (t * ((x + g) % v)) s v, Nat.mul_mod_mod, ← Nat.add_mod]
    _ = (t * x + (t * g + s) % v) % v := by rw [Nat.add_mod_mod, Nat.mul_add, Nat.add_assoc]
    _ = (t * x + g) % v := by rw [hg, Nat.add_mod_mod]

/-! ### Images -/

/-- The image of `E ⊆ ℤ/(w m)` in ℤ/w. -/
def img (m w : Nat) (E : Nat → Bool) (y : Nat) : Nat := sumTo m (fun j => (E (y + w * j)).toNat)

theorem img_le (m w : Nat) (E : Nat → Bool) (y : Nat) : img m w E y ≤ m := by
  have := sumTo_le m 1 (fun j => (E (y + w * j)).toNat) (fun j _ => toNat_le_one _)
  unfold img; omega

theorem img_sum {w m : Nat} (hE : IsCyclicDifferenceSet (w * m) k lam E) :
    sumTo w (img m w E) = k := by
  rw [← hE.card, sumTo_fibres]; rfl

theorem fibres_comm (w m : Nat) (F : Nat → Nat → Nat) :
    sumTo w (fun y => sumTo m (fun j => sumTo m (fun l => F (y + w * j) l))) =
      sumTo m (fun l => sumTo (w * m) (fun x => F x l)) := by
  rw [sumTo_congr (fun y _ => sumTo_comm m m (fun j l => F (y + w * j) l)), sumTo_comm w m]
  apply sumTo_congr
  intro l _
  exact (sumTo_fibres w m (fun x => F x l)).symm

theorem img_corr {w m : Nat} (hw : 0 < w) (s : Nat) :
    sumTo w (fun y => img m w E y * img m w E ((y + s) % w)) =
      sumTo m (fun l => sumTo (w * m)
        (fun x => (E x && E ((x + (s + w * l)) % (w * m))).toNat)) := by
  have step : ∀ y, y < w → img m w E y * img m w E ((y + s) % w) =
      sumTo m (fun j => sumTo m (fun l =>
        (E (y + w * j) && E ((y + w * j + (s + w * l)) % (w * m))).toNat)) := by
    intro y _
    unfold img
    rw [sumTo_mul_sumTo]
    apply sumTo_congr
    intro j _
    rw [← sumTo_rotate m (j + (y + s) / w)]
    apply sumTo_congr
    intro l _
    rw [toNat_and]
    congr 3
    have e : y + w * j + (s + w * l) = (y + s) + w * (j + l) := by rw [Nat.mul_add]; omega
    rw [e, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hw,
      show l + (j + (y + s) / w) = (y + s) / w + (j + l) by omega]
  rw [sumTo_congr step]
  exact fibres_comm w m (fun x l => (E x && E ((x + (s + w * l)) % (w * m))).toNat)

theorem img_corr_value {w m : Nat} (hw : 0 < w) (hm : 0 < m)
    (hE : IsCyclicDifferenceSet (w * m) k lam E) (s : Nat) (hs : s < w) :
    sumTo w (fun y => img m w E y * img m w E ((y + s) % w)) =
      if s = 0 then k + (m - 1) * lam else m * lam := by
  rw [img_corr hw s]
  by_cases h0 : s = 0
  · subst h0
    simp only [↓reduceIte]
    obtain ⟨m', rfl⟩ : ∃ m', m = 1 + m' := ⟨m - 1, by omega⟩
    rw [sumTo_append]
    have first : sumTo 1 (fun l => sumTo (w * (1 + m'))
        (fun x => (E x && E ((x + (0 + w * l)) % (w * (1 + m')))).toNat)) = k := by
      show sumTo 0 _ + _ = _
      rw [sumTo_zero, Nat.zero_add, ← hE.card]
      apply sumTo_congr
      intro x hx
      rw [show (x + (0 + w * 0)) % (w * (1 + m')) = x by
        simp only [Nat.mul_zero, Nat.add_zero]; exact Nat.mod_eq_of_lt hx, Bool.and_self]
    have rest : sumTo m' (fun i => sumTo (w * (1 + m'))
        (fun x => (E x && E ((x + (0 + w * (1 + i))) % (w * (1 + m')))).toNat)) = m' * lam := by
      rw [← sumTo_const m' lam]
      exact sumTo_congr (fun i hi => hE.diff _
        (by rw [Nat.zero_add]; exact Nat.mul_pos hw (by omega))
        (by rw [Nat.zero_add]; exact Nat.mul_lt_mul_of_pos_left (by omega) hw))
    rw [first, rest, Nat.add_sub_cancel_left]
  · simp only [h0, ↓reduceIte]
    rw [← sumTo_const m lam]
    exact sumTo_congr (fun l hl => hE.diff _ (by omega) (by
      have : w * l + w ≤ w * m := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hl
      omega))

/-! ### Orbit tables -/

theorem inv_pow (p t : Nat) (f : Nat → Nat) (hp : 0 < p) (hf : ∀ r, r < p → f (t * r % p) = f r) :
    ∀ e r, r < p → f (t ^ e * r % p) = f r
  | 0, r, hr => by rw [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hr]
  | e + 1, r, hr => by
    rw [Nat.pow_succ, Nat.mul_comm (t ^ e) t, Nat.mul_assoc, ← Nat.mul_mod_mod,
      hf _ (Nat.mod_lt _ hp), inv_pow p t f hp hf e r hr]

/-- If `f (t r) = f r` on ℤ/p and every `r` is `t^(expo r)` times the representative of its class,
then `∑ f` is the sum over classes of (class size) × (value at the representative). -/
theorem sumTo_orbit_classes (p C t : Nat) (cls expo rep f : Nat → Nat) (hp : 0 < p)
    (hf : ∀ r, r < p → f (t * r % p) = f r)
    (hcert : ∀ r, r < p → cls r < C ∧ rep (cls r) < p ∧ t ^ expo r * rep (cls r) % p = r) :
    sumTo p f = sumTo C (fun c => sumTo p (fun r => (c == cls r).toNat) * f (rep c)) := by
  have h1 : ∀ r, r < p → f r = f (rep (cls r)) := by
    intro r hr
    obtain ⟨_, hrep, he⟩ := hcert r hr
    have h := inv_pow p t f hp hf (expo r) _ hrep
    rw [he] at h
    exact h
  rw [sumTo_congr h1]
  exact sumTo_classes p C cls (fun c => f (rep c)) (fun r hr => (hcert r hr).1)

end CyclicDifferenceSets

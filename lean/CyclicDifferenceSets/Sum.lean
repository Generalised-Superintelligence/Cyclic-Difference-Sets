/-!
# Finite sums

Sums of natural numbers over `0, 1, …, n - 1`, with the rearrangements the proofs need.
-/

namespace CyclicDifferenceSets

/-- `sumTo n f = f 0 + f 1 + ⋯ + f (n - 1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

@[simp] theorem sumTo_zero (f : Nat → Nat) : sumTo 0 f = 0 := rfl

theorem sumTo_succ (n : Nat) (f : Nat → Nat) : sumTo (n + 1) f = sumTo n f + f n := rfl

theorem sumTo_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_add (n : Nat) (f g : Nat → Nat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; omega

theorem sumTo_mul_left (n c : Nat) (f : Nat → Nat) :
    sumTo n (fun i => c * f i) = c * sumTo n f := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih, Nat.mul_add]

theorem sumTo_const (n c : Nat) : sumTo n (fun _ => c) = n * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumTo_succ, ih, Nat.succ_mul]

theorem sumTo_append (m n : Nat) (f : Nat → Nat) :
    sumTo (m + n) f = sumTo m f + sumTo n (fun i => f (m + i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, sumTo_succ, ih, sumTo_succ]; omega

/-- Exchange of the order of summation. -/
theorem sumTo_comm (m n : Nat) (f : Nat → Nat → Nat) :
    sumTo m (fun i => sumTo n (fun j => f i j)) = sumTo n (fun j => sumTo m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumTo_const]
  | succ m ih => rw [sumTo_succ, ih, ← sumTo_add]; rfl

/-- A product of two sums is a double sum. -/
theorem sumTo_mul_sumTo (m n : Nat) (f g : Nat → Nat) :
    sumTo m f * sumTo n g = sumTo m (fun i => sumTo n (fun j => f i * g j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sumTo_succ, sumTo_succ, Nat.add_mul, ih, sumTo_mul_left]

/-- Split `0, …, w m - 1` into the residue classes mod `w`: `x = y + w j`. -/
theorem sumTo_fibres (w m : Nat) (f : Nat → Nat) :
    sumTo (w * m) f = sumTo w (fun y => sumTo m (fun j => f (y + w * j))) := by
  have h : sumTo (w * m) f = sumTo m (fun j => sumTo w (fun y => f (y + w * j))) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, sumTo_append, ih, sumTo_succ]
      congr 1
      apply sumTo_congr
      intro i _
      congr 1
      omega
  rw [h, sumTo_comm]

theorem sumTo_rotate_aux (r k N : Nat) (g : Nat → Nat) (hN : N = r + k) :
    sumTo (k + r) (fun x => g ((x + r) % N)) = sumTo (r + k) g := by
  rw [sumTo_append, sumTo_append, Nat.add_comm (sumTo k _)]
  congr 1
  · apply sumTo_congr; intro i hi; congr 1
    rw [show k + i + r = i + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · apply sumTo_congr; intro i hi; congr 1
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- A sum over `ℤ/n` is unchanged by a rotation `x ↦ x + s`. -/
theorem sumTo_rotate (n s : Nat) (f : Nat → Nat) :
    sumTo n (fun x => f ((x + s) % n)) = sumTo n f := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  have hs : s % n < n := Nat.mod_lt _ hn
  have e1 : sumTo n (fun x => f ((x + s) % n)) = sumTo n (fun x => f ((x + s % n) % n)) := by
    apply sumTo_congr; intro i _; congr 1; rw [Nat.add_mod i s, Nat.add_mod i (s % n), Nat.mod_mod]
  rw [e1]
  generalize s % n = r at hs
  have h1 : sumTo n (fun x => f ((x + r) % n)) =
      sumTo ((n - r) + r) (fun x => f ((x + r) % n)) := by
    rw [Nat.sub_add_cancel (by omega)]
  have h2 : sumTo n f = sumTo (r + (n - r)) f := by
    rw [Nat.add_sub_cancel' (by omega)]
  rw [h1, h2]
  exact sumTo_rotate_aux r (n - r) n f (by omega)

/-- `sumTo m (fun i => [i = a] * h i) = h a` for `a < m`. -/
theorem sumTo_delta (m a : Nat) (h : Nat → Nat) (ha : a < m) :
    sumTo m (fun i => (i == a).toNat * h i) = h a := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [sumTo_succ]
    by_cases hm : a = m
    · subst hm
      have : sumTo a (fun i => (i == a).toNat * h i) = 0 := by
        rw [show (0 : Nat) = sumTo a (fun _ => 0) by simp [sumTo_const]]
        apply sumTo_congr; intro i hi
        have : (i == a) = false := by simp; omega
        simp [this]
      simp [this]
    · rw [ih (by omega)]
      have : (m == a) = false := by simp; omega
      simp [this]

theorem sumTo_mono {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumTo n f ≤ sumTo n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem sumTo_le (n c : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i ≤ c) :
    sumTo n f ≤ n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumTo_succ, Nat.succ_mul]
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    omega

end CyclicDifferenceSets

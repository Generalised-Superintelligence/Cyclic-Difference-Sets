import CyclicDifferenceSets.Sum

/-!
# Group rings of ℤ/m

`GR R m` is the group ring of `ℤ/m` over a commutative ring `R`: functions `Fin m → R`, added
pointwise and multiplied by convolution, `(u * w) z = ∑ᵢ u i * w (z - i)`. It is a
`Lean.Grind.CommRing`, so `grind` can reason in it.

* `pull s u` is `z ↦ u (s z)`; for a unit `s` it is a ring automorphism. `rev u = pull (-1) u` is
  the conjugate `ū`.
* `frob`: if `R` has characteristic `p` and `c ^ p = c` for all `c : R`, then `u ^ p = pull s u`
  where `s p = 1`.
* `map φ u` applies `φ` to every coefficient of `u`; `red p` is reduction modulo `p`.
-/

namespace CyclicDifferenceSets

open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

/-! ### Finite sums in a commutative ring -/

section Sums

variable {R : Type} [CommRing R]

/-- `rsum n f = f 0 + ⋯ + f (n - 1)`. -/
def rsum : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => rsum n f + f n

@[simp] theorem rsum_zero (f : Nat → R) : rsum 0 f = 0 := rfl

theorem rsum_succ (n : Nat) (f : Nat → R) : rsum (n + 1) f = rsum n f + f n := rfl

theorem rsum_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    rsum n f = rsum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, rsum_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem rsum_add (n : Nat) (f g : Nat → R) :
    rsum n (fun i => f i + g i) = rsum n f + rsum n g := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; grind

theorem rsum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    rsum n (fun i => c * f i) = c * rsum n f := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, ih]; grind

theorem rsum_mul_right (n : Nat) (c : R) (f : Nat → R) :
    rsum n (fun i => f i * c) = rsum n f * c := by
  induction n with
  | zero => simp only [rsum_zero]; grind
  | succ n ih => rw [rsum_succ, rsum_succ, ih]; grind

theorem rsum_const_zero (n : Nat) : rsum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, ih]; grind

theorem rsum_comm (m n : Nat) (f : Nat → Nat → R) :
    rsum m (fun i => rsum n (fun j => f i j)) = rsum n (fun j => rsum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [rsum_zero]; exact (rsum_const_zero n).symm
  | succ m ih => rw [rsum_succ, ih, ← rsum_add]; rfl

theorem rsum_delta (m a : Nat) (h : Nat → R) (ha : a < m) :
    rsum m (fun i => if i = a then h i else 0) = h a := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [rsum_succ]
    by_cases hm : a = m
    · subst hm
      have : rsum a (fun i => if i = a then h i else 0) = 0 :=
        (rsum_congr (fun i hi => by simp only [show i ≠ a by omega, ↓reduceIte])).trans
          (rsum_const_zero a)
      rw [this]; simp only [↓reduceIte]; grind
    · rw [ih (by omega)]
      simp only [show m ≠ a by omega, ↓reduceIte]; grind

theorem rsum_perm (m : Nat) (σ τ : Nat → Nat) (f : Nat → R)
    (hσ : ∀ i, i < m → σ i < m) (hτ : ∀ j, j < m → τ j < m)
    (hστ : ∀ j, j < m → σ (τ j) = j) (hτσ : ∀ i, i < m → τ (σ i) = i) :
    rsum m (fun i => f (σ i)) = rsum m f := by
  have h1 : ∀ i, i < m → f (σ i) = rsum m (fun j => if j = σ i then f j else 0) :=
    fun i hi => (rsum_delta m (σ i) f (hσ i hi)).symm
  rw [rsum_congr h1, rsum_comm m m (fun i j => if j = σ i then f j else 0)]
  apply rsum_congr
  intro j hj
  have h2 : ∀ i, i < m → (if j = σ i then f j else 0) = (if i = τ j then f j else 0) := by
    intro i hi
    by_cases h : i = τ j
    · subst h; rw [hστ j hj]; simp
    · have h' : j ≠ σ i := fun e => h (by rw [e, hτσ i hi])
      simp [h, h']
  rw [rsum_congr h2]
  exact rsum_delta m (τ j) (fun _ => f j) (hτ j hj)

end Sums

/-- Sums of natural numbers map to sums in any commutative ring. -/
theorem rsum_map {R : Type} [CommRing R] (φ : Nat → R) (h0 : φ 0 = 0)
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (n : Nat) (f : Nat → Nat) :
    φ (sumTo n f) = rsum n (fun i => φ (f i)) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [sumTo_succ, rsum_succ, hadd, ih]

theorem rsum_natCast (n : Nat) (f : Nat → Nat) :
    rsum n (fun i => (f i : Int)) = (sumTo n f : Int) :=
  (rsum_map (fun k : Nat => (k : Int)) rfl (fun a b => Int.natCast_add a b) n f).symm

/-! ### Sums over ℤ/m -/

section FinSums

variable {R : Type} [CommRing R] {m : Nat} [NeZero m]

/-- The sum of `f` over ℤ/m. -/
def fsum (f : Fin m → R) : R := rsum m (fun i => f (Fin.ofNat m i))

theorem ofNat_val (x : Fin m) : Fin.ofNat m x.val = x := by
  ext; simp [Fin.ofNat, Nat.mod_eq_of_lt x.isLt]

theorem fsum_congr {f g : Fin m → R} (h : ∀ z, f z = g z) : fsum f = fsum g := by
  unfold fsum; exact rsum_congr (fun i _ => h _)

theorem fsum_add (f g : Fin m → R) : fsum (fun i => f i + g i) = fsum f + fsum g :=
  rsum_add m _ _

theorem fsum_mul_left (c : R) (f : Fin m → R) : fsum (fun i => c * f i) = c * fsum f :=
  rsum_mul_left m c _

theorem fsum_mul_right (c : R) (f : Fin m → R) : fsum (fun i => f i * c) = fsum f * c :=
  rsum_mul_right m c _

theorem fsum_comm (f : Fin m → Fin m → R) :
    fsum (fun i => fsum (fun j => f i j)) = fsum (fun j => fsum (fun i => f i j)) :=
  rsum_comm m m _

theorem fsum_delta (a : Fin m) (h : Fin m → R) :
    fsum (fun i => if i = a then h i else 0) = h a := by
  unfold fsum
  have e : ∀ i, i < m → (if Fin.ofNat m i = a then h (Fin.ofNat m i) else 0) =
      (if i = a.val then h (Fin.ofNat m i) else 0) := by
    intro i hi
    have : (Fin.ofNat m i = a) ↔ i = a.val := by
      constructor
      · intro e; rw [← e]; simp [Fin.ofNat, Nat.mod_eq_of_lt hi]
      · intro e; subst e; exact ofNat_val a
    by_cases h' : i = a.val <;> simp [h', this]
  rw [rsum_congr e, rsum_delta m a.val (fun i => h (Fin.ofNat m i)) a.isLt, ofNat_val]

/-- A sum over ℤ/m is unchanged by a permutation. -/
theorem fsum_perm (σ τ : Fin m → Fin m) (h1 : ∀ i, τ (σ i) = i) (h2 : ∀ j, σ (τ j) = j)
    (f : Fin m → R) : fsum (fun i => f (σ i)) = fsum f := by
  unfold fsum
  have e : ∀ i, i < m → f (σ (Fin.ofNat m i)) =
      (fun j => f (Fin.ofNat m j)) ((σ (Fin.ofNat m i)).val) := by
    intro i _; simp only [ofNat_val]
  rw [rsum_congr e]
  refine rsum_perm m (fun i => (σ (Fin.ofNat m i)).val) (fun j => (τ (Fin.ofNat m j)).val)
    (fun j => f (Fin.ofNat m j)) ?_ ?_ ?_ ?_
  · intro i _; exact (σ _).isLt
  · intro j _; exact (τ _).isLt
  · intro j hj
    show (σ (Fin.ofNat m (τ (Fin.ofNat m j)).val)).val = j
    rw [ofNat_val, h2]; simp [Fin.ofNat, Nat.mod_eq_of_lt hj]
  · intro i hi
    show (τ (Fin.ofNat m (σ (Fin.ofNat m i)).val)).val = i
    rw [ofNat_val, h1]; simp [Fin.ofNat, Nat.mod_eq_of_lt hi]

theorem fsum_shift (a : Fin m) (f : Fin m → R) : fsum (fun i => f (i + a)) = fsum f :=
  fsum_perm (fun i => i + a) (fun j => j - a) (by intro i; grind) (by intro j; grind) f

theorem fsum_reflect (a : Fin m) (f : Fin m → R) : fsum (fun i => f (a - i)) = fsum f :=
  fsum_perm (fun i => a - i) (fun j => a - j) (by intro i; grind) (by intro j; grind) f

theorem fsum_unit (s s' : Fin m) (h : s' * s = 1) (f : Fin m → R) :
    fsum (fun i => f (s * i)) = fsum f :=
  fsum_perm (fun i => s * i) (fun j => s' * j) (by intro i; grind) (by intro j; grind) f

end FinSums

/-! ### The group ring -/

/-- The group ring of ℤ/m over `R`. -/
structure GR (R : Type) (m : Nat) where
  val : Fin m → R

namespace GR

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {m : Nat} [NeZero m]

omit [CommRing R] [NeZero m] in
@[ext] theorem ext {u w : GR R m} (h : ∀ z, u.val z = w.val z) : u = w := by
  cases u; cases w; congr; funext z; exact h z

/-- The constant `c`, that is `c` times the identity element. -/
def C (c : R) : GR R m := ⟨fun z => if z = 0 then c else 0⟩

/-- `c` times the group element `a`. -/
def mono (c : R) (a : Fin m) : GR R m := ⟨fun z => if z = a then c else 0⟩

instance : Add (GR R m) := ⟨fun u w => ⟨fun z => u.val z + w.val z⟩⟩
instance : Neg (GR R m) := ⟨fun u => ⟨fun z => -u.val z⟩⟩
instance : Sub (GR R m) := ⟨fun u w => ⟨fun z => u.val z - w.val z⟩⟩
instance : Mul (GR R m) := ⟨fun u w => ⟨fun z => fsum (fun i => u.val i * w.val (z - i))⟩⟩
instance : NatCast (GR R m) := ⟨fun n => C (n : R)⟩
instance : IntCast (GR R m) := ⟨fun n => C (n : R)⟩
instance (n : Nat) : OfNat (GR R m) n := ⟨C (OfNat.ofNat n)⟩
instance : SMul Nat (GR R m) := ⟨fun n u => (n : GR R m) * u⟩
instance : SMul Int (GR R m) := ⟨fun n u => (n : GR R m) * u⟩

def npow (u : GR R m) : Nat → GR R m
  | 0 => 1
  | n + 1 => npow u n * u

instance : HPow (GR R m) Nat (GR R m) := ⟨npow⟩

@[simp] theorem add_val (u w : GR R m) (z : Fin m) : (u + w).val z = u.val z + w.val z := rfl
@[simp] theorem neg_val (u : GR R m) (z : Fin m) : (-u).val z = -u.val z := rfl
@[simp] theorem sub_val (u w : GR R m) (z : Fin m) : (u - w).val z = u.val z - w.val z := rfl
theorem mul_val (u w : GR R m) (z : Fin m) :
    (u * w).val z = fsum (fun i => u.val i * w.val (z - i)) := rfl
@[simp] theorem C_val (c : R) (z : Fin m) : (C c : GR R m).val z = if z = 0 then c else 0 := rfl
@[simp] theorem mono_val (c : R) (a z : Fin m) :
    (mono c a : GR R m).val z = if z = a then c else 0 := rfl
theorem ofNat_def (n : Nat) : (OfNat.ofNat n : GR R m) = C (OfNat.ofNat n) := rfl
theorem natCast_def (n : Nat) : ((n : Nat) : GR R m) = C (n : R) := rfl
theorem intCast_def (n : Int) : ((n : Int) : GR R m) = C (n : R) := rfl
theorem pow_zero' (u : GR R m) : u ^ 0 = 1 := rfl
theorem pow_succ' (u : GR R m) (n : Nat) : u ^ (n + 1) = u ^ n * u := rfl

/-- Multiplying by a constant is pointwise. -/
theorem C_mul_val (c : R) (u : GR R m) (z : Fin m) : (C c * u).val z = c * u.val z := by
  rw [mul_val]
  have : ∀ i, (C c : GR R m).val i * u.val (z - i) = if i = 0 then c * u.val z else 0 := by
    intro i; by_cases h : i = 0
    · subst h; simp; grind
    · simp [h]; grind
  rw [fsum_congr this, fsum_delta]

theorem mul_C_val (u : GR R m) (c : R) (z : Fin m) : (u * C c).val z = u.val z * c := by
  rw [mul_val]
  have : ∀ i, u.val i * (C c : GR R m).val (z - i) = if i = z then u.val z * c else 0 := by
    intro i; by_cases h : i = z
    · subst h; simp
    · have : z - i ≠ 0 := by intro e; apply h; grind
      simp [h, this]; grind
  rw [fsum_congr this, fsum_delta]

theorem mul_comm' (u w : GR R m) : u * w = w * u := by
  ext z
  rw [mul_val, mul_val, ← fsum_reflect z (fun i => w.val i * u.val (z - i))]
  apply fsum_congr; intro i
  have : z - (z - i) = i := by grind
  rw [this]; grind

theorem mul_assoc' (u w x : GR R m) : u * w * x = u * (w * x) := by
  ext z
  simp only [mul_val]
  -- ∑ᵢ (∑ⱼ u j w (i - j)) x (z - i) = ∑ⱼ u j ∑ᵢ w (i - j) x (z - i)
  rw [fsum_congr (fun i =>
      (fsum_mul_right (x.val (z - i)) (fun j => u.val j * w.val (i - j))).symm),
    fsum_comm]
  apply fsum_congr; intro j
  rw [← fsum_mul_left]
  rw [← fsum_shift j]
  apply fsum_congr; intro l
  have e1 : l + j - j = l := by grind
  have e2 : z - (l + j) = z - j - l := by grind
  rw [e1, e2]; grind

theorem left_distrib' (u w x : GR R m) : u * (w + x) = u * w + u * x := by
  ext z
  simp only [mul_val, add_val]
  rw [← fsum_add]; apply fsum_congr; intro i; grind

theorem zero_mul' (u : GR R m) : 0 * u = 0 := by
  ext z
  rw [ofNat_def, C_mul_val]; simp; grind

theorem mul_one' (u : GR R m) : u * 1 = u := by
  ext z; rw [ofNat_def, mul_C_val]; grind

instance instCommRing : CommRing (GR R m) where
  add_zero u := by ext z; simp [ofNat_def]; grind
  add_comm u w := by ext z; simp; grind
  add_assoc u w x := by ext z; simp; grind
  mul_assoc := mul_assoc'
  mul_one := mul_one'
  one_mul u := by rw [mul_comm', mul_one']
  right_distrib u w x := by rw [mul_comm', left_distrib', mul_comm' x, mul_comm' x]
  mul_zero u := by rw [mul_comm', zero_mul']
  left_distrib := left_distrib'
  zero_mul := zero_mul'
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    ext z; simp [ofNat_def]; split
    · exact Semiring.ofNat_succ n
    · grind
  ofNat_eq_natCast n := by
    rw [ofNat_def, natCast_def]; congr 1; exact Semiring.ofNat_eq_natCast n
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel u := by ext z; simp [ofNat_def]; grind
  sub_eq_add_neg u w := by ext z; simp; grind
  neg_zsmul i u := by
    show ((-i : Int) : GR R m) * u = -(((i : Int) : GR R m) * u)
    ext z; rw [intCast_def, intCast_def, C_mul_val]; simp [C_mul_val]; grind
  zsmul_natCast_eq_nsmul n u := by
    show (((n : Int) : Int) : GR R m) * u = ((n : Nat) : GR R m) * u
    rw [intCast_def, natCast_def]; congr 2; exact Ring.intCast_natCast n
  intCast_ofNat n := by
    rw [intCast_def, ofNat_def]; congr 1; exact Ring.intCast_ofNat n
  intCast_neg i := by
    ext z; rw [intCast_def, intCast_def]; simp; split
    · exact Ring.intCast_neg i
    · grind
  mul_comm := mul_comm'

instance instIsCharP {p : Nat} [IsCharP R p] : IsCharP (GR R m) p :=
  IsCharP.mk' p (GR R m) (by
    intro x
    rw [ofNat_def, show (0 : GR R m) = C (OfNat.ofNat 0) from rfl]
    constructor
    · intro h
      have := congrArg (fun u : GR R m => u.val 0) h
      simp at this
      exact (IsCharP.ofNat_eq_zero_iff p x).mp this
    · intro h
      have : (OfNat.ofNat x : R) = OfNat.ofNat 0 := (IsCharP.ofNat_ext_iff p).mpr (by simp [h])
      rw [this])

/-! ### Scaling the indices, and Frobenius -/

section Frobenius

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {m : Nat} [NeZero m]

/-- `pull s u = (z ↦ u (s z))`. -/
def pull (s : Fin m) (u : GR R m) : GR R m := ⟨fun z => u.val (s * z)⟩

@[simp] theorem pull_val (s : Fin m) (u : GR R m) (z : Fin m) : (pull s u).val z = u.val (s * z) :=
  rfl

theorem pull_add (s : Fin m) (u w : GR R m) : pull s (u + w) = pull s u + pull s w := rfl

theorem pull_mul (s s' : Fin m) (h : s' * s = 1) (u w : GR R m) :
    pull s (u * w) = pull s u * pull s w := by
  ext z
  simp only [pull_val, mul_val]
  rw [← fsum_unit s s' h (fun i => u.val i * w.val (s * z - i))]
  apply fsum_congr; intro i
  have : s * z - s * i = s * (z - i) := by grind
  simp only [this]

theorem pull_pull (s t : Fin m) (u : GR R m) : pull s (pull t u) = pull (t * s) u := by
  ext z; simp only [pull_val]; congr 1; grind

theorem pull_id (u : GR R m) : pull 1 u = u := by
  ext z; simp only [pull_val]; congr 1; grind

theorem mono_mul_mono (c d : R) (a b : Fin m) : mono c a * mono d b = mono (c * d) (a + b) := by
  ext z
  rw [mul_val]
  have : ∀ i, (mono c a : GR R m).val i * (mono d b : GR R m).val (z - i) =
      if i = a then (if z = a + b then c * d else 0) else 0 := by
    intro i
    by_cases hi : i = a
    · subst hi
      have e : (z - i = b) ↔ (z = i + b) := by constructor <;> intro e <;> grind
      by_cases hz : z = i + b
      · subst hz; simp [show i + b - i = b by grind]
      · simp [hz, e]; grind
    · simp [hi]; grind
  rw [fsum_congr this, fsum_delta]; simp

theorem pow_mul' (u : GR R m) (a b : Nat) : u ^ (a * b) = (u ^ a) ^ b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ, Semiring.pow_add, ih, pow_succ']

theorem ofNat_succ_fin (n : Nat) : Fin.ofNat m (n + 1) = Fin.ofNat m n + 1 := by
  apply Fin.ext
  show (n + 1) % m = (n % m + 1 % m) % m
  rw [Nat.add_mod]

theorem mono_pow (c : R) (a : Fin m) (n : Nat) :
    (mono c a : GR R m) ^ n = mono (c ^ n) (Fin.ofNat m n * a) := by
  induction n with
  | zero =>
    rw [pow_zero']; ext z
    simp only [ofNat_def, C_val, mono_val]
    have : Fin.ofNat m 0 * a = 0 := by
      have : Fin.ofNat m 0 = 0 := by ext; simp [Fin.ofNat]
      rw [this]; grind
    rw [this, Semiring.pow_zero]
  | succ n ih =>
    rw [pow_succ', ih, mono_mul_mono, ofNat_succ_fin, Semiring.pow_succ]
    congr 1; grind

/-- Truncation to the indices below `k`. -/
def trunc (k : Nat) (u : GR R m) : GR R m := ⟨fun z => if z.val < k then u.val z else 0⟩

theorem trunc_zero (u : GR R m) : trunc 0 u = 0 := by
  ext z; simp [trunc, ofNat_def]

theorem trunc_succ (k : Nat) (hk : k < m) (u : GR R m) :
    trunc (k + 1) u = trunc k u + mono (u.val (Fin.ofNat m k)) (Fin.ofNat m k) := by
  ext z
  simp only [trunc, add_val, mono_val]
  have e : (z = Fin.ofNat m k) ↔ z.val = k := by
    constructor
    · intro e; subst e; simp [Fin.ofNat, Nat.mod_eq_of_lt hk]
    · intro e; ext; simp [Fin.ofNat, Nat.mod_eq_of_lt hk, e]
  by_cases h1 : z.val < k
  · have : ¬ z.val = k := by omega
    simp [h1, show z.val < k + 1 by omega, e, this]; grind
  · by_cases h2 : z.val = k
    · have hz : z = Fin.ofNat m k := e.mpr h2
      simp [h2, e]; rw [← hz]; grind
    · simp [h1, h2, e, show ¬ z.val < k + 1 by omega]; grind

theorem trunc_all (u : GR R m) : trunc m u = u := by
  ext z; simp [trunc]

/-- Frobenius: if `(a + b) ^ p = a ^ p + b ^ p` and `c ^ p = c` on `R`, then `u ^ p` is `u` with
its indices multiplied by `p`. -/
theorem frob {p : Nat} (hp : 1 ≤ p) (s : Fin m) (hs : s * Fin.ofNat m p = 1)
    (hadd : ∀ a b : GR R m, (a + b) ^ p = a ^ p + b ^ p) (hc : ∀ c : R, c ^ p = c)
    (u : GR R m) : u ^ p = pull s u := by
  have h0 : (0 : GR R m) ^ p = 0 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [pow_succ']; grind
  have hmono : ∀ (c : R) (a : Fin m), (mono c a : GR R m) ^ p = pull s (mono c a) := by
    intro c a
    rw [mono_pow, hc]
    ext z
    simp only [mono_val, pull_val]
    have : (z = Fin.ofNat m p * a) ↔ (s * z = a) := by
      constructor
      · intro e; subst e; grind
      · intro e; subst e; grind
    by_cases hz : z = Fin.ofNat m p * a <;> simp [hz] <;> grind
  have key : ∀ k, k ≤ m → trunc k u ^ p = pull s (trunc k u) := by
    intro k
    induction k with
    | zero => intro _; rw [trunc_zero, h0]; ext z; simp [ofNat_def]
    | succ k ih =>
      intro hk
      rw [trunc_succ k (by omega), hadd, ih (by omega), hmono, pull_add]
  rw [← trunc_all u]
  exact key m (Nat.le_refl m)

theorem frob_iter {p : Nat} (s : Fin m) (hfrob : ∀ u : GR R m, u ^ p = pull s u) (u : GR R m) :
    ∀ j : Nat, u ^ (p ^ j) = pull (s ^ j) u
  | 0 => by
    rw [Nat.pow_zero, Semiring.pow_zero, pull_id]
    show u ^ (0 + 1) = u
    rw [pow_succ', pow_zero']; grind
  | j + 1 => by
    rw [Nat.pow_succ, pow_mul', frob_iter s hfrob u j, hfrob, pull_pull, Semiring.pow_succ]

end Frobenius

/-! ### Coefficient maps -/

section Maps

set_option linter.unusedSectionVars false

variable {R S : Type} [CommRing R] [CommRing S] {m : Nat} [NeZero m]

theorem rsum_hom (φ : R → S) (h0 : φ 0 = 0) (hadd : ∀ a b, φ (a + b) = φ a + φ b) (n : Nat)
    (f : Nat → R) : φ (rsum n f) = rsum n (fun i => φ (f i)) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [rsum_succ, rsum_succ, hadd, ih]

/-- Apply `φ` to every coefficient. -/
def map (φ : R → S) (u : GR R m) : GR S m := ⟨fun z => φ (u.val z)⟩

@[simp] theorem map_val (φ : R → S) (u : GR R m) (z : Fin m) : (map φ u).val z = φ (u.val z) := rfl

theorem map_mul (φ : R → S) (h0 : φ 0 = 0) (hadd : ∀ a b, φ (a + b) = φ a + φ b)
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (u w : GR R m) :
    map φ (u * w) = map φ u * map φ w := by
  ext z
  simp only [map_val, mul_val, fsum]
  rw [rsum_hom φ h0 hadd]
  exact rsum_congr (fun i _ => hmul _ _)

end Maps

/-! ### Deciding equalities -/

section Decide

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {m : Nat} [NeZero m]

instance [DecidableEq R] : DecidableEq (GR R m) := fun u w =>
  decidable_of_iff (∀ z, u.val z = w.val z) ⟨fun h => GR.ext h, fun h _ => h ▸ rfl⟩

theorem zero_val (z : Fin m) : (0 : GR R m).val z = 0 := by
  simp [ofNat_def]

end Decide

/-! ### Conjugation, and reduction modulo `p` -/

section Conj

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {m : Nat} [NeZero m]

/-- `ū`, that is `z ↦ u (-z)`. -/
abbrev rev (u : GR R m) : GR R m := pull (-1) u

theorem neg_one_sq : ((-1 : Fin m) * -1) = 1 := by grind

theorem rev_mul (u w : GR R m) : rev (u * w) = rev u * rev w :=
  pull_mul (-1) (-1) neg_one_sq u w

theorem rev_add (u w : GR R m) : rev (u + w) = rev u + rev w := rfl

theorem map_rev {S : Type} [CommRing S] (φ : R → S) (u : GR R m) :
    map φ (rev u) = rev (map φ u) := rfl

end Conj

/-- Reduction modulo `p`. -/
def red (p : Nat) [NeZero p] (a : Int) : Fin p := (a : Fin p)

theorem red_zero (p : Nat) [NeZero p] : red p 0 = 0 := Ring.intCast_zero

theorem red_add (p : Nat) [NeZero p] (a b : Int) : red p (a + b) = red p a + red p b :=
  Ring.intCast_add a b

theorem red_mul (p : Nat) [NeZero p] (a b : Int) : red p (a * b) = red p a * red p b :=
  Ring.intCast_mul a b

theorem red_eq_iff (p : Nat) [NeZero p] [IsCharP (Fin p) p] (a b : Int) :
    red p a = red p b ↔ a % p = b % p := IsCharP.intCast_ext_iff p

theorem map_red_mul (p : Nat) [NeZero p] {m : Nat} [NeZero m] (u w : GR Int m) :
    map (red p) (u * w) = map (red p) u * map (red p) w :=
  map_mul (red p) (red_zero p) (red_add p) (red_mul p) u w

end GR

end CyclicDifferenceSets

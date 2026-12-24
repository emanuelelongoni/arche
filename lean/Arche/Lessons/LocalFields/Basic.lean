import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Local fields

The definition of the atom `nt.local-fields.field`.

**Data and laws.** The valuation `v : AddValuation K (WithTop ℤ)` is *data*. It is always handed over
explicitly and is never found by instance search, so that several fields, and several valuations on
one field, can be compared without clashes. The predicate `IsLocalField v` is a proposition: `v`
takes the value `1`, `K` is complete for `v`, and the residue field is finite.

* `𝒪 v` is the ring of integers, a subring of `K`, and `𝔭 v` its maximal ideal.
* `Res v = 𝒪 v ⧸ 𝔭 v` is the residue field `k`; it is a `Field` for every `v`.
* `resCard v` is the number `q` and `resChar v` the number `p`.
* `IsUnif v π` says that `π` is a uniformiser.
* `ToInf a` says that the values `a n` tend to infinity, and `Conv v x y` that `x n → y`.
* `ord v x : ℤ` is the value of `x` as an integer, for `x ≠ 0`.
-/

namespace Arche.Lessons.LocalFields.Basic

open Polynomial

variable {K : Type*} [Field K]

/-! ### Values -/

/-- The value of `x` as an integer; it is `0` for `x = 0`. -/
noncomputable def ord (v : AddValuation K (WithTop ℤ)) (x : K) : ℤ := (v x).untopD 0

section Values

variable (v : AddValuation K (WithTop ℤ))

theorem coe_ord {x : K} (hx : x ≠ 0) : ((ord v x : ℤ) : WithTop ℤ) = v x := by
  have h : v x ≠ ⊤ := (v.ne_top_iff).2 hx
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 h
  simp [ord, ← hm]

theorem exists_int {x : K} (hx : x ≠ 0) : ∃ m : ℤ, v x = m := ⟨ord v x, (coe_ord v hx).symm⟩

theorem ne_zero_of_eq {x : K} {m : ℤ} (h : v x = m) : x ≠ 0 := by
  rintro rfl
  rw [v.map_zero] at h
  exact WithTop.top_ne_coe h

theorem ord_eq {x : K} {m : ℤ} (h : v x = m) : ord v x = m := by simp [ord, h]

theorem ord_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : ord v (x * y) = ord v x + ord v y := by
  apply ord_eq
  rw [v.map_mul, ← coe_ord v hx, ← coe_ord v hy]; rfl

@[simp] theorem ord_one : ord v 1 = 0 := ord_eq v (by simp)

theorem ord_inv {x : K} (hx : x ≠ 0) : ord v x⁻¹ = -ord v x := by
  have h := ord_mul v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, ord_one] at h
  omega

theorem ord_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : ord v (x / y) = ord v x - ord v y := by
  rw [div_eq_mul_inv, ord_mul v hx (inv_ne_zero hy), ord_inv v hy]; ring

theorem ord_pow {x : K} (hx : x ≠ 0) (n : ℕ) : ord v (x ^ n) = n * ord v x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ord_mul v (pow_ne_zero n hx) hx, ih]; push_cast; ring

theorem ord_zpow {x : K} (hx : x ≠ 0) (n : ℤ) : ord v (x ^ n) = n * ord v x := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, ord_pow v hx]
  · rw [zpow_neg, zpow_natCast, ord_inv v (pow_ne_zero m hx), ord_pow v hx]; ring

theorem ord_neg (x : K) : ord v (-x) = ord v x := by simp [ord]

theorem le_iff_ord {x : K} (hx : x ≠ 0) {m : ℤ} : (m : WithTop ℤ) ≤ v x ↔ m ≤ ord v x := by
  rw [← coe_ord v hx, WithTop.coe_le_coe]

/-- The value of a sum of two elements with different values is the smaller value. -/
theorem map_add_of_lt {x y : K} (h : v x < v y) : v (x + y) = v x := v.map_add_eq_of_lt_left h

theorem top_of_forall {a : WithTop ℤ} (h : ∀ m : ℤ, (m : WithTop ℤ) ≤ a) : a = ⊤ := by
  induction a using WithTop.recTopCoe with
  | top => rfl
  | coe a => have := WithTop.coe_le_coe.1 (h (a + 1)); omega

theorem eq_zero_of_forall {x : K} (h : ∀ m : ℤ, (m : WithTop ℤ) ≤ v x) : x = 0 :=
  (v.top_iff).1 (top_of_forall h)

theorem coe_add_le {x y : K} {m n : ℤ} (hx : (m : WithTop ℤ) ≤ v x) (hy : (n : WithTop ℤ) ≤ v y) :
    ((m + n : ℤ) : WithTop ℤ) ≤ v (x * y) := by
  rw [v.map_mul, WithTop.coe_add]; exact add_le_add hx hy

theorem coe_mul_le_pow {x : K} {m : ℤ} (hx : (m : WithTop ℤ) ≤ v x) (n : ℕ) :
    ((n * m : ℤ) : WithTop ℤ) ≤ v (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine le_trans (le_of_eq ?_) (coe_add_le v ih hx)
    congr 1; push_cast; ring

theorem one_le_of_pos {a : WithTop ℤ} (h : 0 < a) : ((1 : ℤ) : WithTop ℤ) ≤ a := by
  induction a using WithTop.recTopCoe with
  | top => exact le_top
  | coe a => exact WithTop.coe_le_coe.2 (by have := WithTop.coe_lt_coe.1 h; omega)

theorem pos_of_one_le {a : WithTop ℤ} (h : ((1 : ℤ) : WithTop ℤ) ≤ a) : 0 < a :=
  lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by norm_num)) h

end Values

/-! ### The ring of integers and the residue field -/

/-- The ring `𝒪 = {x : v x ≥ 0}` of integers. -/
def 𝒪 (v : AddValuation K (WithTop ℤ)) : Subring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [v.map_mul]; exact add_nonneg hx hy
  one_mem' := by simp [v.map_one]
  add_mem' hx hy := v.map_le_add hx hy
  zero_mem' := by simp [v.map_zero]
  neg_mem' {x} hx := by simpa [v.map_neg] using hx

/-- The ideal `𝔭 = {x : v x ≥ 1}` of `𝒪`. -/
def 𝔭 (v : AddValuation K (WithTop ℤ)) : Ideal (𝒪 v) where
  carrier := {x | ((1 : ℤ) : WithTop ℤ) ≤ v (x : K)}
  add_mem' hx hy := by simpa using v.map_le_add hx hy
  zero_mem' := by simp [v.map_zero]
  smul_mem' c x hx := by
    have h := coe_add_le v (m := 0) c.2 hx
    simpa using h

section Integers

variable (v : AddValuation K (WithTop ℤ))

theorem mem_𝒪 {x : K} : x ∈ 𝒪 v ↔ 0 ≤ v x := Iff.rfl

theorem mem_𝔭 {x : 𝒪 v} : x ∈ 𝔭 v ↔ ((1 : ℤ) : WithTop ℤ) ≤ v (x : K) := Iff.rfl

theorem mem_𝔭_iff_pos {x : 𝒪 v} : x ∈ 𝔭 v ↔ 0 < v (x : K) := ⟨pos_of_one_le, one_le_of_pos⟩

theorem not_mem_𝔭 {x : 𝒪 v} : x ∉ 𝔭 v ↔ v (x : K) = 0 := by
  rw [mem_𝔭_iff_pos, not_lt]
  exact ⟨fun h => le_antisymm h x.2, fun h => h.le⟩

/-- The units of `𝒪` are the elements of value `0`. -/
theorem isUnit_iff {x : 𝒪 v} : IsUnit x ↔ v (x : K) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : v ((u : 𝒪 v) : K) + v (((u⁻¹ : (𝒪 v)ˣ) : 𝒪 v) : K) = 0 := by
      rw [← v.map_mul, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, v.map_one]
    refine le_antisymm ?_ (u : 𝒪 v).2
    rw [← h]
    exact le_add_of_nonneg_right ((u⁻¹ : (𝒪 v)ˣ) : 𝒪 v).2
  · intro h
    have h0 : (x : K) ≠ 0 := ne_zero_of_eq v (m := 0) h
    have h1 : v (x : K)⁻¹ = 0 := by
      rw [← coe_ord v (inv_ne_zero h0), ord_inv v h0, ord_eq v (m := 0) h]; rfl
    exact IsUnit.of_mul_eq_one ⟨(x : K)⁻¹, h1.ge⟩ (Subtype.ext (mul_inv_cancel₀ h0))

theorem isUnit_iff_not_mem {x : 𝒪 v} : IsUnit x ↔ x ∉ 𝔭 v := by rw [isUnit_iff, not_mem_𝔭]

instance 𝔭_isMaximal : (𝔭 v).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x _ hx hxJ => ?_⟩
  · exact (isUnit_iff_not_mem v).1 isUnit_one h
  · obtain ⟨u, rfl⟩ := (isUnit_iff_not_mem v).2 hx
    simpa using J.mul_mem_left ((u⁻¹ : (𝒪 v)ˣ) : 𝒪 v) hxJ

/-- The residue field `k = 𝒪 / 𝔭`. -/
abbrev Res : Type _ := 𝒪 v ⧸ 𝔭 v

noncomputable instance : Field (Res v) := Ideal.Quotient.field (𝔭 v)

/-- The class of an integer in the residue field. -/
abbrev red : 𝒪 v →+* Res v := Ideal.Quotient.mk (𝔭 v)

theorem red_surjective : Function.Surjective (red v) := Ideal.Quotient.mk_surjective

theorem red_eq_zero {x : 𝒪 v} : red v x = 0 ↔ x ∈ 𝔭 v := Ideal.Quotient.eq_zero_iff_mem

theorem red_eq {x y : 𝒪 v} : red v x = red v y ↔ x - y ∈ 𝔭 v := Ideal.Quotient.eq

/-- The number `q` of elements of the residue field. -/
noncomputable def resCard : ℕ := Nat.card (Res v)

/-- The characteristic `p` of the residue field. -/
noncomputable def resChar : ℕ := ringChar (Res v)

/-- A uniformiser is an element of value `1`. -/
def IsUnif (π : K) : Prop := v π = ((1 : ℤ) : WithTop ℤ)

end Integers

/-! ### Limits -/

/-- The values `a n` tend to infinity. -/
def ToInf (a : ℕ → WithTop ℤ) : Prop := ∀ m : ℤ, ∃ N, ∀ n, N ≤ n → (m : WithTop ℤ) ≤ a n

/-- `x n → y`, that is, `v (y - x n) → ∞`. -/
def Conv (v : AddValuation K (WithTop ℤ)) (x : ℕ → K) (y : K) : Prop := ToInf fun n => v (y - x n)

/-- **Local fields** (`nt.local-fields.field`): the valuation `v` takes the value `1`, the field is
complete, and the residue field is finite. -/
structure IsLocalField (v : AddValuation K (WithTop ℤ)) : Prop where
  exists_one : ∃ x, v x = ((1 : ℤ) : WithTop ℤ)
  complete : ∀ x : ℕ → K, ToInf (fun n => v (x (n + 1) - x n)) → ∃ y, Conv v x y
  finite_res : Finite (Res v)

section Limits

variable {v : AddValuation K (WithTop ℤ)}

theorem ToInf.mono {a b : ℕ → WithTop ℤ} (h : ToInf a) (hab : ∀ n, a n ≤ b n) : ToInf b :=
  fun m => (h m).imp fun _ hN n hn => (hN n hn).trans (hab n)

theorem ToInf.comp {a : ℕ → WithTop ℤ} (h : ToInf a) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ToInf fun n => a (φ n) := fun m => (h m).imp fun _ hN n hn => hN _ (hn.trans (hφ.id_le n))

theorem toInf_of_le {a : ℕ → WithTop ℤ} (h : ∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤ a n) : ToInf a :=
  fun m => ⟨m.toNat, fun n hn => le_trans (WithTop.coe_le_coe.2 (by omega)) (h n)⟩

theorem conv_iff_sub {x : ℕ → K} {y : K} : Conv v x y ↔ ToInf fun n => v (x n - y) := by
  simp only [Conv, v.map_sub_swap y]

theorem conv_const (y : K) : Conv v (fun _ => y) y := fun m => ⟨0, fun n _ => by simp⟩

theorem Conv.comp {x : ℕ → K} {y : K} (h : Conv v x y) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Conv v (fun n => x (φ n)) y := ToInf.comp h hφ

theorem Conv.add {x x' : ℕ → K} {y y' : K} (h : Conv v x y) (h' : Conv v x' y') :
    Conv v (fun n => x n + x' n) (y + y') := by
  intro m
  obtain ⟨N, hN⟩ := h m
  obtain ⟨N', hN'⟩ := h' m
  refine ⟨max N N', fun n hn => ?_⟩
  have := v.map_le_add (hN n (le_of_max_le_left hn)) (hN' n (le_of_max_le_right hn))
  convert this using 2; ring

theorem Conv.neg {x : ℕ → K} {y : K} (h : Conv v x y) : Conv v (fun n => -x n) (-y) := by
  intro m
  obtain ⟨N, hN⟩ := h m
  refine ⟨N, fun n hn => ?_⟩
  have := (hN n hn).trans (v.map_neg _).ge
  convert this using 2; ring

theorem Conv.sub {x x' : ℕ → K} {y y' : K} (h : Conv v x y) (h' : Conv v x' y') :
    Conv v (fun n => x n - x' n) (y - y') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem exists_le_val (x : K) : ∃ m : ℤ, (m : WithTop ℤ) ≤ v x := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · exact ⟨ord v x, (coe_ord v hx).le⟩

/-- A lower bound for the values of almost all members passes to the limit. -/
theorem Conv.le_val {x : ℕ → K} {y : K} (h : Conv v x y) {m : ℤ} {M : ℕ}
    (hm : ∀ n, M ≤ n → (m : WithTop ℤ) ≤ v (x n)) : (m : WithTop ℤ) ≤ v y := by
  obtain ⟨N, hN⟩ := h m
  have := v.map_le_add (hN (max N M) (le_max_left _ _)) (hm (max N M) (le_max_right _ _))
  simpa using this

theorem Conv.nonneg {x : ℕ → K} {y : K} (h : Conv v x y) (hm : ∀ n, 0 ≤ v (x n)) : 0 ≤ v y :=
  h.le_val (m := 0) (M := 0) fun n _ => hm n

/-- The members of a convergent sequence have, from some point on, values that are bounded below. -/
theorem Conv.bounded {x : ℕ → K} {y : K} (h : Conv v x y) :
    ∃ m : ℤ, ∃ N, ∀ n, N ≤ n → (m : WithTop ℤ) ≤ v (x n) := by
  obtain ⟨m, hm⟩ := exists_le_val (v := v) y
  obtain ⟨N, hN⟩ := h m
  refine ⟨m, N, fun n hn => ?_⟩
  have := v.map_le_sub hm (hN n hn)
  simpa using this

theorem Conv.mul {x x' : ℕ → K} {y y' : K} (h : Conv v x y) (h' : Conv v x' y') :
    Conv v (fun n => x n * x' n) (y * y') := by
  intro m
  obtain ⟨b, B, hb⟩ := h.bounded
  obtain ⟨c, hc⟩ := exists_le_val (v := v) y'
  obtain ⟨N, hN⟩ := h (m - c)
  obtain ⟨N', hN'⟩ := h' (m - b)
  refine ⟨max B (max N N'), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  have h1 := coe_add_le v (hN n hn.2.1) hc
  have h2 := coe_add_le v (hb n hn.1) (hN' n hn.2.2)
  rw [sub_add_cancel] at h1
  rw [add_sub_cancel] at h2
  convert v.map_le_add h1 h2 using 2; ring

theorem Conv.const_mul {x : ℕ → K} {y : K} (c : K) (h : Conv v x y) :
    Conv v (fun n => c * x n) (c * y) := (conv_const c).mul h

theorem Conv.pow {x : ℕ → K} {y : K} (h : Conv v x y) (k : ℕ) :
    Conv v (fun n => x n ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using conv_const (1 : K)
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem Conv.sum {ι : Type*} (s : Finset ι) {x : ι → ℕ → K} {y : ι → K}
    (h : ∀ i ∈ s, Conv v (x i) (y i)) :
    Conv v (fun n => ∑ i ∈ s, x i n) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using conv_const (0 : K)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem Conv.prod {ι : Type*} (s : Finset ι) {x : ι → ℕ → K} {y : ι → K}
    (h : ∀ i ∈ s, Conv v (x i) (y i)) :
    Conv v (fun n => ∏ i ∈ s, x i n) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using conv_const (1 : K)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

/-- Polynomials are continuous. -/
theorem Conv.eval {x : ℕ → K} {y : K} (h : Conv v x y) (f : K[X]) :
    Conv v (fun n => f.eval (x n)) (f.eval y) := by
  simp only [Polynomial.eval_eq_sum_range]
  exact Conv.sum _ fun i _ => (h.pow i).const_mul _

/-- A sequence has at most one limit. -/
theorem Conv.unique {x : ℕ → K} {y y' : K} (h : Conv v x y) (h' : Conv v x y') : y = y' := by
  have h0 : Conv v (fun _ => (0 : K)) (y - y') := by simpa using h.sub h'
  refine sub_eq_zero.1 (eq_zero_of_forall v fun m => ?_)
  obtain ⟨N, hN⟩ := h0 m
  simpa using hN N le_rfl

/-- If the values of the members tend to infinity, the limit is `0`. -/
theorem Conv.eq_zero {x : ℕ → K} {y : K} (h : Conv v x y) (hx : ToInf fun n => v (x n)) : y = 0 :=
  h.unique (conv_iff_sub.2 (by simpa using hx))

/-- If `x n → y ≠ 0`, then `v (x n) = v y` from some point on. -/
theorem Conv.eventually_val_eq {x : ℕ → K} {y : K} (h : Conv v x y) (hy : y ≠ 0) :
    ∃ N, ∀ n, N ≤ n → v (x n) = v y := by
  obtain ⟨N, hN⟩ := h (ord v y + 1)
  refine ⟨N, fun n hn => ?_⟩
  refine v.map_eq_of_lt_sub (lt_of_lt_of_le ?_ ((hN n hn).trans (v.map_sub_swap _ _).le))
  rw [← coe_ord v hy]
  exact WithTop.coe_lt_coe.2 (by omega)

/-- If all differences `x (n+1) - x n` with `n ≥ N` have at least the value `m`, then so have all
differences `x n - x N`. -/
theorem le_val_sub {x : ℕ → K} {m : ℤ} {N : ℕ}
    (h : ∀ n, N ≤ n → (m : WithTop ℤ) ≤ v (x (n + 1) - x n)) {n : ℕ} (hn : N ≤ n) :
    (m : WithTop ℤ) ≤ v (x n - x N) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih => simpa using v.map_le_add (h n hn) ih

theorem Conv.le_val_sub {x : ℕ → K} {y : K} (hy : Conv v x y) {m : ℤ} {N : ℕ}
    (h : ∀ n, N ≤ n → (m : WithTop ℤ) ≤ v (x (n + 1) - x n)) :
    (m : WithTop ℤ) ≤ v (y - x N) :=
  (hy.sub (conv_const (x N))).le_val (M := N) fun _ hn => Basic.le_val_sub h hn

end Limits

/-! ### First consequences of the definition -/

section LocalField

variable {v : AddValuation K (WithTop ℤ)} {π : K}

theorem IsUnif.ne_zero (h : IsUnif v π) : π ≠ 0 := ne_zero_of_eq v h

theorem IsUnif.ord_eq_one (h : IsUnif v π) : ord v π = 1 := ord_eq v h

theorem IsUnif.val_zpow (h : IsUnif v π) (m : ℤ) : v (π ^ m) = m := by
  rw [← coe_ord v (zpow_ne_zero m h.ne_zero), ord_zpow v h.ne_zero, h.ord_eq_one, mul_one]

theorem IsUnif.val_pow (h : IsUnif v π) (m : ℕ) : v (π ^ m) = ((m : ℤ) : WithTop ℤ) := by
  simpa using h.val_zpow m

theorem IsUnif.mem_𝒪 (h : IsUnif v π) : π ∈ 𝒪 v := by
  rw [Basic.mem_𝒪, h]; exact WithTop.coe_le_coe.2 (by norm_num)

/-- Division by a power of a uniformiser. -/
theorem IsUnif.le_iff (h : IsUnif v π) {m : ℤ} {x : K} :
    (m : WithTop ℤ) ≤ v x ↔ 0 ≤ v (π ^ (-m) * x) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← coe_ord v (mul_ne_zero (zpow_ne_zero _ h.ne_zero) hx),
      ord_mul v (zpow_ne_zero _ h.ne_zero) hx, ord_zpow v h.ne_zero, h.ord_eq_one, ← coe_ord v hx,
      WithTop.coe_le_coe, WithTop.coe_nonneg]
    omega

/-- Every nonzero element is `π ^ m` times an element of value `0`. -/
theorem IsUnif.exists_unit (h : IsUnif v π) {x : K} (hx : x ≠ 0) :
    ∃ u : K, v u = 0 ∧ x = π ^ (ord v x) * u := by
  refine ⟨π ^ (-ord v x) * x, ?_, ?_⟩
  · rw [← coe_ord v (mul_ne_zero (zpow_ne_zero _ h.ne_zero) hx),
      ord_mul v (zpow_ne_zero _ h.ne_zero) hx, ord_zpow v h.ne_zero, h.ord_eq_one]
    simp
  · rw [← mul_assoc, ← zpow_add₀ h.ne_zero]; simp

/-- `𝔭 ^ m = π ^ m 𝒪`. -/
theorem IsUnif.𝔭_pow_eq_span (h : IsUnif v π) (m : ℕ) :
    𝔭 v ^ m = Ideal.span {(⟨π, h.mem_𝒪⟩ : 𝒪 v) ^ m} := by
  have h1 : 𝔭 v = Ideal.span {(⟨π, h.mem_𝒪⟩ : 𝒪 v)} := by
    ext x
    rw [Ideal.mem_span_singleton', mem_𝔭, h.le_iff]
    constructor
    · intro hx
      refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
      have := h.ne_zero
      simp only [Subring.coe_mul]
      field_simp
    · rintro ⟨a, rfl⟩
      have := h.ne_zero
      have e : π ^ (-1 : ℤ) * ((a * ⟨π, h.mem_𝒪⟩ : 𝒪 v) : K) = a := by
        simp only [Subring.coe_mul]; field_simp
      rw [e]; exact a.2
  rw [h1, Ideal.span_singleton_pow]

/-- `𝔭 ^ m = {x : v x ≥ m}`. -/
theorem IsUnif.mem_𝔭_pow (h : IsUnif v π) {m : ℕ} {x : 𝒪 v} :
    x ∈ 𝔭 v ^ m ↔ ((m : ℤ) : WithTop ℤ) ≤ v (x : K) := by
  have h0 := pow_ne_zero m h.ne_zero
  rw [h.𝔭_pow_eq_span, Ideal.mem_span_singleton', h.le_iff]
  have e : π ^ (-(m : ℤ)) = (π ^ m)⁻¹ := by simp
  rw [e]
  constructor
  · rintro ⟨a, rfl⟩
    have e : (π ^ m)⁻¹ * ((a * ⟨π, h.mem_𝒪⟩ ^ m : 𝒪 v) : K) = a := by
      simp only [Subring.coe_mul, Subring.coe_pow]; field_simp
    rw [e]; exact a.2
  · intro hx
    refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, Subring.coe_pow]
    field_simp

namespace IsLocalField

variable (hv : IsLocalField v)
include hv

theorem exists_unif : ∃ π, IsUnif v π := hv.exists_one

theorem mem_𝔭_pow {m : ℕ} {x : 𝒪 v} : x ∈ 𝔭 v ^ m ↔ ((m : ℤ) : WithTop ℤ) ≤ v (x : K) :=
  hv.exists_unif.choose_spec.mem_𝔭_pow

/-- Completeness with a rate: if `v (x (n+1) - x n) ≥ n`, there is a limit `y`, and
`v (y - x n) ≥ n` for all `n`. -/
theorem exists_limit {x : ℕ → K} (h : ∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤ v (x (n + 1) - x n)) :
    ∃ y, Conv v x y ∧ ∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤ v (y - x n) := by
  obtain ⟨y, hy⟩ := hv.complete x (toInf_of_le h)
  exact ⟨y, hy, fun n => hy.le_val_sub fun k hk =>
    le_trans (WithTop.coe_le_coe.2 (by omega)) (h k)⟩

theorem one_lt_resCard : 1 < resCard v := by
  have := hv.finite_res
  exact Finite.one_lt_card

theorem resCard_pos : 0 < resCard v := hv.one_lt_resCard.le

theorem prime_resChar : (resChar v).Prime := by
  have := hv.finite_res
  have h := CharP.char_is_prime_or_zero (Res v) (ringChar (Res v))
  exact h.resolve_right (CharP.char_ne_zero_of_finite (Res v) _)

end IsLocalField

end LocalField

end Arche.Lessons.LocalFields.Basic

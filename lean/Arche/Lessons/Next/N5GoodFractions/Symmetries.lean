import Arche.Lessons.Next.N5GoodFractions.Mirror
import Arche.Lessons.Next.N5GoodFractions.SameEnd
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.OrderOfElement

/-!
The symmetries of a number (`nt.good-fractions.symmetries`). The group of all integer matrices with
the determinant `±1` is `GL (Fin 2) ℤ`. `t x k` is the complete quotient `α_k` and `a x k` the
partial quotient.
-/

namespace Arche.Lessons.Next.N5GoodFractions.Symmetries

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.NumberFieldUnits.Periodic
open Arche.Lessons.First.W8Digits.Matrix (A prod prod_right)
open Mirror (digitProduct allPos perMod)
open SameEnd (Unit2 denominator composed unit_mul fromTail)
open scoped MatrixGroups

noncomputable section

/-! ### The action and the group -/

/-- The matrix `g` carries `y` to `x`, that is, `x = (a y + b)/(c y + d)`. -/
def Carries (g : GL (Fin 2) ℤ) (y x : ℝ) : Prop :=
  x = (g 0 0 * y + g 0 1)/(g 1 0 * y + g 1 1)

lemma unit2 (g : GL (Fin 2) ℤ) : Unit2 (g 0 0) (g 0 1) (g 1 0) (g 1 1) := by
  have := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  rw [Matrix.det_fin_two] at this
  exact Int.isUnit_iff.mp this

lemma carries_one (x : ℝ) : Carries 1 x x := by simp [Carries]

lemma carries_mul {g h : GL (Fin 2) ℤ} {x y z : ℝ} (hx : Irrational x) (H : Carries h x y)
    (K : Carries g y z) : Carries (g*h) x z := by
  unfold Carries at *
  rw [H, composed (denominator hx (unit2 h))] at K
  rw [K]
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma carries_inv {g : GL (Fin 2) ℤ} {x y : ℝ} (hx : Irrational x) (H : Carries g x y) :
    Carries g⁻¹ y x := by
  have K : Carries g⁻¹ y ((g⁻¹ 0 0 * y + g⁻¹ 0 1)/(g⁻¹ 1 0 * y + g⁻¹ 1 1)) := rfl
  have L := carries_mul hx H K
  rw [inv_mul_cancel] at L
  have : (g⁻¹ 0 0 * y + g⁻¹ 0 1)/(g⁻¹ 1 0 * y + g⁻¹ 1 1) = x := by
    rw [L]; simp
  rwa [this] at K

/-- The group `G` of all matrices that fix `x`. -/
def G {x : ℝ} (h : Irrational x) : Subgroup (GL (Fin 2) ℤ) where
  carrier := {g | Carries g x x}
  one_mem' := carries_one x
  mul_mem' hg hk := carries_mul h hk hg
  inv_mem' hg := carries_inv h hg

lemma mem_G {x : ℝ} (h : Irrational x) (g : GL (Fin 2) ℤ) :
    g ∈ G h ↔ (g 0 0 * x + g 0 1)/(g 1 0 * x + g 1 1) = x := eq_comm

lemma neg_mem {x : ℝ} (h : Irrational x) {g : GL (Fin 2) ℤ} (hg : g ∈ G h) : -g ∈ G h := by
  rw [mem_G] at *
  conv_rhs => rw [← hg]
  rw [← neg_div_neg_eq]
  simp only [Units.val_neg, Matrix.neg_apply]
  push_cast
  congr 1 <;> ring

/-! ### Step 1 -/

/-- The equation of a fixed number. -/
lemma equation {x : ℝ} (h : Irrational x) {g : GL (Fin 2) ℤ} (hg : g ∈ G h) :
    ((g 1 0 : ℤ):ℝ)*x^2 + ((g 1 1 - g 0 0 : ℤ):ℝ)*x + ((-g 0 1 : ℤ):ℝ) = 0 := by
  rw [mem_G, div_eq_iff (denominator h (unit2 g))] at hg
  push_cast
  linear_combination -hg

/-- An element of `G` with `c = 0` is `1` or `-1`. -/
lemma scalar {x : ℝ} (h : Irrational x) {g : GL (Fin 2) ℤ} (hg : g ∈ G h) (c0 : g 1 0 = 0) :
    g = 1 ∨ g = -1 := by
  have E := equation h hg
  rw [c0, Int.cast_zero, zero_mul, zero_add] at E
  have ad : g 1 1 - g 0 0 = 0 := by
    by_contra ne
    have ne' : ((g 1 1 - g 0 0 : ℤ):ℝ) ≠ 0 := by exact_mod_cast ne
    refine h.ne_rational (g 0 1) (g 1 1 - g 0 0) ((eq_div_iff ne').mpr ?_)
    push_cast at E ⊢; linarith
  have b0 : g 0 1 = 0 := by
    rw [ad, Int.cast_zero, zero_mul, zero_add] at E
    have : -g 0 1 = 0 := by exact_mod_cast E
    omega
  have u := unit2 g
  unfold Unit2 at u
  rw [c0, b0, show g 1 1 = g 0 0 by omega] at u
  have s : g 0 0 = 1 ∨ g 0 0 = -1 := by
    rcases u with u | u
    · exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one (g 0 0) (by linarith))
    · nlinarith [mul_self_nonneg (g 0 0)]
  rcases s with s | s
  · left; ext i j
    fin_cases i <;> fin_cases j <;> simp [c0, b0, s, show g 1 1 = g 0 0 by omega]
  · right; ext i j
    fin_cases i <;> fin_cases j <;> simp [c0, b0, s, show g 1 1 = g 0 0 by omega]

/-- Part (a). -/
theorem trivial_group {x : ℝ} (h : Irrational x)
    (nq : ¬∃ A B C : ℤ, A ≠ 0 ∧ (A:ℝ)*x^2 + B*x + C = 0) (g : GL (Fin 2) ℤ) :
    g ∈ G h ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro hg
    refine scalar h hg ?_
    by_contra ne
    exact nq ⟨_, _, _, ne, equation h hg⟩
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact neg_mem h (one_mem _)

/-! ### Step 2: the factor of a symmetry -/

/-- The factor `λ = c x + d` by which the column `(x, 1)` is multiplied. -/
def lam (x : ℝ) (g : GL (Fin 2) ℤ) : ℝ := g 1 0 * x + g 1 1

lemma lam_mul {x : ℝ} (h : Irrational x) (g : GL (Fin 2) ℤ) {k : GL (Fin 2) ℤ} (hk : k ∈ G h) :
    lam x (g*k) = lam x g * lam x k := by
  rw [mem_G, div_eq_iff (denominator h (unit2 k))] at hk
  unfold lam
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  linear_combination (g 1 0 : ℝ)*hk

lemma lam_one (x : ℝ) : lam x 1 = 1 := by simp [lam]

lemma lam_neg (x : ℝ) (g : GL (Fin 2) ℤ) : lam x (-g) = -lam x g := by
  simp only [lam, Units.val_neg, Matrix.neg_apply]; push_cast; ring

lemma lam_inv {x : ℝ} (h : Irrational x) {g : GL (Fin 2) ℤ} (hg : g ∈ G h) :
    lam x g⁻¹ = (lam x g)⁻¹ := by
  have := lam_mul h g⁻¹ hg
  rw [inv_mul_cancel, lam_one] at this
  exact eq_inv_of_mul_eq_one_left this.symm

lemma lam_pow {x : ℝ} (h : Irrational x) {g : GL (Fin 2) ℤ} (hg : g ∈ G h) (n : ℕ) :
    lam x (g^n) = lam x g^n := by
  induction n with
  | zero => simp [lam_one]
  | succ n ih => rw [pow_succ, lam_mul h _ hg, ih, pow_succ]

/-- An element with a factor larger than one has infinite order. -/
lemma infinite_order {x : ℝ} (h : Irrational x) {g : GL (Fin 2) ℤ} (hg : g ∈ G h)
    (L : 1 < lam x g) : ¬IsOfFinOrder g := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, n0, e⟩
  have := one_lt_pow₀ L (Nat.pos_iff_ne_zero.mp n0)
  rw [← lam_pow h hg, e, lam_one] at this
  exact lt_irrefl _ this

/-- One of `±g`, `±g⁻¹` has a factor larger than one, unless `g` is `±1`. -/
lemma arrange {x : ℝ} (h : Irrational x) {g : GL (Fin 2) ℤ} (hg : g ∈ G h) :
    (g = 1 ∨ g = -1) ∨ 1 < lam x g ∨ 1 < lam x (-g) ∨ 1 < lam x g⁻¹ ∨ 1 < lam x (-g⁻¹) := by
  by_cases c0 : g 1 0 = 0
  · exact Or.inl (scalar h hg c0)
  right
  rw [lam_neg, lam_neg, lam_inv h hg]
  have c0' : ((g 1 0 : ℤ):ℝ) ≠ 0 := by exact_mod_cast c0
  have ne (m : ℤ) : lam x g ≠ m := by
    intro e
    refine h.ne_rational (m - g 1 1) (g 1 0) ((eq_div_iff c0').mpr ?_)
    unfold lam at e
    push_cast; linarith
  have n0 : lam x g ≠ 0 := by simpa using ne 0
  have n1 : lam x g ≠ 1 := by simpa using ne 1
  have n2 : lam x g ≠ -1 := by simpa using ne (-1)
  rcases lt_or_gt_of_ne n0 with s | s
  · rcases lt_or_gt_of_ne n2 with r | r
    · right; left; linarith
    · right; right; right
      rw [← inv_neg]
      exact (one_lt_inv₀ (by linarith)).mpr (by linarith)
  · rcases lt_or_gt_of_ne n1 with r | r
    · right; right; left
      exact (one_lt_inv₀ s).mpr r
    · left; exact r

/-- Step 2. If `x` is reduced and the factor is larger than one, the entries satisfy the conditions
of `nt.good-fractions.recognise`. -/
lemma entries {x z : ℝ} (h : Irrational x) (O : OtherRoot x z) (R : Reduced x z)
    {g : GL (Fin 2) ℤ} (hg : g ∈ G h) (L : 1 < lam x g) :
    1 ≤ g 1 0 ∧ 0 ≤ g 1 1 ∧ g 1 1 ≤ g 1 0 ∧
    (g 1 0 = 1 → (g 1 1 = 1 → g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1) ∧
      (g 1 1 = 0 → g 0 0 * g 1 1 - g 0 1 * g 1 0 = -1)) := by
  obtain ⟨x1, z1, z0⟩ := R
  have c0 : g 1 0 ≠ 0 := by
    intro c0
    rcases scalar h hg c0 with rfl | rfl
    · rw [lam_one] at L; exact lt_irrefl _ L
    · rw [lam_neg, lam_one] at L; linarith
  have F := otherOf c0 (equation h hg)
  rw [← otherUnique h O ⟨_, _, _, c0, F⟩] at F
  obtain ⟨sm, pr⟩ := otherSum F
  push_cast at sm pr
  -- the product of the two factors is the determinant
  have N : lam x g * (g 1 0 * z + g 1 1) =
      ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ):ℝ) := by
    unfold lam; push_cast
    linear_combination (g 1 0 : ℝ)*pr + (g 1 1 : ℝ)*sm
  have u := unit2 g
  unfold Unit2 at u
  generalize g 0 0 * g 1 1 - g 0 1 * g 1 0 = e at *
  set mu : ℝ := g 1 0 * z + g 1 1 with hmu
  have small : |mu| < 1 := by
    have h1 : lam x g * |mu| = 1 := by
      rw [← abs_of_pos (one_pos.trans L), ← abs_mul, N]
      rcases u with rfl | rfl <;> norm_num
    by_contra! H
    nlinarith
  obtain ⟨s1, s2⟩ := abs_lt.mp small
  have cp : (0:ℝ) < g 1 0 := by
    have : 0 < (g 1 0 : ℝ) * (x - z) := by
      have : (g 1 0 : ℝ) * (x - z) = lam x g - mu := by unfold lam; rw [hmu]; ring
      rw [this]; linarith
    exact (mul_pos_iff_of_pos_right (by linarith)).mp this
  have d1 : (-1:ℝ) < g 1 1 := by nlinarith
  have d2 : (g 1 1:ℝ) < g 1 0 + 1 := by nlinarith
  have cp' : 0 < g 1 0 := by exact_mod_cast cp
  have d1' : -1 < g 1 1 := by exact_mod_cast d1
  have d2' : g 1 1 < g 1 0 + 1 := by exact_mod_cast d2
  refine ⟨by omega, by omega, by omega, fun c1 => ⟨fun d1 => ?_, fun d0 => ?_⟩⟩
  · rcases u with u | u
    · exact u
    · exfalso
      rw [c1, d1] at hmu
      push_cast at hmu
      rw [u] at N; push_cast at N
      nlinarith
  · rcases u with u | u
    · exfalso
      rw [c1, d0] at hmu
      push_cast at hmu
      rw [u] at N; push_cast at N
      nlinarith
    · exact u

/-! ### Step 3: a power of the period -/

lemma prod_add (s : ℕ → ℤ) {l : ℕ} (per : ∀ k, s (k+l) = s k) (m : ℕ) :
    prod s 0 (l + m) = prod s 0 l * prod s 0 m := by
  induction m with
  | zero => simp [prod]
  | succ m ih => rw [← add_assoc, prod_right, ih, prod_right, Matrix.mul_assoc, zero_add, zero_add,
      add_comm l m, per]

lemma prod_mul (s : ℕ → ℤ) {l : ℕ} (per : ∀ k, s (k+l) = s k) (m : ℕ) :
    prod s 0 (l*m) = prod s 0 l ^ m := by
  induction m with
  | zero => simp [prod]
  | succ m ih => rw [show l*(m+1) = l + l*m by ring, prod_add s per, ih, pow_succ']

/-- The least period divides every period. -/
lemma least_dvd {s : ℕ → ℤ} {l : ℕ} (hl : IsLeast {l | 1 ≤ l ∧ ∀ k, s (k+l) = s k} l) {n : ℕ}
    (per : ∀ k, s (k+n) = s k) : l ∣ n := by
  obtain ⟨⟨l1, H⟩, least⟩ := hl
  by_contra nd
  have r1 : 1 ≤ n % l := Nat.pos_of_ne_zero fun h => nd (Nat.dvd_of_mod_eq_zero h)
  refine absurd (least ⟨r1, fun k => ?_⟩) (not_le.mpr (Nat.mod_lt n l1))
  rw [← per k, perMod H (k + n % l), perMod H (k+n)]
  congr 1
  simp

/-- The matrix of the first `l` digits, as an element of `GL₂(ℤ)`. -/
lemma period_unit (s : ℕ → ℤ) (l : ℕ) : IsUnit (prod s 0 l) := by
  induction l with
  | zero => simp [prod]
  | succ l ih =>
    rw [prod_right]
    refine ih.mul ((Matrix.isUnit_iff_isUnit_det _).mpr ?_)
    rw [A, Matrix.det_fin_two_of]; norm_num

/-- Part (b), with the remark that `η` has a factor larger than one. -/
theorem pure_group {x : ℝ} (h : Irrational x) {l : ℕ}
    (hl : IsLeast {l | 1 ≤ l ∧ ∀ k, a x (k+l) = a x k} l) {η : GL (Fin 2) ℤ}
    (hη : (η : Matrix (Fin 2) (Fin 2) ℤ) = prod (a x) 0 l) :
    η ∈ G h ∧ 1 < lam x η ∧ ∀ g, g ∈ G h ↔ ∃ k : ℤ, g = η^k ∨ g = -η^k := by
  obtain ⟨l1, per⟩ := hl.1
  -- the other root, and `x` is reduced
  obtain ⟨A, B, C, hA, e⟩ := periodicQuadratic h l1 (k₀ := 0) fun k _ => per k
  have O : OtherRoot x _ := ⟨A, B, C, hA, otherOf hA e⟩
  have R := pureReduced h O l1 per
  have ex : t x l = x := by simpa [t] using equalTails h (k₀ := 0) fun k _ => per k
  have η_mem : η ∈ G h ∧ 1 < lam x η := by
    obtain ⟨m, rfl⟩ : ∃ m, l = m+1 := ⟨l-1, by omega⟩
    rw [digitProduct] at hη
    have V := value h m
    have q1 : (1:ℝ) ≤ q x (m+1) := by exact_mod_cast (pos h m).2
    have q0 : (0:ℝ) ≤ q x m := by exact_mod_cast (pos h m).1
    rw [ex] at V
    constructor
    · rw [mem_G, hη]
      conv_rhs => rw [V]
      simp [mul_comm]
    · unfold lam
      rw [hη]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [R.1]
  -- an element with a factor larger than one is a power of `η`
  have key {g : GL (Fin 2) ℤ} (hg : g ∈ G h) (L : 1 < lam x g) : ∃ k : ℕ, g = η^k := by
    obtain ⟨c1, d0, dc, one⟩ := entries h O R hg L
    obtain ⟨n, _, -, -, -, D⟩ := Recognise.recognise c1 d0 dc (unit2 g) one R.1
      ((mem_G h g).mp hg).symm
    obtain ⟨-, ⟨e00, e10, e01, e11⟩, T⟩ := D h
    have P := pureShift T
    obtain ⟨m, hm⟩ := least_dvd hl P
    refine ⟨m, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, hη, ← prod_mul _ per, ← hm, digitProduct, e00, e10, e01, e11]
    exact Matrix.eta_fin_two _
  refine ⟨η_mem.1, η_mem.2, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · rcases arrange h hg with (rfl | rfl) | L | L | L | L
    · exact ⟨0, Or.inl (zpow_zero _).symm⟩
    · exact ⟨0, Or.inr (by rw [zpow_zero])⟩
    · obtain ⟨k, e⟩ := key hg L
      exact ⟨k, Or.inl (by rw [e, zpow_natCast])⟩
    · obtain ⟨k, e⟩ := key (neg_mem h hg) L
      exact ⟨k, Or.inr (by rw [zpow_natCast, ← e, neg_neg])⟩
    · obtain ⟨k, e⟩ := key (inv_mem hg) L
      exact ⟨-k, Or.inl (by rw [zpow_neg, zpow_natCast, ← e, inv_inv])⟩
    · obtain ⟨k, e⟩ := key (neg_mem h (inv_mem hg)) L
      refine ⟨-k, Or.inr ?_⟩
      rw [zpow_neg, zpow_natCast, ← e, inv_neg, inv_inv, neg_neg]
  · rintro ⟨k, rfl | rfl⟩
    · exact zpow_mem η_mem.1 k
    · exact neg_mem h (zpow_mem η_mem.1 k)

/-! ### Step 4: quadratic numbers in general -/

/-- If `A` carries `y` to `x`, then `g` fixes `y` exactly if `A g A⁻¹` fixes `x`. -/
lemma conjugate {x y : ℝ} (hx : Irrational x) (hy : Irrational y) {A : GL (Fin 2) ℤ}
    (H : Carries A y x) (g : GL (Fin 2) ℤ) : g ∈ G hy ↔ A*g*A⁻¹ ∈ G hx := by
  have I := carries_inv hy H
  constructor
  · intro hg
    exact carries_mul hx I (carries_mul hy hg H)
  · intro hg
    have := carries_mul hy (carries_mul hy H hg) I
    rwa [show A⁻¹*(A*g*A⁻¹*A) = g by group] at this

/-- Part (c). -/
theorem quadratic_group {x : ℝ} (h : Irrational x) {A B C : ℤ} (hA : A ≠ 0)
    (e : (A:ℝ)*x^2 + B*x + C = 0) :
    ∃ η ∈ G h, ¬IsOfFinOrder η ∧ ∀ g, g ∈ G h ↔ ∃ k : ℤ, g = η^k ∨ g = -η^k := by
  classical
  obtain ⟨l₀, hl₀, k₀, per⟩ := quadraticPeriodic h hA e
  have I := irr h k₀
  -- `α_{k₀}` is periodic from the beginning
  have ex : ∃ l, 1 ≤ l ∧ ∀ k, a (t x k₀) (k+l) = a (t x k₀) k :=
    ⟨l₀, hl₀, fun k => by rw [tailDigit, tailDigit, ← add_assoc]; exact per _ (by omega)⟩
  obtain ⟨η₀, hη⟩ := period_unit (a (t x k₀)) (Nat.find ex)
  obtain ⟨m, L, H⟩ := pure_group I ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩ hη
  -- the matrix that carries `α_{k₀}` to `α`
  obtain ⟨P, hP⟩ : ∃ P : GL (Fin 2) ℤ, Carries P (t x k₀) x := by
    obtain ⟨r, r', s, s', u, E⟩ := fromTail h k₀
    have U : IsUnit !![r, r'; s, s'] := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
      exact Int.isUnit_iff.mpr u
    obtain ⟨P, hP⟩ := U
    exact ⟨P, by unfold Carries; rw [hP]; simpa using E⟩
  refine ⟨P*η₀*P⁻¹, (conjugate h I hP η₀).mp m, fun fin => ?_, fun g => ?_⟩
  · refine infinite_order I m L ?_
    obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, n0, ?_⟩
    rw [conj_pow, mul_inv_eq_one] at e
    exact mul_left_cancel (e.trans (mul_one P).symm)
  · have K := conjugate h I hP (P⁻¹*g*P)
    rw [show P*(P⁻¹*g*P)*P⁻¹ = g by group] at K
    rw [← K, H]
    refine exists_congr fun k => or_congr ?_ ?_
    · rw [conj_zpow]
      constructor
      · intro e; rw [← e]; group
      · rintro rfl; group
    · rw [conj_zpow]
      constructor
      · intro e
        rw [← neg_mul, ← mul_neg, ← e]; group
      · rintro rfl
        rw [mul_neg, neg_mul]; congr 1; group

/-- nt.good-fractions.symmetries.proof. `G h` is the group of all matrices `g` in `GL₂(ℤ)`, that is,
with integer entries and `ad - bc = ±1`, for which `(a x + b)/(c x + d) = x`. (a) If `x` is no root
of a quadratic polynomial with integer coefficients, then `G = {1, -1}`. (b) If the digits of `x` are
periodic from the beginning with the least period `l`, then `G = {±η^k : k ∈ ℤ}` for the product `η`
of the matrices of the first `l` digits. (c) If `x` is a root of a quadratic polynomial with integer
coefficients, there is an `η ∈ G` of infinite order with `G = {±η^k : k ∈ ℤ}`. -/
theorem symmetries {x : ℝ} (h : Irrational x) :
    (∀ g : GL (Fin 2) ℤ, g ∈ G h ↔ (g 0 0 * x + g 0 1)/(g 1 0 * x + g 1 1) = x) ∧
    ((¬∃ A B C : ℤ, A ≠ 0 ∧ (A:ℝ)*x^2 + B*x + C = 0) → ∀ g, g ∈ G h ↔ g = 1 ∨ g = -1) ∧
    (∀ l, IsLeast {l | 1 ≤ l ∧ ∀ k, a x (k+l) = a x k} l →
      ∃ η : GL (Fin 2) ℤ, (η : Matrix (Fin 2) (Fin 2) ℤ) =
          ((List.range l).map fun k => !![a x k, 1; 1, 0]).prod ∧
        ∀ g, g ∈ G h ↔ ∃ k : ℤ, g = η^k ∨ g = -η^k) ∧
    ((∃ A B C : ℤ, A ≠ 0 ∧ (A:ℝ)*x^2 + B*x + C = 0) →
      ∃ η ∈ G h, ¬IsOfFinOrder η ∧ ∀ g, g ∈ G h ↔ ∃ k : ℤ, g = η^k ∨ g = -η^k) := by
  refine ⟨mem_G h, trivial_group h, fun l hl => ?_, fun ⟨A, B, C, hA, e⟩ => quadratic_group h hA e⟩
  obtain ⟨η, hη⟩ := period_unit (a x) l
  refine ⟨η, ?_, (pure_group h hl hη).2.2⟩
  rw [hη, List.range_eq_range']
  rfl

end
end Arche.Lessons.Next.N5GoodFractions.Symmetries

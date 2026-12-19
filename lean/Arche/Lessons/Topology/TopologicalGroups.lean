import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-! Real space and the general linear group as topological groups. The two conditions of the
definition are written out. The general linear group carries here the topology induced from the
space of matrices, not the units topology of Mathlib. -/

set_option autoImplicit false

namespace Arche.Lessons.Topology.TopologicalGroups

open Finset

/-- `top.groups.definition`: the group laws, the product continuous in both variables together,
and the inversion continuous. No separation is required. -/
structure TopologicalGroupLaws (G : Type*) [TopologicalSpace G] (mul : G → G → G) (one : G)
    (inv : G → G) : Prop where
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one
  continuous_mul : Continuous fun p : G × G => mul p.1 p.2
  continuous_inv : Continuous inv

/-- `top.groups.euclidean.proof`, for every `n`. The space `Fin n → ℝ` has the product topology. -/
theorem euclidean (n : ℕ) :
    TopologicalGroupLaws (Fin n → ℝ) (fun x y k => x k + y k) (fun _ => 0) (fun x k => -x k) ∧
    ∀ x y : Fin n → ℝ, (fun k => x k + y k) = fun k => y k + x k := by
  -- Step 2: each coordinate of the sum is a pair of projections followed by the real addition.
  have addition : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => fun k => p.1 k + p.2 k := by
    refine continuous_pi_iff.mpr fun k => ?_
    have left : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 k :=
      (continuous_apply k).comp continuous_fst
    have right : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 k :=
      (continuous_apply k).comp continuous_snd
    have pair : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1 k, p.2 k) :=
      continuous_prodMk.mpr ⟨left, right⟩
    have real : Continuous fun r : ℝ × ℝ => r.1 + r.2 := continuous_add
    exact real.comp pair
  -- Step 3: each coordinate of -x is a projection followed by multiplication by -1.
  have negative : Continuous fun (x : Fin n → ℝ) k => -x k := by
    refine continuous_pi_iff.mpr fun k => ?_
    have real : Continuous fun r : ℝ => (-1) * r := continuous_const_mul (-1)
    have composite : Continuous fun x : Fin n → ℝ => (-1) * x k := real.comp (continuous_apply k)
    exact composite.congr fun x => neg_one_mul (x k)
  -- Step 1: the group laws, in each coordinate.
  exact ⟨⟨fun a b c => funext fun k => add_assoc (a k) (b k) (c k),
    fun a => funext fun k => zero_add (a k), fun a => funext fun k => add_zero (a k),
    fun a => funext fun k => neg_add_cancel (a k), fun a => funext fun k => add_neg_cancel (a k),
    addition, negative⟩, fun x y => funext fun k => add_comm (x k) (y k)⟩

/-- The two smallest cases named in `top.groups.euclidean`: for `n = 0` there is exactly one
point, and for `n = 1` the space is the real line, with the same addition. -/
theorem smallCases :
    (∃ x : Fin 0 → ℝ, ∀ y, y = x) ∧
    ∃ φ : (Fin 1 → ℝ) ≃ₜ ℝ, (∀ x, φ x = x 0) ∧ ∀ x y, φ (fun k => x k + y k) = φ x + φ y := by
  refine ⟨⟨fun k => k.elim0, fun y => funext fun k => k.elim0⟩, ?_⟩
  let φ : (Fin 1 → ℝ) ≃ₜ ℝ :=
    { toFun := fun x => x 0
      invFun := fun r _ => r
      left_inv := fun x => funext fun k => congrArg x (Subsingleton.elim 0 k)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_apply 0
      continuous_invFun := continuous_pi_iff.mpr fun _ => continuous_id }
  exact ⟨φ, fun _ => rfl, fun _ _ => rfl⟩

/-- The invertible real matrices, as a subset of all matrices with the subspace topology. The
space of matrices has the product topology, with one factor for each position. -/
abbrev GLn (n : ℕ) : Type :=
  {A : Matrix (Fin n) (Fin n) ℝ // ∃ B : Matrix (Fin n) (Fin n) ℝ, A * B = 1 ∧ B * A = 1}

/-- The topology used is the one induced by the entries. -/
theorem topology (n : ℕ) : (inferInstance : TopologicalSpace (GLn n)) =
    TopologicalSpace.induced (fun A : GLn n => (fun i j => A.1 i j : Fin n → Fin n → ℝ))
      Pi.topologicalSpace := rfl

namespace GLn

variable {n : ℕ}

/-- The product, defined by the sums over the rows and columns. -/
def mul (A B : GLn n) : GLn n :=
  ⟨fun i j => ∑ k, A.1 i k * B.1 k j, by
    obtain ⟨A, A', h, h'⟩ := A
    obtain ⟨B, B', k, k'⟩ := B
    refine ⟨B' * A', ?_, ?_⟩
    · change (A * B) * (B' * A') = 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, k, Matrix.one_mul, h]
    · change (B' * A') * (A * B) = 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A', h', Matrix.one_mul, k']⟩

def one : GLn n := ⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1⟩

/-- A two-sided inverse, as supplied by the definition of an invertible matrix. -/
noncomputable def inv (A : GLn n) : GLn n :=
  ⟨A.2.choose, A.1, A.2.choose_spec.2, A.2.choose_spec.1⟩

theorem mul_inv (A : GLn n) : A.1 * (inv A).1 = 1 := A.2.choose_spec.1

theorem inv_mul (A : GLn n) : (inv A).1 * A.1 = 1 := A.2.choose_spec.2

end GLn

variable {W : Type*} [TopologicalSpace W]

/-- Step 1: a map into the general linear group is continuous exactly when its entries are. -/
theorem entries {n : ℕ} (φ : W → GLn n) :
    Continuous φ ↔ ∀ i j, Continuous fun w => (φ w).1 i j := by
  have subspace : Continuous φ ↔ Continuous fun w => (φ w).1 := continuous_induced_rng
  have rows : (Continuous fun w => (φ w).1) ↔ ∀ i, Continuous fun w => (φ w).1 i :=
    continuous_pi_iff
  exact subspace.trans (rows.trans (forall_congr' fun _ => continuous_pi_iff))

theorem sumPair {u v : W → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun w => u w + v w := by
  have real : Continuous fun r : ℝ × ℝ => r.1 + r.2 := continuous_add
  exact real.comp (continuous_prodMk.mpr ⟨hu, hv⟩)

theorem productPair {u v : W → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun w => u w * v w := by
  have real : Continuous fun r : ℝ × ℝ => r.1 * r.2 := continuous_mul
  exact real.comp (continuous_prodMk.mpr ⟨hu, hv⟩)

/-- The quotient is the pair followed by the real division, whose denominator is nonzero. -/
theorem quotientPair {u v : W → ℝ} (hu : Continuous u) (hv : Continuous v) (h : ∀ w, v w ≠ 0) :
    Continuous fun w => u w / v w := by
  have real : Continuous fun r : ℝ × {y : ℝ // y ≠ 0} => r.1 / r.2.1 :=
    continuous_fst.div (continuous_subtypeVal.comp continuous_snd) fun r => r.2.2
  have denominator : Continuous fun w => (⟨v w, h w⟩ : {y : ℝ // y ≠ 0}) :=
    continuous_induced_rng.mpr hv
  exact real.comp (continuous_prodMk.mpr ⟨hu, denominator⟩)

/-- Finite sums and products, one term at a time. -/
theorem finiteSum {ι : Type*} (s : Finset ι) (u : ι → W → ℝ) (h : ∀ i, Continuous (u i)) :
    Continuous fun w => ∑ i ∈ s, u i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : W => (0 : ℝ))
  | insert i s hi ih => simpa only [sum_insert hi] using sumPair (h i) ih

theorem finiteProduct {ι : Type*} (s : Finset ι) (u : ι → W → ℝ) (h : ∀ i, Continuous (u i)) :
    Continuous fun w => ∏ i ∈ s, u i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : W => (1 : ℝ))
  | insert i s hi ih => simpa only [prod_insert hi] using productPair (h i) ih

/-- The determinant of the statement, with the factors `a_{i σ(i)}`. -/
theorem determinant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- The determinant of a matrix of continuous functions is a polynomial in them. -/
theorem determinantContinuous {m : ℕ} (M : W → Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ i j, Continuous fun w => M w i j) : Continuous fun w => (M w).det := by
  simp only [determinant]
  exact finiteSum _ _ fun σ => productPair continuous_const (finiteProduct _ _ fun i => h i (σ i))

/-- Step 2: every entry of the product is a finite sum of products of entries. -/
theorem multiplication (n : ℕ) : Continuous fun p : GLn n × GLn n => GLn.mul p.1 p.2 := by
  refine (entries _).mpr fun i j => ?_
  have entry : ∀ i j, Continuous fun A : GLn n => A.1 i j := (entries id).mp continuous_id
  exact finiteSum univ (fun k (p : GLn n × GLn n) => p.1.1 i k * p.2.1 k j) fun k =>
    productPair ((entry i k).comp continuous_fst) ((entry k j).comp continuous_snd)

theorem determinantNonzero {n : ℕ} (A : GLn n) : A.1.det ≠ 0 := by
  intro h
  have value : A.1.det * (GLn.inv A).1.det = 1 := by
    rw [← Matrix.det_mul, GLn.mul_inv, Matrix.det_one]
  rw [h, zero_mul] at value
  exact zero_ne_one value

/-- The formula of step 3. The identity `A * adj A = det A • 1` is the quoted one. -/
theorem inverseEntry {n : ℕ} (A : GLn n) (i j : Fin n) :
    (GLn.inv A).1 i j = A.1.adjugate i j / A.1.det := by
  have quoted : A.1 * A.1.adjugate = A.1.det • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.mul_adjugate A.1
  -- Multiply by the inverse on the left.
  have scaled : A.1.adjugate = A.1.det • (GLn.inv A).1 := by
    calc A.1.adjugate = ((GLn.inv A).1 * A.1) * A.1.adjugate := by
          rw [GLn.inv_mul, Matrix.one_mul]
      _ = (GLn.inv A).1 * (A.1.det • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
          rw [Matrix.mul_assoc, quoted]
      _ = A.1.det • (GLn.inv A).1 := by rw [Matrix.mul_smul, Matrix.mul_one]
  have entry : A.1.adjugate i j = A.1.det * (GLn.inv A).1 i j := congrFun (congrFun scaled i) j
  rw [entry, mul_div_cancel_left₀ _ (determinantNonzero A)]

/-- Step 3: every entry of the inverse is a polynomial in the entries divided by the determinant.
The size is `m + 1`, so the minors have size `m`. For `m = 0` they are empty with determinant 1. -/
theorem inversion (m : ℕ) : Continuous (GLn.inv : GLn (m + 1) → GLn (m + 1)) := by
  have entry : ∀ i j, Continuous fun A : GLn (m + 1) => A.1 i j := (entries id).mp continuous_id
  have det : Continuous fun A : GLn (m + 1) => A.1.det := determinantContinuous _ entry
  have adjugate (i j : Fin (m + 1)) : Continuous fun A : GLn (m + 1) => A.1.adjugate i j := by
    -- Row j and column i are deleted.
    have minor : Continuous fun A : GLn (m + 1) =>
        (A.1.submatrix j.succAbove i.succAbove).det :=
      determinantContinuous _ fun r s => entry (j.succAbove r) (i.succAbove s)
    simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
    exact productPair continuous_const minor
  refine (entries _).mpr fun i j => ?_
  simp only [inverseEntry]
  exact quotientPair (adjugate i j) det determinantNonzero

/-- `top.groups.general-linear.proof`. The first two clauses say that the operations are the
matrix product and the matrix inverse. The last one is the remark on addition. -/
theorem generalLinear (n : ℕ) (size : 1 ≤ n) :
    (∀ (A B : GLn n) (i j : Fin n), (GLn.mul A B).1 i j = ∑ k, A.1 i k * B.1 k j) ∧
    (∀ A : GLn n, A.1 * (GLn.inv A).1 = 1 ∧ (GLn.inv A).1 * A.1 = 1) ∧
    TopologicalGroupLaws (GLn n) GLn.mul GLn.one GLn.inv ∧
    ∃ A B : GLn n, A.1 = 1 ∧ B.1 = -1 ∧
      ¬ ∃ C : Matrix (Fin n) (Fin n) ℝ, (A.1 + B.1) * C = 1 ∧ C * (A.1 + B.1) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun _ _ _ _ => rfl, fun A => ⟨GLn.mul_inv A, GLn.inv_mul A⟩,
    ⟨fun A B C => Subtype.ext (Matrix.mul_assoc A.1 B.1 C.1),
      fun A => Subtype.ext (Matrix.one_mul A.1), fun A => Subtype.ext (Matrix.mul_one A.1),
      fun A => Subtype.ext (GLn.inv_mul A), fun A => Subtype.ext (GLn.mul_inv A),
      multiplication _, inversion m⟩,
    GLn.one, ⟨-1, -1, by rw [neg_mul_neg, Matrix.one_mul], by rw [neg_mul_neg, Matrix.one_mul]⟩,
    rfl, rfl, ?_⟩
  rintro ⟨C, h, _⟩
  change ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) + -1) * C = 1 at h
  rw [add_neg_cancel, Matrix.zero_mul] at h
  have value := congrFun (congrFun h 0) 0
  rw [Matrix.one_apply_eq] at value
  exact zero_ne_one value

end Arche.Lessons.Topology.TopologicalGroups

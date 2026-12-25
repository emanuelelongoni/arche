import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! An operator without an adjoint on the space of real sequences with finitely many terms
different from `0`. The prose product `⟨x, y⟩` is `br x y`; in Mathlib's notation, whose first
slot is the conjugate linear one, it is `inner y x`. -/

noncomputable section
namespace Arche.Lessons.First.L2Spectral.NoAdjoint
open Finsupp

/-- Real sequences with finitely many terms different from `0`. -/
abbrev Seq := ℕ →₀ ℝ

/-- The product `∑ xᵢ yᵢ`. -/
def br (x y : Seq) : ℝ := x.sum fun i a => a * y i

/-- The sum of all terms. -/
def total : Seq →ₗ[ℝ] ℝ := linearCombination ℝ fun _ => (1 : ℝ)

/-- The sequence `eᵢ`. -/
def e (i : ℕ) : Seq := single i 1

/-- The operator `T x = (∑ xᵢ) e₀`. -/
def T : Seq →ₗ[ℝ] Seq := total.smulRight (e 0)

/-- Move every term one place to the right. -/
def right : Seq →ₗ[ℝ] Seq := lmapDomain ℝ ℝ Nat.succ

/-- Remove the term at place `0` and move the others one place to the left. -/
def left : Seq →ₗ[ℝ] Seq := lcomapDomain Nat.succ Nat.succ_injective

lemma total_apply (x : Seq) : total x = x.sum fun _ a => a := by
  simp [total, linearCombination_apply]

lemma br_add (x y z : Seq) : br (x + y) z = br x z + br y z :=
  sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

lemma br_smul (c : ℝ) (x y : Seq) : br (c • x) y = c * br x y := by
  rw [br, sum_smul_index fun _ => zero_mul _, br, Finsupp.mul_sum]
  simp only [mul_assoc]

lemma br_comm (x y : Seq) : br x y = br y x := by
  have h (x y : Seq) : br x y = ∑ i ∈ x.support ∪ y.support, x i * y i :=
    sum_of_support_subset _ Finset.subset_union_left _ fun _ _ => zero_mul _
  rw [h, h, Finset.union_comm]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma br_nonneg (x : Seq) : 0 ≤ br x x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma br_definite (x : Seq) (h : br x x = 0) : x = 0 := by
  ext i
  by_contra hi
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h i
    (mem_support_iff.mpr hi)
  exact hi (mul_self_eq_zero.mp this)

lemma br_e (i : ℕ) (y : Seq) : br (e i) y = y i := by simp [br, e]

lemma T_e (i : ℕ) : T (e i) = e 0 := by simp [T, total, e]

/-- A sequence of the space has a term equal to `0`. -/
lemma not_all_one (w : Seq) : ¬ ∀ i, w i = 1 := fun h => by
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset w.support
  exact one_ne_zero ((h i).symm.trans (notMem_support_iff.mp hi))

/-- An adjoint would send `e₀` to the sequence with all terms `1`. -/
lemma terms (A : Seq → Seq) (hA : ∀ x y, br (T x) y = br x (A y)) (i : ℕ) : A (e 0) i = 1 := by
  calc A (e 0) i = br (e i) (A (e 0)) := (br_e i _).symm
    _ = br (T (e i)) (e 0) := (hA _ _).symm
    _ = br (e 0) (e 0) := by rw [T_e]
    _ = 1 := by rw [br_e]; simp [e]

/-- The only sequence that could represent the sum of all terms is `(1, 1, 1, …)`. -/
lemma represent (w : ℕ → ℝ) (hw : ∀ x : Seq, total x = x.sum fun i a => a * w i) (i : ℕ) :
    w i = 1 := by
  have h := hw (e i)
  simpa [total, e] using h.symm

lemma shifts (x y : Seq) : br (right x) y = br x (left y) := by
  rw [br, right, lmapDomain_apply, sum_mapDomain_index (fun _ => zero_mul _)
    fun _ _ _ => add_mul _ _ _]
  rfl

/-- The product makes the space an inner product space in Mathlib's sense. -/
@[instance_reducible] def core : InnerProductSpace.Core ℝ Seq where
  inner x y := br y x
  conj_inner_symm x y := br_comm x y
  re_inner_nonneg := br_nonneg
  add_left x y z := by simp only [br_comm z, br_add]
  smul_left x y r := by simp only [br_comm y, br_smul]; rfl
  definite := br_definite

/-- The claim `lin.spectral.false-adjoint` is false. -/
theorem refuted : ¬ ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : V →ₗ[ℝ] V),
    ∃ A : V →ₗ[ℝ] V, ∀ x y : V, inner ℝ y (S x) = inner ℝ (A y) x := by
  intro h
  let : NormedAddCommGroup Seq := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ Seq := InnerProductSpace.ofCore core.toCore
  obtain ⟨A, hA⟩ := h Seq T
  exact not_all_one _ (terms A hA)

/-- lin.spectral.false-adjoint.witness -/
theorem noAdjoint :
    -- `br` is an inner product, linear in the first slot
    ((∀ x y z, br (x + y) z = br x z + br y z) ∧ (∀ (c : ℝ) x y, br (c • x) y = c * br x y) ∧
      (∀ x y, br x y = br y x) ∧ (∀ x, 0 ≤ br x x) ∧ ∀ x, br x x = 0 → x = 0) ∧
    -- the operator
    (∀ x, T x = (x.sum fun _ a => a) • e 0) ∧
    -- no adjoint: all terms of `A e₀` would be `1`
    (∀ A : Seq → Seq, (∀ x y, br (T x) y = br x (A y)) → ∀ i, A (e 0) i = 1) ∧
    (¬ ∃ A : Seq → Seq, ∀ x y, br (T x) y = br x (A y)) ∧
    -- the sum of all terms is represented only by `(1, 1, 1, …)`, so by no vector of the space
    (∀ w : ℕ → ℝ, (∀ x : Seq, (x.sum fun _ a => a) = x.sum fun i a => a * w i) ↔ w = fun _ => 1) ∧
    (¬ ∃ w : Seq, ∀ x : Seq, (x.sum fun _ a => a) = br x w) ∧
    -- the shift to the right has the shift to the left as its adjoint
    ((∀ x, right x 0 = 0 ∧ ∀ i, right x (i + 1) = x i) ∧ (∀ y i, left y i = y (i + 1)) ∧
      ∀ x y, br (right x) y = br x (left y)) ∧
    -- the claim is refuted
    (¬ ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : V →ₗ[ℝ] V),
      ∃ A : V →ₗ[ℝ] V, ∀ x y : V, inner ℝ y (S x) = inner ℝ (A y) x) ∧
    -- in finite dimension every operator has an adjoint
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (S : V →ₗ[ℝ] V), ∃ A : V →ₗ[ℝ] V, ∀ x y : V, inner ℝ y (S x) = inner ℝ (A y) x := by
  refine ⟨⟨br_add, br_smul, br_comm, br_nonneg, br_definite⟩, ?_, terms, ?_, ?_, ?_,
    ⟨?_, fun _ _ => rfl, shifts⟩, refuted, ?_⟩
  · intro x
    rw [← total_apply]
    rfl
  · rintro ⟨A, hA⟩
    exact not_all_one _ (terms A hA)
  · intro w
    constructor
    · intro h
      exact funext (represent w fun x => (total_apply x).trans (h x))
    · rintro rfl x
      simp only [mul_one]
  · rintro ⟨w, hw⟩
    exact not_all_one w (represent w fun x => (total_apply x).trans (hw x))
  · intro x
    refine ⟨mapDomain_of_notMem_range _ _ ?_, fun i =>
      mapDomain_apply_of_injective Nat.succ_injective _ _⟩
    rintro ⟨i, hi⟩
    exact Nat.succ_ne_zero i hi
  · intro V _ _ _ S
    exact ⟨S.adjoint, fun x y => (LinearMap.adjoint_inner_left S x y).symm⟩

end Arche.Lessons.First.L2Spectral.NoAdjoint

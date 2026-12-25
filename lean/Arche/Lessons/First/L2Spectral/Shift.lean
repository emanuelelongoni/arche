import Arche.Lessons.First.L2Spectral.Isometry

/-! The shift on the real sequences with finitely many terms different from `0`: it keeps lengths
and is not invertible. -/

namespace Arche.Lessons.First.L2Spectral.Shift
open Module
open Arche.Lessons.First.L2Nearest.Projection

/-- The real sequences with only finitely many terms different from `0`. -/
def V : Type := ℕ →₀ ℝ

noncomputable instance : AddCommGroup V := inferInstanceAs (AddCommGroup (ℕ →₀ ℝ))
noncomputable instance : Module ℝ V := inferInstanceAs (Module ℝ (ℕ →₀ ℝ))

/-- The terms of a sequence. -/
abbrev terms (x : V) : ℕ →₀ ℝ := x

instance : CoeFun V fun _ => ℕ → ℝ := ⟨fun x => terms x⟩

/-- `∑ x_i y_i`, a finite sum over the places with `x_i ≠ 0`. -/
noncomputable def dot (x y : V) : ℝ := (terms x).sum fun i a => a * y i

lemma dot_comm (x y : V) : dot x y = dot y x := by
  classical
  unfold dot
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := (terms y).support)) _
      (by simp),
    Finsupp.sum_of_support_subset _ (Finset.subset_union_right (s₁ := (terms x).support)) _
      (by simp)]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The inner product `∑ x_i y_i`. -/
@[instance_reducible] noncomputable def core : InnerProductSpace.Core ℝ V where
  inner := dot
  conj_inner_symm x y := dot_comm y x
  re_inner_nonneg x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  add_left x y z := Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
  smul_left x y r := by
    refine (Finsupp.sum_smul_index fun _ => zero_mul _).trans ?_
    simp only [dot, Finsupp.sum, Finset.mul_sum, mul_assoc]
    rfl
  definite x h := by
    refine Finsupp.ext fun i => ?_
    by_contra hi
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).mp h i
      (Finsupp.mem_support_iff.mpr hi)
    exact hi (mul_self_eq_zero.mp h1)

noncomputable instance : NormedAddCommGroup V := core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore

lemma br_eq (x y : V) : br ℝ x y = dot x y := dot_comm y x

lemma norm_sq (x : V) : ‖x‖ ^ 2 = dot x x := (real_inner_self_eq_norm_sq x).symm

/-- `T(x₀, x₁, x₂, …) = (0, x₀, x₁, …)`. -/
noncomputable def T : End ℝ V := Finsupp.lmapDomain ℝ ℝ Nat.succ

/-- `S(x₀, x₁, x₂, …) = (x₁, x₂, …)`. -/
noncomputable def S : End ℝ V := Finsupp.lcomapDomain Nat.succ Nat.succ_injective

lemma T_zero (x : V) : T x 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

lemma T_succ (x : V) (n : ℕ) : T x (n + 1) = x n :=
  Finsupp.mapDomain_apply_of_injective Nat.succ_injective _ n

lemma S_apply (x : V) (n : ℕ) : S x n = x (n + 1) := rfl

/-- `⟨Tx, y⟩ = ∑ x_i y_{i+1}`. -/
lemma dot_T (x y : V) : dot (T x) y = (terms x).sum fun i a => a * y (i + 1) :=
  Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

lemma T_length (x : V) : ‖T x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq, norm_sq, dot_T]
  exact Finset.sum_congr rfl fun i _ => congrArg (terms x i * ·) (T_succ x i)

/-- `(1, 0, 0, …)`. -/
noncomputable def first : V := Finsupp.single 0 1

lemma first_zero : first 0 = 1 := Finsupp.single_eq_same

lemma first_not_image (x : V) : T x ≠ first := fun h => by
  have h1 := T_zero x
  rw [h, first_zero] at h1
  exact one_ne_zero h1

/-- An operator that keeps lengths is injective, in every dimension. -/
lemma injective {K W : Type*} [RCLike K] [NormedAddCommGroup W] [InnerProductSpace K W]
    (R : End K W) (h : ∀ v, ‖R v‖ = ‖v‖) : Function.Injective R :=
  (injective_iff_map_eq_zero R).mpr fun v hv => by rw [← norm_eq_zero, ← h, hv, norm_zero]

/-- lin.spectral.false-isometry.witness. The first part lists the claims on the sequences, the
second refutes the claim lin.spectral.false-isometry, the third is "What is true". -/
theorem shift :
    -- the space, the operator, the lengths, and a vector outside the image
    ((∀ x y : V, br ℝ x y = (terms x).sum fun i a => a * y i) ∧
      (∀ x : V, T x 0 = 0 ∧ ∀ n, T x (n + 1) = x n) ∧
      (∀ x : V, ‖T x‖ ^ 2 = (terms x).sum (fun _ a => a ^ 2) ∧
        ‖T x‖ = ‖x‖) ∧
      (first 0 = 1 ∧ ∀ n, first (n + 1) = 0) ∧ first ∉ Set.range T ∧
      -- the adjoint
      (∀ (x : V) (n : ℕ), S x n = x (n + 1)) ∧
      (∀ x y : V, br ℝ (T x) y = (terms x).sum (fun i a => a * y (i + 1)) ∧
        br ℝ (T x) y = br ℝ x (S y)) ∧
      S * T = 1 ∧ (∀ x : V, (T * S) x 0 = 0 ∧ ∀ n, (T * S) x (n + 1) = x (n + 1)) ∧
      T * S ≠ 1) ∧
    -- the claim is false
    (¬ ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (R : End ℝ W),
      (∀ v, ‖R v‖ = ‖v‖) → IsUnit R) ∧
    -- what is true
    (∀ (K W : Type*) [RCLike K] [NormedAddCommGroup W] [InnerProductSpace K W] (R : End K W),
      (∀ v, ‖R v‖ = ‖v‖) → Function.Injective R ∧ (FiniteDimensional K W → IsUnit R)) ∧
    (∀ (K W : Type*) [RCLike K] [NormedAddCommGroup W] [InnerProductSpace K W]
      [FiniteDimensional K W] (R : End K W),
      LinearMap.adjoint R * R = 1 → R * LinearMap.adjoint R = 1) := by
  refine ⟨⟨br_eq, fun x => ⟨T_zero x, T_succ x⟩, fun x => ⟨?_, T_length x⟩,
    ⟨first_zero, fun n => Finsupp.single_eq_of_ne (Nat.succ_ne_zero n)⟩,
    fun ⟨x, hx⟩ => first_not_image x hx, S_apply, fun x y => ⟨?_, ?_⟩, ?_, fun x => ⟨?_, ?_⟩, ?_⟩,
    fun claim => ?_, fun K W _ _ _ R h => ⟨injective R h, fun _ => ?_⟩, fun K W _ _ _ _ R h => ?_⟩
  · rw [T_length, norm_sq]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  · rw [br_eq, dot_T]
  · rw [br_eq, br_eq, dot_T]; rfl
  · exact LinearMap.ext fun x => Finsupp.ext fun n => T_succ x n
  · exact T_zero _
  · exact fun n => T_succ (S x) n
  · intro h
    exact first_not_image (S first) (LinearMap.congr_fun h first)
  · obtain ⟨x, hx⟩ := ((End.isUnit_iff T).mp (claim V T T_length)).2 first
    exact first_not_image x hx
  · exact (End.isUnit_iff R).mpr
      ⟨injective R h, LinearMap.injective_iff_surjective.mp (injective R h)⟩
  · exact mul_eq_one_comm.mp h

end Arche.Lessons.First.L2Spectral.Shift

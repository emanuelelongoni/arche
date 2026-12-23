import Arche.Lessons.Mechanics.Shared
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
A symplectic matrix has determinant one, because it preserves the `n`-th power of the area form.
Forms with constant coefficients are elements of the exterior algebra of the space of linear
functions on `ℝ²ⁿ`, so products obey exactly the rules `dx_i ∧ dx_j = -dx_j ∧ dx_i` and
`dx_i ∧ dx_i = 0`. The form `A^*η` arises by inserting `dx_i ∘ A` for `dx_i`.
-/

open Matrix hiding J J_transpose
open ExteriorAlgebra Module
open scoped IsMulCommutative

namespace Arche.Lessons.Mechanics.Determinant

open Shared

variable {n : ℕ}

/-- Linear functions on the phase space, that is, forms of degree one. -/
abbrev Covec (n : ℕ) := Dual ℝ (Ix n → ℝ)

/-- Forms with constant coefficients on the phase space. -/
abbrev Forms (n : ℕ) := ExteriorAlgebra ℝ (Covec n)

/-- The coordinate function `dx_i`. -/
def d (i : Ix n) : Covec n := LinearMap.proj i

/-- The product `dq_j ∧ dp_j`. -/
def cell (j : Fin n) : Forms n := ι ℝ (d (.inl j)) * ι ℝ (d (.inr j))

/-- The area form `ω = ∑ dq_j ∧ dp_j`. -/
def area (n : ℕ) : Forms n := ∑ j, cell j

/-- The form `A^*η`: insert `dx_i ∘ A` for `dx_i`. -/
noncomputable def pull (A : Matrix (Ix n) (Ix n) ℝ) : Forms n →ₐ[ℝ] Forms n :=
  ExteriorAlgebra.map A.mulVecLin.dualMap

/-! ### Step 1: the power -/

/-- In a product of `n` factors `∑ w_j` only the terms with `n` different `j` remain,
and each of the `n!` orders gives the same term. -/
lemma power_of_sum {C : Type*} [CommRing C] (w : Fin n → C) (sq : ∀ j, w j * w j = 0) :
    (∑ j, w j) ^ n = (n.factorial : C) * ∏ j, w j := by
  classical
  have expand : (∑ j, w j) ^ n = ∑ f : Fin n → Fin n, ∏ i, w (f i) := by
    have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin n))) (fun _ j => w j)
    simpa using this
  have vanish : ∀ f : Fin n → Fin n, ¬ f.Bijective → ∏ i, w (f i) = 0 := by
    intro f hf
    obtain ⟨a, b, e, hab⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
      by_contra! h
      exact hf (Finite.injective_iff_bijective.mp fun a b e => h a b e)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      ← mul_assoc, e, sq, zero_mul]
  rw [expand, ← Finset.sum_filter_add_sum_filter_not _ (fun f : Fin n → Fin n => f.Bijective),
    Finset.sum_eq_zero (s := Finset.univ.filter fun f : Fin n → Fin n => ¬ f.Bijective)
      (fun f hf => vanish f (Finset.mem_filter.mp hf).2), add_zero,
    Finset.sum_congr rfl (g := fun _ => ∏ j, w j)
      (fun f hf => (Finset.mem_filter.mp hf).2.prod_comp w),
    Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.ofBijective
    (fun σ : Equiv.Perm (Fin n) => (⟨σ, σ.bijective⟩ : {f : Fin n → Fin n // f.Bijective}))
    ⟨fun _ _ h => DFunLike.coe_injective (Subtype.ext_iff.mp h),
      fun f => ⟨Equiv.ofBijective f f.2, rfl⟩⟩), Fintype.card_perm, Fintype.card_fin]

lemma swap (x y : Covec n) : ι ℝ x * ι ℝ y = -(ι ℝ y * ι ℝ x) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap x y)

/-- Forms of degree two commute. -/
lemma cell_comm (i j : Fin n) : (cell i : Forms n) * cell j = cell j * cell i := by
  unfold cell
  generalize (d (.inl i) : Covec n) = a
  generalize (d (.inr i) : Covec n) = b
  generalize (d (.inl j) : Covec n) = u
  generalize (d (.inr j) : Covec n) = v
  calc ι ℝ a * ι ℝ b * (ι ℝ u * ι ℝ v) = ι ℝ a * (ι ℝ b * ι ℝ u) * ι ℝ v := by noncomm_ring
    _ = -(ι ℝ a * ι ℝ u * (ι ℝ b * ι ℝ v)) := by rw [swap b u]; noncomm_ring
    _ = (ι ℝ a * ι ℝ u) * ι ℝ v * ι ℝ b := by rw [swap b v]; noncomm_ring
    _ = -(ι ℝ u * (ι ℝ a * ι ℝ v) * ι ℝ b) := by rw [swap a u]; noncomm_ring
    _ = ι ℝ u * ι ℝ v * (ι ℝ a * ι ℝ b) := by rw [swap a v]; noncomm_ring

lemma cell_sq (j : Fin n) : (cell j : Forms n) * cell j = 0 := by
  unfold cell
  generalize (d (.inl j) : Covec n) = a
  generalize (d (.inr j) : Covec n) = b
  calc ι ℝ a * ι ℝ b * (ι ℝ a * ι ℝ b) = ι ℝ a * (ι ℝ b * ι ℝ a) * ι ℝ b := by noncomm_ring
    _ = -((ι ℝ a * ι ℝ a) * (ι ℝ b * ι ℝ b)) := by rw [swap b a]; noncomm_ring
    _ = 0 := by rw [ι_sq_zero, zero_mul, neg_zero]

/-- `ωⁿ = n! dq_1 ∧ dp_1 ∧ ⋯ ∧ dq_n ∧ dp_n`. -/
theorem area_pow : area n ^ n = (n.factorial : ℝ) • (List.ofFn (cell : Fin n → Forms n)).prod := by
  have : IsMulCommutative (Algebra.adjoin ℝ (Set.range (cell : Fin n → Forms n))) := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact cell_comm i j
  let w : Fin n → Algebra.adjoin ℝ (Set.range (cell : Fin n → Forms n)) :=
    fun j => ⟨cell j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have h := power_of_sum w (fun j => Subtype.ext (cell_sq j))
  rw [← List.prod_ofFn, ← nsmul_eq_mul] at h
  have h' := congrArg (Algebra.adjoin ℝ (Set.range (cell : Fin n → Forms n))).val h
  rw [map_nsmul, map_list_prod, List.map_ofFn] at h'
  rw [Nat.cast_smul_eq_nsmul]
  refine Eq.trans ?_ h'
  rw [map_pow, map_sum]
  rfl

/-! ### Step 2: the determinant -/

/-- The basis `dq_1, dp_1, …, dq_n, dp_n` of the linear functions. -/
noncomputable def frame (n : ℕ) : Basis (Fin (n * 2)) ℝ (Covec n) :=
  (Pi.basisFun ℝ (Ix n)).dualBasis.reindex
    (((Equiv.boolProdEquivSum (Fin n)).symm.trans
      ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm))).trans
        finProdFinEquiv)

lemma frame_pos (j : Fin n) : frame n (finProdFinEquiv (j, 0)) = d (.inl j) := by
  ext x
  simp [frame, d, Equiv.boolProdEquivSum, finTwoEquiv]

lemma frame_mom (j : Fin n) : frame n (finProdFinEquiv (j, 1)) = d (.inr j) := by
  ext x
  simp [frame, d, Equiv.boolProdEquivSum, finTwoEquiv]

/-- The volume form `dq_1 ∧ dp_1 ∧ ⋯ ∧ dq_n ∧ dp_n` as one product of `2n` factors. -/
lemma volume_eq : (List.ofFn (cell : Fin n → Forms n)).prod = ιMulti ℝ (n * 2) (frame n) := by
  rw [ιMulti_apply, List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  congr 2
  funext j
  have h0 := frame_pos j
  have h1 := frame_mom j
  have e0 : finProdFinEquiv (j, (0 : Fin 2)) = ⟨j * 2 + (0 : Fin 2), by omega⟩ :=
    Fin.ext (by simp [mul_comm])
  have e1 : finProdFinEquiv (j, (1 : Fin 2)) = ⟨j * 2 + (1 : Fin 2), by simp; omega⟩ :=
    Fin.ext (by simp [mul_comm, add_comm])
  rw [e0] at h0
  rw [e1] at h1
  simp only [Function.comp, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  exact (congrArg₂ (fun a b => ι ℝ a * ι ℝ b) h0 h1).symm

/-- An alternating function of `2n` arguments changes by the determinant. -/
lemma alternating_det {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    {k : ℕ} (b : Basis (Fin k) ℝ M) (f : M [⋀^Fin k]→ₗ[ℝ] N) (g : M →ₗ[ℝ] M) :
    f (g ∘ b) = LinearMap.det g • f b := by
  have h : f = ((LinearMap.toSpanSingleton ℝ N (f b)).compAlternatingMap b.det) := by
    refine Basis.ext_alternating b fun i hi => ?_
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change f (b ∘ σ) = (LinearMap.toSpanSingleton ℝ N (f b)) (b.det (b ∘ σ))
    simp only [AlternatingMap.map_perm, Basis.det_self, Units.smul_def, map_zsmul,
      LinearMap.toSpanSingleton_apply, one_smul]
  have := congrArg (fun F => F (g ∘ b)) h
  simpa [Basis.det_comp, Basis.det_self] using this

/-- The volume form is not zero. -/
lemma volume_ne : ιMulti ℝ (n * 2) (frame n) ≠ 0 := by
  classical
  intro h
  have := congrArg (liftAlternating (R := ℝ) (M := Covec n) (N := ℝ)
    (fun i => if e : i = n * 2 then e ▸ (frame n).det else 0)) h
  rw [liftAlternating_apply_ιMulti, map_zero] at this
  simp [Basis.det_self] at this

/-- `ω` in terms of the entries of `J`. -/
lemma area_eq : (2 : ℝ) • area n = ∑ k, ∑ l, J n ℝ k l • (ι ℝ (d k) * ι ℝ (d l) : Forms n) := by
  have : ∀ j : Fin n, (2 : ℝ) • (cell j : Forms n) =
      ι ℝ (d (.inl j)) * ι ℝ (d (.inr j)) - ι ℝ (d (.inr j)) * ι ℝ (d (.inl j)) := by
    intro j
    rw [swap (d (.inr j)), two_smul]
    unfold cell
    abel
  simp only [area, Finset.smul_sum, this, Finset.sum_sub_distrib, Fintype.sum_sum_type, J,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  simp [Matrix.one_apply, ite_smul, sub_eq_add_neg]

/-- `A^*` replaces `dx_i` by the combination `∑ A_ik dx_k`. -/
lemma pull_d (A : Matrix (Ix n) (Ix n) ℝ) (i : Ix n) :
    pull A (ι ℝ (d i)) = ∑ k, A i k • (ι ℝ (d k) : Forms n) := by
  rw [pull, map_apply_ι, show A.mulVecLin.dualMap (d i) = ∑ k, A i k • d k by
    ext x
    simp [d, Pi.single_apply, -Fintype.sum_sum_type]]
  simp

lemma reorder {I M : Type*} [Fintype I] [AddCommMonoid M] (F : I → I → I → I → M) :
    ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ k, ∑ l, ∑ j, ∑ i, F i j k l := by
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm

/-- The form `ω` is built from its values on pairs of vectors, so `A^*ω = ω`. -/
lemma pull_area {A : Matrix (Ix n) (Ix n) ℝ} (h : Symplectic A) : pull A (area n) = area n := by
  have two : (2 : ℝ) • pull A (area n) = (2 : ℝ) • area n := by
    rw [← map_smul, area_eq]
    simp only [map_sum, map_smul, map_mul, pull_d]
    calc _ = ∑ i, ∑ j, ∑ k, ∑ l, (A i k * J n ℝ i j * A j l) • (ι ℝ (d k) * ι ℝ (d l) : Forms n) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [smul_mul_smul_comm, smul_smul]
          congr 1
          ring
      _ = ∑ k, ∑ l, (Aᵀ * J n ℝ * A) k l • (ι ℝ (d k) * ι ℝ (d l) : Forms n) := by
          rw [reorder]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul]
          rfl
      _ = _ := by rw [symplectic_iff.mp h]
  exact smul_right_injective _ two_ne_zero two

/-- geo.mechanics.symplectic-determinant.proof. The form `ν = ωⁿ` is `n!` times the volume form.
So `A^*ν = det A · ν`, and `A^*ν = ν`, because `A^*ω = ω`. -/
theorem symplecticDeterminant {A : Matrix (Ix n) (Ix n) ℝ} (h : Symplectic A) : A.det = 1 := by
  have nu : area n ^ n = (n.factorial : ℝ) • ιMulti ℝ (n * 2) (frame n) := by
    rw [area_pow, volume_eq]
  have left : pull A (area n ^ n) = area n ^ n := by rw [map_pow, pull_area h]
  have right : pull A (area n ^ n) = A.det • area n ^ n := by
    rw [nu, map_smul, pull, map_apply_ιMulti, alternating_det, LinearMap.det_dualMap,
      det_mulVecLin, smul_comm]
  have ne : area n ^ n ≠ 0 := by
    rw [nu]
    exact smul_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero) volume_ne
  have : (A.det - 1) • area n ^ n = 0 := by rw [sub_smul, ← right, left, one_smul, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right ne)

end Arche.Lessons.Mechanics.Determinant

import Mathlib

open Module Polynomial
noncomputable section
namespace Arche.Lessons.Astra.ClaimsCatBidualDual2.Fixed

section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma obstruction (D : V →ₗ[K] V) :
    (∃ x, x ≠ 0 ∧ D x = 0) ↔ ¬ Function.Injective D := by
  constructor
  · rintro ⟨x,hx,h⟩ i
    exact hx (i (h.trans D.map_zero.symm))
  · intro h
    unfold Function.Injective at h
    push Not at h
    obtain ⟨x,y,e,ne⟩ := h
    exact ⟨x-y,sub_ne_zero.mpr ne,by rw [map_sub,e,sub_self]⟩

theorem operator [FiniteDimensional K V] (T : V →ₗ[K] V) :
    (∃ f : Dual K V, f ≠ 0 ∧ ∀ x, f (T x) = f x) ↔ ∃ v ≠ 0, T v = v := by
  let D := T - LinearMap.id
  have dual (f : Dual K V) : D.dualMap f = 0 ↔ ∀ x, f (T x) = f x := by
    rw [LinearMap.ext_iff]
    simp [D,sub_eq_zero]
  simp_rw [← dual]
  rw [obstruction,LinearMap.dualMap_injective_iff,← LinearMap.injective_iff_surjective,
    ← obstruction]
  simp [D,sub_eq_zero]

theorem bicycles (n : ℕ) (hn : 1 ≤ n) (p : Matrix (Fin n) (Fin n) ℝ)
    (hp : ∀ j, ∑ i, p i j = 1) : ∃ v ≠ 0, p.mulVec v = v := by
  let f : Dual ℝ (Fin n → ℝ) :=
    { toFun := fun x => ∑ i, x i
      map_add' := by intro x y; simp [Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [Finset.mul_sum] }
  apply (operator p.mulVecLin).mp
  refine ⟨f,?_,?_⟩
  · intro e
    have h : ∑ _i : Fin n, (1:ℝ) = 0 := DFunLike.congr_fun e (fun _ => 1)
    simp at h
    omega
  · intro x
    change ∑ i, p.mulVec x i = ∑ j, x j
    simp only [Matrix.mulVec,dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul,hp]
end

abbrev Lists := ℕ →₀ ℝ
def S : Lists →ₗ[ℝ] Lists := Finsupp.lmapDomain ℝ ℝ Nat.succ
def total : Dual ℝ Lists := Finsupp.linearCombination ℝ (fun _ => 1)

theorem shift : (∀ x, S x 0 = 0) ∧ (∀ x i, S x (i+1) = x i) ∧
    (∀ x, total x = ∑ i ∈ x.support, x i) ∧ total ≠ 0 ∧
    (∀ x, total (S x) = total x) ∧ ∀ x, S x = x → x = 0 := by
  have z (x : Lists) : S x 0 = 0 :=
    Finsupp.mapDomain_of_notMem_range (f := Nat.succ) x 0 (by simp)
  have a (x : Lists) (i : ℕ) : S x (i+1) = x i :=
    Finsupp.mapDomain_apply_of_injective Nat.succ_injective x i
  refine ⟨z,a,?_,?_,?_,?_⟩
  · intro x
    simp [total,Finsupp.linearCombination_apply,Finsupp.sum]
  · intro e
    have h := DFunLike.congr_fun e (Finsupp.single 0 1)
    simp [total] at h
  · intro x
    exact Finsupp.linearCombination_mapDomain ℝ (v' := fun _ => (1:ℝ)) Nat.succ x
  · intro x e
    ext i
    change x i = 0
    induction i with
    | zero => exact (congrArg (fun y : Lists => y 0) e.symm).trans (z x)
    | succ i ih => exact (congrArg (fun y : Lists => y (i+1)) e.symm).trans ((a x i).trans ih)

theorem kept : (type_of% @operator) ∧ (type_of% bicycles) ∧ (type_of% shift) :=
  ⟨@operator,bicycles,shift⟩

lemma independent : LinearIndependent ℝ (fun s : ℝ => leval s) := by
  classical
  rw [linearIndependent_iff']
  intro s g eq i hi
  let p : ℝ[X] := ∏ j ∈ s.erase i, (X-C j)
  have nz : p.eval i ≠ 0 := by
    unfold p
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    simpa using sub_ne_zero.mpr (Finset.mem_erase.mp hj).1.symm
  have h := DFunLike.congr_fun eq p
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply,
    leval_apply] at h
  rw [Finset.sum_eq_single_of_mem i hi] at h
  · exact (mul_eq_zero.mp h).resolve_right nz
  · intro j hj ne
    unfold p
    rw [eval_prod,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne,hj⟩) (by simp),mul_zero]

theorem more_questions :
    LinearIndependent ℝ (fun s : ℝ => leval s) ∧
    (∀ B : Set (Dual ℝ ℝ[X]), B.Countable → Submodule.span ℝ B ≠ ⊤) ∧
    IsEmpty (ℝ[X] ≃ₗ[ℝ] Dual ℝ ℝ[X]) := by
  have h : Cardinal.aleph0 < Module.rank ℝ (Dual ℝ ℝ[X]) :=
    Cardinal.aleph0_lt_mk.trans_le independent.cardinal_le_rank
  refine ⟨independent,?_,⟨?_⟩⟩
  · intro B count e
    have a := rank_span_le (R := ℝ) B
    rw [e,rank_top] at a
    exact h.not_ge (a.trans (Cardinal.mk_le_aleph0_iff.mpr count))
  · intro e
    rw [← e.rank_eq] at h
    have a : Module.rank ℝ ℝ[X] = Cardinal.aleph0 := by
      simpa using (basisMonomials ℝ).mk_eq_rank.symm
    exact h.ne a.symm

end Arche.Lessons.Astra.ClaimsCatBidualDual2.Fixed
end

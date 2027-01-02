import Mathlib
import Arche.Lessons.First.L2Nearest.Projection

namespace Arche.Lessons.Astra.ClaimsLinNearestProjection2.Equations

open Arche.Lessons.First.L2Nearest

/-- B u w tests w against u. The test is linear in w, and may be conjugate
linear in u. First show that the square system has trivial kernel. -/
private theorem solve {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K →+* K} (B : V →ₛₗ[σ] (V →ₗ[K] K)) (U : Submodule K V)
    (nondeg : ∀ w ∈ U, (∀ u ∈ U, B u w = 0) → w = 0)
    {k : ℕ} (b : Module.Basis (Fin k) K U) (v : V) :
    (∃! x : Fin k → K, ∀ i, ∑ j, x j * B (b i) (b j) = B (b i) v) ∧
    ∀ x : Fin k → K, (∀ i, ∑ j, x j * B (b i) (b j) = B (b i) v) →
      ∀ u ∈ U, B u (v - ∑ j, x j • (b j : V)) = 0 := by
  let synth := U.subtype.comp b.equivFun.symm.toLinearMap
  have formula (x : Fin k → K) : synth x = ∑ j, x j • (b j : V) := by
    change U.subtype (b.equivFun.symm x) = _
    rw [b.equivFun_symm_apply, map_sum]
    simp
  have extend (w : V) (hw : ∀ i, B (b i) w = 0) (u : V) (hu : u ∈ U) : B u w = 0 := by
    obtain ⟨x,hx⟩ := b.equivFun.symm.surjective (⟨u,hu⟩ : U)
    have e : synth x = u := congrArg U.subtype hx
    rw [← e,formula,map_sum,LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smulₛₗ, LinearMap.smul_apply, hw j, smul_zero]
  let A : (Fin k → K) →ₗ[K] (Fin k → K) :=
    LinearMap.pi fun i => (B (b i)).comp synth
  have applyA (x : Fin k → K) (i : Fin k) : A x i = ∑ j, x j * B (b i) (b j) := by
    change B (b i) (synth x) = _
    rw [formula, map_sum]
    simp only [map_smul, smul_eq_mul]
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro x hx
    have wz : synth x = 0 :=
      nondeg _ (b.equivFun.symm x).property (extend _ fun i => congrFun hx i)
    exact b.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext wz)
  constructor
  · obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp inj) (fun i => B (b i) v)
    refine ⟨x,fun i => (applyA x i).symm.trans (congrFun hx i),?_⟩
    intro y hy
    exact inj ((funext fun i => (applyA y i).trans (hy i)).trans hx.symm)
  · intro x hx
    apply extend
    intro i
    rw [map_sub,← formula,show B (b i) (synth x) = _ from applyA x i,hx i,sub_self]

/-- The page writes the linear argument first. Thus its bracket of v and u
is Mathlib's inner product of u and v. No dimension bound on V is needed. -/
theorem certificate :
    (∀ (K V : Type*) [RCLike K] [NormedAddCommGroup V] [InnerProductSpace K V]
      (U : Submodule K V) (k : ℕ) (b : Module.Basis (Fin k) K U) (v : V),
      (∃! x : Fin k → K, ∀ i, ∑ j, x j * inner K (b i : V) (b j : V) = inner K (b i : V) v) ∧
      ∀ x : Fin k → K, (∀ i, ∑ j, x j * inner K (b i : V) (b j : V) = inner K (b i : V) v) →
        let p := ∑ j, x j • (b j : V)
        p ∈ U ∧ ∀ u ∈ U, ‖v-p‖ ≤ ‖v-u‖) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
      (B : LinearMap.BilinForm K V), B.IsSymm →
      ∀ U : Submodule K V, (∀ w ∈ U, (∀ u ∈ U, B w u = 0) → w = 0) →
      ∀ (k : ℕ) (b : Module.Basis (Fin k) K U) (v : V),
      (∃! x : Fin k → K, ∀ i, ∑ j, x j * B (b j) (b i) = B v (b i)) ∧
      ∀ x : Fin k → K, (∀ i, ∑ j, x j * B (b j) (b i) = B v (b i)) →
        ∀ u ∈ U, B (v - ∑ j, x j • (b j : V)) u = 0) := by
  constructor
  · intro K V _ _ _ U k b v
    obtain ⟨uniq,perp⟩ := solve (innerₛₗ K) U
      (fun w hw h => inner_self_eq_zero.mp (h w hw)) b v
    refine ⟨uniq,?_⟩
    intro x hx
    have hp : (∑ j, x j • (b j : V)) ∈ U :=
      U.sum_mem fun j _ => U.smul_mem _ (b j).property
    exact ⟨hp,(Projection.foot_nearest (v := v) hp (perp x hx)).1⟩
  · intro K V _ _ _ B _ U nondeg k b v
    exact solve B.flip U nondeg b v

end Arche.Lessons.Astra.ClaimsLinNearestProjection2.Equations

import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Astra.ClaimsContraction1.Sets
set_option autoImplicit false

open Set Filter Topology TopologicalSpace Metric
open scoped NNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {k : ℕ} (f : Fin k → Plane → Plane) {q : ℝ≥0}

def T (A : Set Plane) := ⋃ i, f i '' A

def Picture (A : Set Plane) := A.Nonempty ∧ IsClosed A ∧ Bornology.IsBounded A

variable (hk : 0 < k) (lip : ∀ i, LipschitzWith q (f i))

private def bundled (hk : 0 < k) (lip : ∀ i, LipschitzWith q (f i))
    (A : NonemptyCompacts Plane) : NonemptyCompacts Plane :=
  ⟨⟨T f A, isCompact_iUnion (fun i => A.isCompact.image (lip i).continuous)⟩,
    (A.nonempty.image (f ⟨0,hk⟩)).mono (subset_iUnion (fun i => f i '' (A : Set Plane)) _)⟩

private theorem close (A B : NonemptyCompacts Plane) (lip : ∀ i, LipschitzWith q (f i)) :
    ∀ x ∈ T f A, ∃ y ∈ T f B, dist x y ≤ q * dist A B := by
  intro x hx
  obtain ⟨i,a,ha,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨b,hb,eq⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a
  refine ⟨f i b, mem_iUnion.mpr ⟨i,b,hb,rfl⟩, (lip i).dist_le_mul a b |>.trans ?_⟩
  rw [← eq]
  exact mul_le_mul_of_nonneg_left (infDist_le_hausdorffDist_of_mem ha
    (edist_ne_top A B)) q.coe_nonneg

private theorem contraction (hq : q < 1) : ContractingWith q (bundled f hk lip) := by
  refine ⟨hq, LipschitzWith.of_dist_le_mul fun A B => ?_⟩
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  have rev := close f B A lip
  rw [dist_comm B A] at rev
  exact hausdorffDist_le_of_mem_dist (by positivity) (close f A B lip) rev

private def bundle (A : Set Plane) (ha : Picture A) : NonemptyCompacts Plane :=
  ⟨⟨A,isCompact_iff_isClosed_bounded.mpr ha.2⟩,ha.1⟩

include hk lip

/-- Unique fixed picture and convergence of the unbundled set iterates. -/
theorem hutchinson_walk (hq : q < 1) :
    ∃ K : Set Plane, Picture K ∧ T f K = K ∧
      (∀ L, Picture L → T f L = L → L = K) ∧
      ∀ A, Picture A → Tendsto (fun n : ℕ => hausdorffDist ((T f)^[n] A) K) atTop (𝓝 0) := by
  have hc := contraction f hk lip hq
  let K := ContractingWith.fixedPoint _ hc
  refine ⟨K, ⟨K.nonempty, K.isCompact.isClosed, K.isCompact.isBounded⟩,
    congrArg SetLike.coe hc.fixedPoint_isFixedPt.eq, ?_, ?_⟩
  · intro L hl he
    exact congrArg SetLike.coe (hc.fixedPoint_unique
      (show Function.IsFixedPt _ (bundle L hl) from TopologicalSpace.NonemptyCompacts.ext he))
  · intro A ha
    have eq (n : ℕ) :
        ((bundled f hk lip)^[n] (bundle A ha) : Set Plane) = (T f)^[n] A := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg (T f) ih
    simp_rw [← eq]
    exact tendsto_iff_dist_tendsto_zero.mp (hc.tendsto_iterate_fixedPoint (bundle A ha))

theorem collage (hq : q < 1) (K A : Set Plane) (hK : Picture K) (fixed : T f K = K)
    (ha : Picture A) : hausdorffDist A K ≤ 1 / (1 - (q : ℝ)) * hausdorffDist A (T f A) := by
  rw [one_div, inv_mul_eq_div]
  have hf : Function.IsFixedPt (bundled f hk lip) (bundle K hK) :=
    TopologicalSpace.NonemptyCompacts.ext fixed
  have bound := (contraction f hk lip hq).dist_le_of_fixedPoint (bundle A ha) hf
  simp only [TopologicalSpace.NonemptyCompacts.dist_eq] at bound
  exact bound

end Arche.Lessons.Astra.ClaimsContraction1.Sets

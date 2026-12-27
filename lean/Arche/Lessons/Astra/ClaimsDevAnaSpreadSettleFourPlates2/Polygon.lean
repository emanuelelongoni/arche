import Arche.Lessons.Pde.Square

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates2.Polygon
open Set InnerProductSpace Arche.Lessons.Pde.Square
open scoped Topology

/-- Each rotation sees one copy of each side. Continuous transitions at the
corners may blend the sides, with total weight one per side across the turns. -/
structure Plate (n m : ℕ) (T : ℝ) (u : ℂ → ℝ) (c : ℂ) where
  K : Set ℂ
  compact : IsCompact K
  centre : c ∈ K
  cont : ContinuousOn u K
  harm : HarmonicOnNhd u (interior K)
  R : Fin n → ℂ → ℂ
  analytic : ∀ i z, AnalyticAt ℂ (R i) z
  fixes : ∀ i, R i c = c
  maps : ∀ i, MapsTo (R i) K K
  inside : ∀ i, MapsTo (R i) (interior K) (interior K)
  hot : Finset (Fin n)
  count : hot.card = m
  weight : ℂ → Fin n → ℝ
  once : ∀ z ∈ frontier K, ∀ j, ∑ i, weight (R i z) j = 1
  edge : ∀ z ∈ frontier K, ∀ i, u (R i z) = ∑ j ∈ hot, weight (R i z) j * T

lemma total {n m : ℕ} {T : ℝ} {u : ℂ → ℝ} {c : ℂ} (P : Plate n m T u c) :
    n*u c = m*T := by
  let v := fun z => ∑ i, u (P.R i z)
  have cv : ContinuousOn v P.K := by
    apply continuousOn_finsetSum
    intro i _
    exact P.cont.comp (fun z _ => (P.analytic i z).continuousAt.continuousWithinAt) (P.maps i)
  have hv (z) (hz : z ∈ interior P.K) : HarmonicAt v z := by
    have aux (s : Finset (Fin n)) : HarmonicAt (fun w => ∑ i ∈ s, u (P.R i w)) z := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (rotate (P.analytic i z) (P.harm _ (P.inside i hz))).add ih
    exact aux Finset.univ
  have edge (z) (hz : z ∈ frontier P.K) : v z = m*T := by
    unfold v
    simp_rw [P.edge z hz]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, P.once z hz]
    simp [P.count]
  have inner (z) (hz : z ∈ P.K) (he : v z ≠ m*T) : z ∈ interior P.K := by
    by_contra hn
    exact he (edge z ⟨subset_closure hz,hn⟩)
  have eq : v c = m*T := by
    apply le_antisymm
    · refine maximum P.compact cv ?_ c P.centre
      intro z hz h
      have i := inner z hz h.ne'
      exact ⟨mem_interior_iff_mem_nhds.mp i,hv z i⟩
    · apply neg_le_neg_iff.mp
      refine maximum P.compact cv.neg ?_ c P.centre
      intro z hz h
      have i := inner z hz (neg_lt_neg_iff.mp h).ne
      exact ⟨mem_interior_iff_mem_nhds.mp i,(hv z i).neg⟩
  simpa [v,P.fixes] using eq

theorem other_plates (u : ℂ → ℝ) (c : ℂ) :
    (Plate 3 1 90 u c → u c = 30) ∧
    (Plate 6 2 60 u c → u c = 20) ∧
    (Plate 4 2 100 u c → u c = 50) := by
  refine ⟨?_,?_,?_⟩ <;> intro p <;> have h := total p <;> norm_num at h <;> linarith

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates2.Polygon

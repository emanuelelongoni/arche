import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Medians

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Bary
open Medians Set Arche.Lessons.VectorFields.SelfIntersection

private lemma coords {P M C z : ℂ} (hz : z ∈ convexHull ℝ ({P,M,C} : Set ℂ)) :
    ∃ p m c : ℝ, 0 ≤ p ∧ 0 ≤ m ∧ 0 ≤ c ∧ p+m+c = 1 ∧ p • P + m • M + c • C = z := by
  rw [convexHull_insert (insert_nonempty _ _), convexHull_pair, convexJoin_singleton_left] at hz
  simp only [mem_iUnion] at hz
  obtain ⟨q,⟨a,b,ha,hb,hs,rfl⟩,p,t,hp,ht,hu,rfl⟩ := hz
  refine ⟨p,t*a,t*b,hp,mul_nonneg ht ha,mul_nonneg ht hb,?_,?_⟩
  · rw [add_assoc, ← mul_add, hs, mul_one, hu]
  · rw [smul_add, smul_smul, smul_smul, add_assoc]

/-- On a nondegenerate flag triangle the barycentric formula extends to a
continuous field on the entire plane. Its only zeros in the triangle are
the three vertices. -/
theorem certificate {P M C : ℂ} (h : cross (M-P) (C-P) ≠ 0) :
    ∃ v : ℂ → ℂ, Continuous v ∧
      (∀ p m c : ℝ, p+m+c = 1 → v (p • P + m • M + c • C) = wind P M C p m c) ∧
      v P = 0 ∧ v M = 0 ∧ v C = 0 ∧
      ∀ z ∈ convexHull ℝ ({P,M,C} : Set ℂ), z ∉ ({P,M,C} : Set ℂ) → v z ≠ 0 := by
  let u := fun z : ℂ => cross (z-P) (C-P) / cross (M-P) (C-P)
  let w := fun z : ℂ => cross (M-P) (z-P) / cross (M-P) (C-P)
  let v := fun z : ℂ => wind P M C (1 - u z - w z) (u z) (w z)
  have hv (p m c : ℝ) (hs : p+m+c = 1) :
      v (p • P + m • M + c • C) = wind P M C p m c := by
    have ep : 1 - m - c = p := by linarith
    have e : p • P + m • M + c • C - P = m • (M-P) + c • (C-P) := by
      rw [← ep]
      module
    have hu : u (p • P + m • M + c • C) = m := by
      dsimp only [u]
      rw [div_eq_iff h, e]
      simp [cross]
      ring
    have hw : w (p • P + m • M + c • C) = c := by
      dsimp only [w]
      rw [div_eq_iff h, e]
      simp [cross]
      ring
    dsimp only [v]
    rw [hu, hw, ep]
  refine ⟨v,?_,hv,?_,?_,?_,?_⟩
  · dsimp only [v, wind, u, w, cross]
    fun_prop
  · simpa [wind] using hv 1 0 0 (by norm_num)
  · simpa [wind] using hv 0 1 0 (by norm_num)
  · simpa [wind] using hv 0 0 1 (by norm_num)
  · intro z hz hout he
    obtain ⟨p,m,c,hp,hm,_,hs,rfl⟩ := coords hz
    rw [hv p m c hs] at he
    rcases (Medians.zero h hp hm hs).mp he with
      (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> simp at hout

end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Bary

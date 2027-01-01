import Arche.Lessons.Convex.Separation

namespace Arche.Lessons.Astra.LevelsAboveTreatises.BestWall
open Arche.Lessons.Convex.Separation Metric
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S T : Set E}

def wallDistances (S : Set E) (p : E) : Set ℝ :=
  {d | ∃ u : E, u ≠ 0 ∧ ∃ c : ℝ, c < ⟪u,p⟫ ∧ (∀ x ∈ S, ⟪u,x⟫ ≤ c) ∧
    d = infDist p {x | ⟪u,x⟫ = c}}

/-- Any separating wall crosses the rope, and the perpendicular wall
realizes equality. -/
theorem rope (cl : IsClosed S) (ne : S.Nonempty) (cv : Convex ℝ S) (p : E) (out : p ∉ S) :
    (∃! q, q ∈ S ∧ Best S p q) ∧
    ∃ q ∈ S, Best S p q ∧ (∀ x ∈ S, ⟪p-q,x-q⟫ ≤ 0) ∧
      IsGreatest (wallDistances S p) ‖p-q‖ := by
  obtain ⟨unique,perp⟩ := nearest cl ne cv p
  refine ⟨unique,?_⟩
  obtain ⟨q,hq,best⟩ := unique.exists
  have side := (perp q hq).mp best
  have nz : p-q ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
  have ht := real_inner_self_pos.mpr nz
  rw [inner_sub_right] at ht
  refine ⟨q,hq,best,side,⟨p-q,nz,⟪p-q,q⟫,sub_pos.mp ht,?_,?_⟩,?_⟩
  · intro x hx
    simpa [inner_sub_right] using side x hx
  · let W := {x | ⟪p-q,x⟫ = ⟪p-q,q⟫}
    have closed : IsClosed W := isClosed_eq (by fun_prop) continuous_const
    have mem : q ∈ W := rfl
    obtain ⟨x,hx,he⟩ := closed.exists_infDist_eq_dist ⟨q,mem⟩ p
    refine le_antisymm ?_ (by rw [← dist_eq_norm]; exact infDist_le_dist_of_mem mem)
    rw [he,dist_eq_norm]
    have h : ∀ y ∈ W, ⟪p-q,y-q⟫ ≤ 0 := by
      intro y hy
      rw [inner_sub_right,show ⟪p-q,y⟫ = ⟪p-q,q⟫ from hy,sub_self]
    nlinarith [pyth h x hx, sq_nonneg ‖x-q‖,norm_nonneg (p-x)]
  · rintro d ⟨u,_,c,lt,below,rfl⟩
    have le := below q hq
    have pos : 0 < ⟪u,p⟫ - ⟪u,q⟫ := sub_pos.mpr (le.trans_lt lt)
    let t := (⟪u,p⟫ - c)/(⟪u,p⟫ - ⟪u,q⟫)
    have ht0 : 0 ≤ t := (div_pos (sub_pos.mpr lt) pos).le
    have ht1 : t ≤ 1 := (div_le_one pos).mpr (by linarith)
    have mem : p - t • (p-q) ∈ {x | ⟪u,x⟫ = c} := by
      change ⟪u,p-t • (p-q)⟫ = c
      rw [inner_sub_right, real_inner_smul_right, inner_sub_right,
        show t * (⟪u,p⟫ - ⟪u,q⟫) = ⟪u,p⟫ - c from div_mul_cancel₀ _ pos.ne']
      ring
    apply (infDist_le_dist_of_mem mem).trans
    rw [dist_eq_norm, sub_sub_cancel, norm_smul,Real.norm_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1

private lemma first (cs : IsClosed S) (ns : S.Nonempty) (vs : Convex ℝ S)
    (ct : IsClosed T) (nt : T.Nonempty) (vt : Convex ℝ T)
    (dis : Disjoint S T) (bs : Bornology.IsBounded S) :
    ∃ u : E, u ≠ 0 ∧ ∃ c : ℝ, (∀ x ∈ S, ⟪u,x⟫ < c) ∧ (∀ y ∈ T, c < ⟪u,y⟫) := by
  obtain ⟨x,hx,hmin⟩ := (isCompact_iff_isClosed_bounded.mpr ⟨cs,bs⟩).exists_isMinOn ns
    (continuous_infDist_pt T).continuousOn
  obtain ⟨y,hy,hxy⟩ := ct.exists_infDist_eq_dist nt x
  have xs : Best S y x := by
    intro z hz
    rw [←dist_eq_norm,←dist_eq_norm,dist_comm y x,dist_comm y z,←hxy]
    exact (hmin hz).trans (infDist_le_dist_of_mem hy)
  have yt : Best T x y := by
    intro z hz
    rw [←dist_eq_norm,←dist_eq_norm,←hxy]
    exact infDist_le_dist_of_mem hz
  have nz : y-x ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact Set.disjoint_left.mp dis hx hy)
  have gap := real_inner_self_pos.mpr nz
  rw [inner_sub_right] at gap
  let c := (⟪y-x,x⟫ + ⟪y-x,y⟫) / 2
  refine ⟨y-x,nz,c,?_,?_⟩
  · intro z hz
    have h := angle vs hx xs z hz
    rw [inner_sub_right] at h
    unfold c
    linarith
  · intro z hz
    have h := angle vt hy yt z hz
    rw [← neg_sub y x,inner_neg_left,inner_sub_right] at h
    unfold c
    linarith

theorem separate (cs : IsClosed S) (ns : S.Nonempty) (vs : Convex ℝ S)
    (ct : IsClosed T) (nt : T.Nonempty) (vt : Convex ℝ T)
    (dis : Disjoint S T) (b : Bornology.IsBounded S ∨ Bornology.IsBounded T) :
    ∃ u : E, u ≠ 0 ∧ ∃ c : ℝ, (∀ x ∈ S, ⟪u,x⟫ < c) ∧ (∀ y ∈ T, c < ⟪u,y⟫) := by
  rcases b with bs|bt
  · exact first cs ns vs ct nt vt dis bs
  obtain ⟨u,nz,c,h,k⟩ := first ct nt vt cs ns vs dis.symm bt
  refine ⟨-u,neg_ne_zero.mpr nz,-c,?_,?_⟩
  · intro x hx
    rw [inner_neg_left]
    exact neg_lt_neg (k x hx)
  · intro y hy
    rw [inner_neg_left]
    exact neg_lt_neg (h y hy)

end Arche.Lessons.Astra.LevelsAboveTreatises.BestWall

import Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Shared

namespace Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Refine
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Shared
open scoped Classical
variable {a b c d m M x y z u v t : ℝ} {D E H : Finset ℝ} {f g : ℝ → ℝ}

/-! Step 1. Cutting at the preimages of all the original end heights. -/

lemma MeshCover (P : Mesh a b D) (hx : a ≤ x) (hy : y ≤ b) (e : x < y ∨ x = y ∧ x ∉ D)
    (gap : ∀ z ∈ D, x < z → z < y → False) :
    ∃ u v, Next D u v ∧ u ≤ x ∧ y ≤ v := by
  obtain ⟨u,hu,low⟩ := (D.filter (· ≤ x)).exists_max_image id
    ⟨a, Finset.mem_filter.mpr ⟨P.lo,hx⟩⟩
  obtain ⟨v,hv,high⟩ := (D.filter (y ≤ ·)).exists_min_image id
    ⟨b, Finset.mem_filter.mpr ⟨P.hi,hy⟩⟩
  obtain ⟨hu,ux⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv,yv⟩ := Finset.mem_filter.mp hv
  have uv : u < v := by
    rcases e with lt|⟨rfl,ne⟩
    · exact lt_of_le_of_lt ux (lt.trans_le yv)
    · exact (lt_of_le_of_ne ux (fun h => ne (h ▸ hu))).trans_le yv
  refine ⟨u,v,⟨hu,hv,uv,?_⟩,ux,yv⟩
  intro z hz uz zv
  exact gap z hz (lt_of_not_ge fun le => uz.not_ge (low z (Finset.mem_filter.mpr ⟨hz,le⟩)))
    (lt_of_not_ge fun le => zv.not_ge (high z (Finset.mem_filter.mpr ⟨hz,le⟩)))

lemma cut_finite (P : Mesh a b D) (hf : ∀ x y, Next D x y → Straight f x y)
    (H : Finset ℝ) : {x ∈ Icc a b | f x ∈ H}.Finite := by
  let fiber := fun u v h : ℝ => {x | Next D u v ∧ x ∈ Icc u v ∧ f x = h}
  have one (u v h : ℝ) : (fiber u v h).Subsingleton := by
    rintro x ⟨e,hx,ex⟩ y ⟨-,hy,ey⟩
    exact (hf u v e).inj hx hy (ex.trans ey.symm)
  have fin : (⋃ u ∈ (D : Set ℝ), ⋃ v ∈ (D : Set ℝ), ⋃ h ∈ (H : Set ℝ), fiber u v h).Finite :=
    D.finite_toSet.biUnion fun u _ => D.finite_toSet.biUnion fun v _ =>
      H.finite_toSet.biUnion fun h _ => (one u v h).finite
  refine (D.finite_toSet.union fin).subset ?_
  rintro x ⟨hx,h⟩
  by_cases d : x ∈ D
  · exact .inl d
  obtain ⟨u,v,e,ux,xv⟩ := MeshCover P hx.1 hx.2 (.inr ⟨rfl,d⟩) (by intros; linarith)
  right
  exact mem_iUnion₂.mpr ⟨u,e.left,mem_iUnion₂.mpr ⟨v,e.right,
    mem_iUnion₂.mpr ⟨f x,h,e,⟨ux,xv⟩,rfl⟩⟩⟩

/-- The selected heights contain the two endpoint heights of every refined
piece. No selected height can occur strictly between them. -/
lemma neighbours (cf : ContinuousOn f (Icc a b))
    (above : ∀ z, z ∈ E ↔ z ∈ Icc a b ∧ f z ∈ H)
    (e : Next E x y) (l : Straight f x y) : Adj H (f x) (f y) := by
  have hx := (above x).mp e.left
  have hy := (above y).mp e.right
  have cont := cf.mono (Icc_subset_Icc hx.1.1 hy.1.2)
  have no (h : ℝ) (hh : h ∈ H) (im : h ∈ f '' Icc x y) (lx : f x ≠ h) (ly : f y ≠ h) :
      False := by
    obtain ⟨z,hz,rfl⟩ := im
    have hz' : z ∈ E := (above z).mpr ⟨Icc_subset_Icc hx.1.1 hy.1.2 hz,hh⟩
    exact e.gap z hz' (hz.1.lt_of_ne (fun k => lx (congrArg _ k)))
      (hz.2.lt_of_ne (fun k => ly (congrArg _ k.symm)))
  have diff : f x ≠ f y := fun d => e.lt.ne (l.inj (left_mem_Icc.mpr e.lt.le)
    (right_mem_Icc.mpr e.lt.le) d)
  rcases diff.lt_or_gt with lt|lt
  · exact .inl ⟨hx.2,hy.2,lt, fun h hh u v =>
      no h hh (intermediate_value_Icc e.lt.le cont ⟨u.le,v.le⟩) u.ne v.ne'⟩
  · exact .inr ⟨hy.2,hx.2,lt, fun h hh u v =>
      no h hh (intermediate_value_Icc' e.lt.le cont ⟨u.le,v.le⟩) v.ne' u.ne⟩

theorem refineAt (P : Mesh a b D) (cf : ContinuousOn f (Icc a b))
    (hf : ∀ x y, Next D x y → Straight f x y) (covers : ∀ x ∈ D, f x ∈ H) :
    ∃ E, D ⊆ E ∧ (∀ x, x ∈ E ↔ x ∈ Icc a b ∧ f x ∈ H) ∧ Refined a b f E H := by
  let E := (cut_finite P hf H).toFinset
  have above (x : ℝ) : x ∈ E ↔ x ∈ Icc a b ∧ f x ∈ H := by simp [E]
  have sub : D ⊆ E := fun x hx => (above x).mpr ⟨P.inside _ hx,covers x hx⟩
  have mesh : Mesh a b E := ⟨sub P.lo,sub P.hi,fun x hx => ((above x).mp hx).1⟩
  have straight (x y : ℝ) (e : Next E x y) : Straight f x y := by
    obtain ⟨u,v,k,l,r⟩ := MeshCover P (mesh.inside x e.left).1 (mesh.inside y e.right).2
      (.inl e.lt) (fun z hz => e.gap z (sub hz))
    exact (hf _ _ k).mono l r
  exact ⟨E,sub,above,mesh,straight,fun x y e => neighbours cf above e (straight x y e)⟩

/-- Both sides are cut using exactly the same union of heights. -/
theorem common (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc c d))
    (hf : Broken a b f) (hg : Broken c d g) :
    ∃ H D E, Refined a b f D H ∧ Refined c d g E H := by
  obtain ⟨A,ma,fa⟩ := hf
  obtain ⟨B,mb,gb⟩ := hg
  let H := A.image f ∪ B.image g
  obtain ⟨D,-,-,r⟩ := refineAt (H := H) ma cf fa (fun x hx => Finset.mem_union.mpr
    (.inl (Finset.mem_image_of_mem f hx)))
  obtain ⟨E,-,-,s⟩ := refineAt (H := H) mb cg gb (fun x hx => Finset.mem_union.mpr
    (.inr (Finset.mem_image_of_mem g hx)))
  exact ⟨H,D,E,r,s⟩
/-- Each new piece is strictly monotone onto the height interval
between the consecutive endpoint values, also on a descending piece. -/
lemma image_piece (r : Refined a b f D H) (cf : ContinuousOn f (Icc a b))
    (e : Next D x y) :
    (StrictMonoOn f (Icc x y) ∨ StrictAntiOn f (Icc x y)) ∧
    f '' Icc x y = Set.uIcc (f x) (f y) ∧ Adj H (f x) (f y) := by
  have ct := cf.mono (Icc_subset_Icc (r.mesh.inside _ e.left).1 (r.mesh.inside _ e.right).2)
  have st := (r.straight _ _ e).strict
  refine ⟨st, le_antisymm ?_ ?_, r.consecutive _ _ e⟩
  · rintro _ ⟨z,hz,rfl⟩
    have l := left_mem_Icc.mpr e.lt.le
    have k := right_mem_Icc.mpr e.lt.le
    rcases st with a|a
    · exact ⟨(min_le_left _ _).trans (a.monotoneOn l hz hz.1),
        (a.monotoneOn hz k hz.2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (a.antitoneOn hz k hz.2),
        (a.antitoneOn l hz hz.1).trans (le_max_left _ _)⟩
  · rcases le_total (f x) (f y) with l|l
    · rw [uIcc_of_le l]; exact intermediate_value_Icc e.lt.le ct
    · rw [uIcc_of_ge l]; exact intermediate_value_Icc' e.lt.le ct

end
end Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Refine

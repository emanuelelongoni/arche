import Arche.Lessons.Astra.GeoCurvesCurves1.Shared

namespace Arche.Lessons.Astra.GeoCurvesCurves1.Divide
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves1.Shared
open Arche.Lessons.EntirePaths.ResiduePaths
open Arche.Lessons.SecondProofs.Curves hiding side

variable {γ : ℝ → ℂ} {a b τ : ℝ} {w z : ℂ}

/-- Glue the endpoints and apply the Jordan theorem on the actual circle. -/
lemma jordan (p : Closed γ a b) (ab : a < b) (inj : InjOn γ (Ico a b)) :
    Divides (trace γ a b) := by
  let T := b - a
  have pos : 0 < T := sub_pos.mpr ab
  let _ : Fact (0 < T) := ⟨pos⟩
  have e : a + T = b := by unfold T; ring
  let f := AddCircle.liftIco T a γ
  have cf : Continuous f := AddCircle.liftIco_continuous (by rw [e,p.ends]) (by rw [e]; exact p.cont)
  have i : InjOn γ (Ico a (a+T)) := by rwa [e]
  have fi : Function.Injective f := by
    intro x y he
    apply (AddCircle.equivIco T a).injective
    apply Subtype.ext
    exact i (AddCircle.equivIco T a x).property (AddCircle.equivIco T a y).property he
  have eq : range f = trace γ a b := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨AddCircle.equivIco T a x, Ico_subset_Icc_self ?_, rfl⟩
      simpa only [e] using (AddCircle.equivIco T a x).property
    · rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with rfl|lt
      · exact ⟨(a : AddCircle T),
          (AddCircle.liftIco_coe_apply (by rw [e]; exact ⟨le_rfl,ab⟩)).trans p.ends⟩
      · exact ⟨(t : AddCircle T), AddCircle.liftIco_coe_apply (by rw [e]; exact ⟨ht.1,lt⟩)⟩
  let h := (AddCircle.homeomorphCircle pos.ne').symm
  have d := Arche.Lessons.SecondProofs.JordanWells.jordan (f ∘ h)
    (cf.comp h.continuous) (fi.comp h.injective)
  rwa [h.surjective.range_comp,eq] at d

/-- A nontrivial piece cannot have zero speed throughout its interior. -/
lemma onPiece (inj : InjOn γ (Ico a b)) {u v : ℝ} (au : a ≤ u) (uv : u < v) (vb : v ≤ b)
    (d : ContDiffOn ℝ 1 γ (Icc u v)) :
    ∃ t ∈ Ioo u v, deriv γ t ≠ 0 := by
  by_contra! h
  obtain ⟨x,ux,xv⟩ := exists_between uv
  obtain ⟨y,xy,yv⟩ := exists_between xv
  have hd := (onePiece d uv.le).1
  have m := (convex_Ioo u v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt)
    (fun s hs => show ‖deriv γ s‖ ≤ 0 by rw [h s hs,norm_zero])
    ⟨ux,xv⟩ ⟨ux.trans xy,yv⟩
  rw [zero_mul] at m
  have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm m (norm_nonneg _)))
  exact xy.ne (inj ⟨au.trans ux.le, xv.trans_le vb⟩
    ⟨au.trans (ux.trans xy).le, yv.trans_le vb⟩ eq.symm)

/-- In every allowed partition there is such an interior point. -/
theorem existsOn (ab : a < b) (inj : InjOn γ (Ico a b))
    (n : ℕ) (t : ℕ → ℝ) (mt : Monotone t) (ha : t 0 = a) (hb : t n = b)
    (pieces : ∀ i < n, ContDiffOn ℝ 1 γ (Icc (t i) (t (i+1)))) :
    ∃ i < n, ∃ s ∈ Ioo (t i) (t (i+1)), RegularAt γ a b s := by
  have ex : ∃ i < n, t i < t (i+1) := by
    by_contra! h
    have same (i) (hi : i ≤ n) : t i = a := by
      induction i with
      | zero => exact ha
      | succ i ih => exact (le_antisymm (h i hi) (mt i.le_succ)).trans (ih (Nat.le_of_succ_le hi))
    exact ab.ne ((same n le_rfl).symm.trans hb)
  obtain ⟨i,hi,lt⟩ := ex
  have au := ha.ge.trans (mt i.zero_le)
  have vb := (mt (show i + 1 ≤ n from hi)).trans hb.le
  obtain ⟨s,hs,d⟩ := onPiece inj au lt vb (pieces i hi)
  exact ⟨i, hi, s, hs, ⟨_,_,Icc_subset_Icc au vb,hs,pieces i hi⟩, d⟩
end
end Arche.Lessons.Astra.GeoCurvesCurves1.Divide


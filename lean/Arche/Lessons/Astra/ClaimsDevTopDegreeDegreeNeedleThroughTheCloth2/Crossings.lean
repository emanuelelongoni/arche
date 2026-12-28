import Arche.Lessons.Degree.HairyBallDegree
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth2.Crossings
open Arche.Lessons.Degree.Degree Metric Set Complex
open scoped ContDiff Topology

open Filter

lemma count (f : ℝ → ℝ) (c : ContinuousOn f (Icc 0 1)) (endpt : f 1 = 3)
    (reg : ∀ x ∈ Ioo (0:ℝ) 1, f x = 1 → HasDerivAt f (deriv f x) x ∧ deriv f x ≠ 0)
    (s : Finset ℝ) (l : ℝ) (hl : 0 ≤ l) (lt : l < 1) (nl : f l ≠ 1)
    (roots : ∀ x, x ∈ s ↔ l < x ∧ x < 1 ∧ f x = 1) :
    2 * (s.filter fun x => 0 < deriv f x).card = s.card + if f l < 1 then 1 else 0 := by
  induction s using Finset.induction_on_min generalizing l with
  | empty =>
    have hn : ¬ f l < 1 := by
      intro h
      obtain ⟨x,hx,e⟩ := intermediate_value_Ioo lt.le
        (c.mono (Icc_subset_Icc hl le_rfl)) (show (1:ℝ) ∈ Ioo (f l) (f 1) from ⟨h,by linarith⟩)
      exact Finset.notMem_empty _ ((roots x).mpr ⟨hx.1,hx.2,e⟩)
    simp [hn]
  | insert a s hs ih =>
    have no : a ∉ s := fun ha => (hs a ha).false
    obtain ⟨la,au,fa⟩ := (roots a).mp (Finset.mem_insert_self _ _)
    obtain ⟨hd,ne⟩ := reg a ⟨hl.trans_lt la,au⟩ fa
    have H : ∀ᶠ y in 𝓝[≠] a, 0 < (f y - 1) / (y - a) * deriv f a := by
      simpa only [slope_def_field,fa] using
        (hd.tendsto_slope.mul_const (deriv f a)).eventually (lt_mem_nhds (mul_self_pos.mpr ne))
    obtain ⟨x,hx,lx,sx⟩ := (self_mem_nhdsWithin.and
      (((lt_mem_nhds la).filter_mono nhdsWithin_le_nhds).and
      (H.filter_mono (nhdsWithin_mono a Iio_subset_compl_singleton)))).exists
    change x < a at hx
    have early (y : ℝ) (hy : y ∈ Ioo l x) (e : f y = 1) : False := by
      rcases Finset.mem_insert.mp ((roots y).mpr ⟨hy.1,hy.2.trans (hx.trans au),e⟩) with rfl|h
      · linarith [hy.2]
      · linarith [hs y h,hy.2]
    have cx := c.mono (Icc_subset_Icc hl (hx.trans au).le)
    have close : ∀ᶠ y in 𝓝 a, ∀ z ∈ s, y < z :=
      (eventually_all_finset s).mpr fun z hz => gt_mem_nhds (hs z hz)
    obtain ⟨y,ay,uy,small,sy⟩ := (self_mem_nhdsWithin.and
      ((((gt_mem_nhds au).and close).filter_mono nhdsWithin_le_nhds).and
      (H.filter_mono (nhdsWithin_mono a Ioi_subset_compl_singleton)))).exists
    change a < y at ay
    have tail (ny : f y ≠ 1) := ih y (hl.trans (la.trans ay).le) uy ny (by
      intro z
      constructor
      · intro hz
        have h := (roots z).mp (Finset.mem_insert_of_mem hz)
        exact ⟨small z hz,h.2⟩
      · rintro ⟨yz,zu,ez⟩
        exact (Finset.mem_insert.mp ((roots z).mpr ⟨la.trans (ay.trans yz),zu,ez⟩)).resolve_left
          (ay.trans yz).ne')
    rw [div_mul_eq_mul_div, lt_div_iff_of_neg (sub_neg.mpr hx),zero_mul] at sx
    rw [div_mul_eq_mul_div, lt_div_iff₀ (sub_pos.mpr ay),zero_mul] at sy
    rw [Finset.filter_insert,Finset.card_insert_of_notMem no]
    rcases lt_or_gt_of_ne ne with neg|pos
    · have fx : 1 < f x := by nlinarith
      have fy : f y < 1 := by nlinarith
      have fl : ¬ f l < 1 := by
        intro h
        obtain ⟨z,hz,e⟩ := intermediate_value_Ioo lx.le cx (show (1:ℝ) ∈ Ioo (f l) (f x) from ⟨h,fx⟩)
        exact early z hz e
      simpa [neg.not_gt,fl,fy] using tail fy.ne
    · have fx : f x < 1 := by nlinarith
      have fy : 1 < f y := by nlinarith
      have fl : f l < 1 := by
        by_contra! h
        obtain ⟨z,hz,e⟩ := intermediate_value_Ioo' lx.le cx
          (show (1:ℝ) ∈ Ioo (f x) (f l) from ⟨fx,h.lt_of_ne nl.symm⟩)
        exact early z hz e
      have t := tail fy.ne'
      simp [fy.not_gt] at t
      rw [if_pos pos,Finset.card_insert_of_notMem (by simp [no]),if_pos fl]
      omega

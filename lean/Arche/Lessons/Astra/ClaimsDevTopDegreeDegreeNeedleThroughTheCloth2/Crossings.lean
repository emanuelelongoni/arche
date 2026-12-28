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
    obtain ⟨x,hx,lx,sx⟩ := (Eventually.and (show ∀ᶠ x in 𝓝[<] a, x < a from self_mem_nhdsWithin)
      ((Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds la)).and
      (H.filter_mono (nhdsWithin_mono a (show Iio a ⊆ {a}ᶜ from fun _ h => (mem_Iio.mp h).ne))))).exists
    change x < a at hx
    have early (y : ℝ) (hy : y ∈ Ioo l x) (e : f y = 1) : False := by
      rcases Finset.mem_insert.mp ((roots y).mpr ⟨hy.1,hy.2.trans (hx.trans au),e⟩) with rfl|h
      · linarith [hy.2]
      · linarith [hs y h,hy.2]
    have cx := c.mono (Icc_subset_Icc hl (hx.trans au).le)
    have close : ∀ᶠ y in 𝓝 a, ∀ z ∈ s, y < z :=
      (eventually_all_finset s).mpr fun z hz => gt_mem_nhds (hs z hz)
    obtain ⟨y,ay,⟨uy,small⟩,sy⟩ := (Eventually.and (show ∀ᶠ x in 𝓝[>] a, a < x from self_mem_nhdsWithin)
      ((((show ∀ᶠ y in 𝓝 a, y < 1 from gt_mem_nhds au).and close).filter_mono nhdsWithin_le_nhds).and
      (H.filter_mono (nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun _ h => (mem_Ioi.mp h).ne.symm))))).exists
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
      rw [ite_eq_left pos,Finset.card_insert_of_notMem (by simp [no]),ite_eq_left fl]
      omega

theorem certificate (f : ℝ → ℝ) (d : DifferentiableOn ℝ f (Icc 0 1))
    (a : f 0 = -2) (b : f 1 = 3)
    (n : {x ∈ Icc (0:ℝ) 1 | f x = 1}.ncard = 9)
    (reg : ∀ x ∈ Icc (0:ℝ) 1, f x = 1 → deriv f x ≠ 0) :
    {x ∈ Icc (0:ℝ) 1 | f x = 1 ∧ 0 < deriv f x}.ncard = 5 := by
  have fin := Set.finite_of_ncard_ne_zero (n.trans_ne (by decide))
  rw [ncard_eq_toFinset_card _ fin] at n
  have h := count f d.continuousOn b (fun x hx e =>
    ⟨(d.differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt,reg x (Ioo_subset_Icc_self hx) e⟩)
    fin.toFinset 0 le_rfl zero_lt_one (by linarith) (by
      intro x
      rw [fin.mem_toFinset]
      exact ⟨fun ⟨⟨u,v⟩,e⟩ => ⟨u.lt_of_ne (by rintro rfl; linarith),
        v.lt_of_ne (by rintro rfl; linarith),e⟩,fun ⟨u,v,e⟩ => ⟨⟨u.le,v.le⟩,e⟩⟩)
  have eq : {x ∈ Icc (0:ℝ) 1 | f x = 1 ∧ 0 < deriv f x} =
      ↑(fin.toFinset.filter fun x => 0 < deriv f x) := by
    ext x
    simp [and_assoc]
  rw [eq,Set.ncard_coe_finset]
  rw [n,ite_eq_left (by linarith : f 0 < 1)] at h
  omega
end Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth2.Crossings

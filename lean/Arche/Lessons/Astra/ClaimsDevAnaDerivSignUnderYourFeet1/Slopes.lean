import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaDerivSignUnderYourFeet1.Slopes

open Real

noncomputable def f (x : ℝ) := x + 2*x^2*Real.sin (1/x)

private theorem formula (x : ℝ) (hx : 0 < x) :
    HasDerivAt f (1 + 4*x*sin (1/x) - 2*cos (1/x)) x := by
  have h := hasDerivAt_id' x
  have r := (hasDerivAt_const x (1 : ℝ)).div h hx.ne'
  unfold f
  convert h.add (((h.pow 2).const_mul 2).mul r.sin) using 1
  norm_num
  field_simp
  ring

theorem smooth (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ f x :=
  (formula x hx).differentiableAt

theorem slopes (n : ℕ) (hn : 1 ≤ n) :
    let a := 1/(Real.pi * (2*(n:ℝ)+1))
    let b := 1/(2*Real.pi*n)
    let c := 1/(Real.pi * (2*(n:ℝ)-1))
    0 < a ∧ a < b ∧ b < c ∧ HasDerivAt f 3 a ∧ HasDerivAt f (-1) b ∧ HasDerivAt f 3 c := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < 2*(n:ℝ)-1 := by linarith
  have h1 : 0 < 2*π*n := by positivity
  have h2 : 0 < π*(2*(n:ℝ)-1) := by positivity
  dsimp only
  refine ⟨by positivity, one_div_lt_one_div_of_lt h1 (by linarith [pi_pos]),
    one_div_lt_one_div_of_lt h2 (by linarith [pi_pos]), ?_, ?_, ?_⟩
  · convert formula (1/(π * (2*(n:ℝ)+1))) (by positivity) using 1
    rw [one_div_one_div, show π * (2*(n:ℝ)+1) = π + n*(2*π) by ring,
      sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi,sin_pi,cos_pi]
    ring
  · convert formula (1/(2*π*n)) (by positivity) using 1
    rw [one_div_one_div, show 2*π*n = 0 + n*(2*π) by ring,
      sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi,sin_zero,cos_zero]
    ring
  · convert formula (1/(π * (2*(n:ℝ)-1))) (by positivity) using 1
    rw [one_div_one_div, show π * (2*(n:ℝ)-1) = n*(2*π)-π by ring,
      sin_nat_mul_two_pi_sub,cos_nat_mul_two_pi_sub,sin_pi,cos_pi]
    ring


open Filter Set Topology

lemma peak (g : ℝ → ℝ) (a b r s : ℝ) (hab : a < b)
    (cg : ContinuousOn g (Icc a b)) (dg : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t)
    (da : HasDerivAt g r a) (db : HasDerivAt g s b) (hr : 0 < r) (hs : s < 0) :
    ∃ u ∈ Ioo a b, HasDerivAt g 0 u ∧ g a < g u ∧ g b < g u := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) cg
  have up : g a < g u := by
    have ev := (hasDerivAt_iff_tendsto_slope.mp da).eventually (eventually_gt_nhds hr)
    obtain ⟨t,ht,ht'⟩ := ((ev.filter_mono (nhdsGT_le_nhdsNE a)).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT hab))).exists
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr ht'.1), zero_mul] at ht
    exact (sub_pos.mp ht).trans_le (hm (Ioo_subset_Icc_self ht'))
  have down : g b < g u := by
    have ev := (hasDerivAt_iff_tendsto_slope.mp db).eventually (eventually_lt_nhds hs)
    obtain ⟨t,ht,ht'⟩ := ((ev.filter_mono (nhdsLT_le_nhdsNE b)).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT hab))).exists
    rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr ht'.2), zero_mul] at ht
    exact (sub_pos.mp ht).trans_le (hm (Ioo_subset_Icc_self ht'))
  have ha := hu.1.lt_of_ne (fun h => up.ne (congrArg g h))
  have hb := hu.2.lt_of_ne (fun h => down.ne (congrArg g h.symm))
  have hd := (dg u hu).hasDerivAt
  rw [(hm.isLocalMax (Icc_mem_nhds ha hb)).deriv_eq_zero] at hd
  exact ⟨u,⟨ha,hb⟩,hd,up,down⟩

theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    let a := 1/(Real.pi * (2*(n:ℝ)+1))
    let b := 1/(2*Real.pi*n)
    let c := 1/(Real.pi * (2*(n:ℝ)-1))
    HasDerivAt f 3 a ∧ HasDerivAt f (-1) b ∧ HasDerivAt f 3 c ∧
    ∃ u ∈ Ioo a b, ∃ v ∈ Ioo b c, u < v ∧ f v < f u ∧
      HasDerivAt f 0 u ∧ HasDerivAt f 0 v := by
  intro a b c
  obtain ⟨ha,hab,hbc,da,db,dc⟩ := slopes n hn
  have df : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t :=
    fun t ht => smooth t (ha.trans_le ht.1)
  have dg : ∀ t ∈ Icc b c, DifferentiableAt ℝ (-f) t :=
    fun t ht => (smooth t ((ha.trans hab).trans_le ht.1)).neg
  obtain ⟨u,hu,du,_,fu⟩ := peak f a b 3 (-1) hab
    (fun t ht => (df t ht).continuousAt.continuousWithinAt) df da db (by norm_num) (by norm_num)
  obtain ⟨v,hv,dv,fv,_⟩ := peak (-f) b c (-(-1)) (-3) hbc
    (fun t ht => (dg t ht).continuousAt.continuousWithinAt) dg db.neg dc.neg (by norm_num) (by norm_num)
  refine ⟨da,db,dc,u,hu,v,hv,hu.2.trans hv.1,?_,du,?_⟩
  · exact lt_trans (by simpa using fv : f v < f b) fu
  · simpa using dv.neg

end Arche.Lessons.Astra.ClaimsDevAnaDerivSignUnderYourFeet1.Slopes

import Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Boundary
noncomputable section

open Set Filter Topology Real
open Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Shared

variable {b : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (h : Shared.Flow b u)

def Good (u : ℝ → ℝ → ℝ) : Set ℝ :=
  {a | ∀ t ∈ Ici (0:ℝ), u a t ≤ π/2}

def path (u : ℝ → ℝ → ℝ) (a t : ℝ) := tan (u a t)

include h

lemma tcont (a : ℝ) : ContinuousOn (u a) (Ici 0) :=
  fun t ht => (h.ode a t ht).continuousWithinAt

lemma above (a z s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) (hz : z ≤ u a s)
    (pos : ∀ r ≥ s, 0 < angle b r z) : z ≤ u a t := by
  have sub : Icc s t ⊆ Ici (0:ℝ) := fun _ hr => hs.trans hr.1
  have f := image_le_of_deriv_right_lt_deriv_boundary
    (B := fun _ => -z) (B' := fun _ => 0)
    (f := fun r => -u a r) (f' := fun r => -angle b r (u a r))
    ((tcont h a).neg.mono sub)
    (fun r hr => ((h.ode a r (hs.trans hr.1)).mono (Ici_subset_Ici.mpr (hs.trans hr.1))).neg)
    (neg_le_neg hz) (fun r => hasDerivAt_const r (-z))
    (fun r hr e => by rw [neg_inj.mp e]; exact neg_neg_of_pos (pos r hr.1))
    (right_mem_Icc.mpr ht)
  exact neg_le_neg_iff.mp f

lemma lower (a t : ℝ) (ht : 0 ≤ t) : -(π/2) < u a t := by
  apply lt_of_le_of_lt _ (h.order t ht (show a-1 < a by linarith))
  exact above h _ _ 0 t le_rfl ht (by rw [h.init]; exact (neg_pi_div_two_lt_arctan _).le)
    (fun r _ => by simp [angle])

lemma inside (a : ℝ) (ha : a ∈ Good u) (t : ℝ) (ht : 0 ≤ t) : u a t < π/2 := by
  refine lt_of_le_of_ne (ha t ht) (fun e => ?_)
  have pt : 0 < t := ht.lt_of_ne (by rintro rfl; rw [h.init] at e; exact (arctan_lt_pi_div_two _).ne e)
  have mx : IsLocalMax (u a) t := by
    filter_upwards [Ici_mem_nhds pt] with s hs
    exact (ha s hs).trans_eq e.symm
  have d := mx.hasDerivAt_eq_zero ((h.ode a t ht).hasDerivAt (Ici_mem_nhds pt))
  simp [angle,e] at d

lemma path_zero (a : ℝ) : path u a 0 = a := by simp [path,h.init]

lemma deriv_path (a t : ℝ) (ht : 0 ≤ t) (ok : u a t < π/2) :
    HasDerivWithinAt (path u a) (rhs b t (path u a t)) (Ici 0) t := by
  have co := (cos_pos_of_mem_Ioo ⟨lower h a t ht,ok⟩).ne'
  apply ((hasDerivAt_tan co).comp_hasDerivWithinAt t (h.ode a t ht)).congr_deriv
  unfold angle rhs path
  rw [tan_eq_sin_div_cos]
  field_simp

lemma scalar (a : ℝ) (ha : a ∈ Good u) : Scalar b (path u a) :=
  fun t ht => deriv_path h a t ht (inside h a ha t ht)


lemma closed : IsClosed (Good u) := by
  have E : Good u = ⋂ t : ℝ, ⋂ _ : 0 ≤ t, {a | u a t ≤ π/2} := by
    ext a
    simp [Good]
  rw [E]
  exact isClosed_iInter fun t => isClosed_iInter fun ht =>
    isClosed_le (h.cont t ht) continuous_const

lemma escapes (a : ℝ) (bad : a ∉ Good u) :
    ∃ T : ℝ, 0 < T ∧ u a T = π/2 ∧
      (∀ t ∈ Ico 0 T, u a t < π/2) ∧ Tendsto (path u a) (𝓝[<] T) atTop := by
  change ¬ ∀ t : ℝ, 0 ≤ t → u a t ≤ π/2 at bad
  push Not at bad
  obtain ⟨r,hr,gt⟩ := bad
  let S := {t : ℝ | 0 ≤ t ∧ u a t = π/2}
  have c : Continuous (fun t : ℝ => u a (max t 0)) :=
    (tcont h a).comp_continuous (continuous_id.max continuous_const) (fun t => show (0:ℝ) ≤ max t 0 from le_max_right _ _)
  have cl : IsClosed S := by
    have e : S = Ici 0 ∩ {t | u a (max t 0) = π/2} := by
      ext t
      simp only [S,mem_ofPred_eq,mem_inter_iff,mem_Ici]
      by_cases ht : 0 ≤ t <;> simp [ht]
    rw [e]
    exact isClosed_Ici.inter (isClosed_eq c continuous_const)
  have first : u a 0 < π/2 := by rw [h.init]; exact arctan_lt_pi_div_two _
  have hit (s : ℝ) (hs : 0 ≤ s) (hs' : π/2 ≤ u a s) : ∃ t ∈ S, t ≤ s := by
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hs ((tcont h a).mono Icc_subset_Ici_self)
      (show π/2 ∈ Icc (u a 0) (u a s) from ⟨first.le,hs'⟩)
    exact ⟨t,⟨ht.1,eq⟩,ht.2⟩
  obtain ⟨w,hw,_⟩ := hit r hr gt.le
  let T := sInf S
  have bd : BddBelow S := ⟨0,fun _ ht => ht.1⟩
  have ht : T ∈ S := cl.csInf_mem ⟨w,hw⟩ bd
  have pos : 0 < T := ht.1.lt_of_ne (by intro e; exact first.ne (e.symm ▸ ht.2 : u a 0 = π/2))
  have before (s : ℝ) (hs : s ∈ Ico 0 T) : u a s < π/2 := by
    by_contra! hge
    obtain ⟨t,mem,le⟩ := hit s hs.1 hge
    exact hs.2.not_ge ((csInf_le bd mem).trans le)
  refine ⟨T,pos,ht.2,before,tendsto_tan_pi_div_two.comp ?_⟩
  have ct := (tcont h a).continuousAt (Ici_mem_nhds pos)
  refine tendsto_nhdsWithin_iff.mpr ⟨ht.2 ▸ ct.continuousWithinAt,?_⟩
  filter_upwards [Ico_mem_nhdsLT pos] with s hs using before s hs

lemma larger (a : ℝ) (ha : a ∈ Good u) (lim : Tendsto (path u a) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) : ∃ w ∈ Good u, a < w := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))
  obtain ⟨s,hs,ns,small⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_ge_atTop N).and (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))))).exists
  let z := arctan (1/2)
  have uz : u a s < z := by
    have d := arctan_strictMono small
    unfold path at d
    rwa [arctan_tan (lower h _ _ hs) (inside h a ha s hs)] at d
  have near : ∀ᶠ w in 𝓝[>] a, u w s < z :=
    ((h.cont s hs).continuousAt.continuousWithinAt).eventually (gt_mem_nhds uz)
  obtain ⟨w,hw,aw⟩ := (near.and self_mem_nhdsWithin).exists
  refine ⟨w,?_,aw⟩
  intro t ht
  rcases le_total t s with le|le
  · by_contra! e
    have ge := above h w (π/2) t s ht le e.le (fun _ _ => by simp [angle])
    exact (arctan_lt_pi_div_two _).not_ge (ge.trans hw.le)
  · have neg (r : ℝ) (hr : s ≤ r) : angle b r z < 0 := by
      have co := cos_arctan_pos (1/2)
      have e : sin z = (1/2) * cos z := by
        exact (div_eq_iff co.ne').mp (by rw [← tan_eq_sin_div_cos]; exact tan_arctan _)
      unfold angle
      rw [e]
      have cp : 0 < cos z := co
      nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr (hN r (ns.trans hr))) (sq_pos_of_pos cp)]
    have bound := image_le_of_deriv_right_lt_deriv_boundary
      (B := fun _ => z) (B' := fun _ => 0) (f := u w) (f' := fun r => angle b r (u w r))
      ((tcont h w).mono (show Icc s t ⊆ Ici 0 from fun _ hr => hs.trans hr.1))
      (fun r hr => (h.ode w r (hs.trans hr.1)).mono (Ici_subset_Ici.mpr (hs.trans hr.1)))
      hw.le (fun r => hasDerivAt_const r z) (fun r hr e => by rw [e]; exact neg r hr.1)
      (right_mem_Icc.mpr le)
    exact bound.trans (arctan_lt_pi_div_two _).le

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Boundary

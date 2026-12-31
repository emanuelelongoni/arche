import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Rims

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Round
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

open Rims

lemma gamma_pos : 0 < gamma := by norm_num [gamma]
@[fun_prop] lemma clip_smooth : ContDiff ℝ ∞ clip := by
  have t := Real.smoothTransition.contDiff (n := ⊤)
  unfold clip
  fun_prop

lemma clip_top {t : ℝ} (h : gamma ≤ t) : clip t = 1 := by
  have ht : 1 ≤ 2*t/gamma-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ gamma_pos]
    linarith
  rw [clip,Real.smoothTransition.one_of_one_le ht]
  ring

lemma clip_id {t : ℝ} (h : t ≤ gamma/2) : clip t = t := by
  have ht : 2*t/gamma-1 ≤ 0 := by
    rw [sub_nonpos,div_le_iff₀ gamma_pos]
    linarith
  rw [clip,Real.smoothTransition.zero_of_nonpos ht,zero_mul,add_zero]

lemma clip_pos {t : ℝ} (h : 0 < t) : 0 < clip t := by
  by_cases q : gamma ≤ t
  · rw [clip_top q]; norm_num
  have s : t < 1 := lt_trans (lt_of_not_ge q) (by norm_num [gamma])
  exact add_pos_of_pos_of_nonneg h (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))

lemma clip_nn {t : ℝ} : 0 ≤ clip t ↔ 0 ≤ t := by
  rcases le_or_gt t 0 with l|l
  · rw [clip_id (l.trans (by linarith [gamma_pos]))]
  exact iff_of_true (clip_pos l).le l.le

lemma clip_zero {t : ℝ} : clip t = 0 ↔ t = 0 := by
  rcases le_or_gt t 0 with l|l
  · rw [clip_id (l.trans (by linarith [gamma_pos]))]
  exact iff_of_false (clip_pos l).ne' l.ne'

lemma clip_le (t : ℝ) : clip t ≤ 1 := by
  by_cases l : gamma ≤ t
  · rw [clip_top l]
  have s : t < 1 := lt_trans (lt_of_not_ge l) (by norm_num [gamma])
  unfold clip
  nlinarith [Real.smoothTransition.le_one (2*t/gamma-1)]

variable (i : Rim n) (q : Plane)

@[fun_prop] lemma height_smooth (n : ℕ) : ContDiff ℝ ∞ (height n) := by
  unfold height
  exact contDiff_prod (f := fun i : Rim n => clip ∘ quartic i) (t := Finset.univ) fun i _ => clip_smooth.comp (quartic_smooth i)

@[fun_prop] lemma height_cont (n : ℕ) : Continuous (height n) := (height_smooth n).continuous

lemma one_factor (h : 0 ≤ coreGap i q) : clip (quartic i q) = 1 :=
  clip_top (quartic_bound i q h)

lemma on_core (h : q ∈ core n) : height n q = 1 :=
  Finset.prod_eq_one fun j _ => one_factor j q (h j)

lemma near_one_rim (h : coreGap i q ≤ 0) : height n q = clip (quartic i q) := by
  unfold height
  exact Finset.prod_eq_single_of_mem i (Finset.mem_univ _) fun j _ ne =>
    one_factor j q (separated q (Ne.symm ne) h).le

lemma below_core (h : quartic i q ≤ 0) : coreGap i q < 0 :=
  lt_of_not_ge fun bad => gamma_pos.not_ge ((quartic_bound i q bad).trans h)

lemma height_nn : 0 ≤ height n q ↔ q ∈ Q n := by
  constructor
  · intro hn j
    by_contra! h
    rw [near_one_rim j q (below_core j q h.le).le,clip_nn] at hn
    exact h.not_ge hn
  · intro h
    exact Finset.prod_nonneg fun j _ => clip_nn.mpr (h j)

lemma height_le (h : q ∈ Q n) : height n q ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => clip_nn.mpr (h j)) fun _ _ => clip_le _

lemma height_zero : height n q = 0 ↔ ∃ j : Rim n, quartic j q = 0 := by
  simp only [height,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,clip_zero]

lemma four_smul (t : ℝ) (z : Plane) : fourth (t • z) = t^4 * fourth z := by
  simp only [fourth,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma exact_near (h : quartic i q = 0) : height n =ᶠ[𝓝 q] quartic i := by
  have x := below_core i q h.le
  have l : quartic i q < gamma/2 := by rw [h]; linarith [gamma_pos]
  filter_upwards [(core_cont i).continuousAt (gt_mem_nhds x),
    (quartic_cont i).continuousAt (gt_mem_nhds l)] with z hz lt
  exact (near_one_rim i z (le_of_lt hz)).trans (clip_id (le_of_lt lt))

/-- The nonzero radial derivative at a zero of the product. -/
theorem transverse {q : Plane} (h : height n q = 0) :
    ∃ v, fderiv ℝ (height n) q v ≠ 0 := by
  obtain ⟨i,hi⟩ := (height_zero q).mp h
  let z := coords i q
  have hz : fourth z = rimRad i ^ 4 := (gap_zero i).mp hi
  let u := fun t : ℝ => point i (t • z)
  have eu : u 1 = q := by simp [u,z]
  have du : DifferentiableAt ℝ u 1 := by unfold u point; fun_prop
  have d := ((quartic_smooth i).differentiable (by simp) (u 1)).hasFDerivAt.comp_hasDerivAt 1
    du.hasDerivAt
  have eq : quartic i ∘ u = fun t : ℝ => sign i * (t^4*fourth z - rimRad i^4) := by
    funext t
    simp [quartic,gap,u,four_smul]
  rw [eq,eu] at d
  have d' := ((((hasDerivAt_id' (1:ℝ)).pow 4).mul_const (fourth z)).sub_const
    (rimRad i^4)).const_mul (sign i)
  refine ⟨deriv u 1,?_⟩
  rw [(exact_near i q hi).fderiv_eq,d.unique d',hz]
  have a := (radii i).1
  have b := sign_ne i
  simp [b,a.ne']

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Round

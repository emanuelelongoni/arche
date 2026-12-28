import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Energy
import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Powers
import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Shared
import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Curves
import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Symmetry
import Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Stiff
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Clock
open Shared Curves Filter Topology Set Real Arche.Lessons.LinearOde.Sturm
noncomputable section
variable {V : ℝ → ℝ} {a h w : ℝ} {x : ℝ → ℝ}

lemma twice (hx : Motion V a h x) {s : ℝ} (hs : Adj (deriv x) 0 s)
    (symm : ∀ u, deriv x u = 0 → ∀ t, x (2*u-t) = x t) : Least x (2*s) := by
  have even (t) : x (-t) = x t := by simpa using symm 0 hx.2.1 t
  refine ⟨⟨by linarith [hs.1],fun t => ?_⟩,?_⟩
  · rw [show t+2*s = 2*s - -t by ring, symm s hs.2.2.1,even]
  rintro T ⟨ht,per⟩
  by_contra! small
  have id : (x ∘ fun t => T-t) = x := by
    funext t
    change x (T-t) = x t
    rw [show T-t = -t+T by ring,per,even]
  have hd := (hx.2.2 (T-T/2)).1.comp (T/2) ((hasDerivAt_id' (T/2)).const_sub T)
  change HasDerivAt (x ∘ fun t => T-t) (deriv x (T-T/2) * -1) (T/2) at hd
  rw [id,show T-T/2 = T/2 by ring] at hd
  exact hs.2.2.2 (T/2) ⟨by linarith,by linarith⟩
    (by linarith [hd.unique (hx.2.2 (T/2)).1])

lemma smooth (h : ContDiffAt ℝ 2 V a) :
    ContDiffAt ℝ 1 (deriv V) a ∧ ContinuousAt (deriv (deriv V)) a := by
  have d : ContDiffAt ℝ 1 (deriv V) a := h.derivWithin (by norm_num)
  exact ⟨d,(d.derivWithin (m := 0) (by norm_num)).continuousAt⟩

lemma turn {U : Set ℝ} {K : NNReal} (lip : LipschitzOnWith K (deriv V) U)
    (hx : Motion V a h x) (stay : ∀ t, x t ∈ U)
    (hc : ∀ t, ContDiffAt ℝ 2 V (x t)) (hne : deriv V (x 0) ≠ 0)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (lo : ∀ t, l^2 < deriv (deriv V) (x t)) (hi : ∀ t, deriv (deriv V) (x t) < r^2) :
    ∃ T, Least x T ∧ 2*π/r < T ∧ T < 2*π/l := by
  let q := fun t => deriv (deriv V) (x t)
  let u := fun t => -deriv V (x t)
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t =>
    (smooth (hc t)).2.comp (hx.2.2 t).1.continuousAt
  have sol : Sol univ 0 q (deriv x) u := by
    intro t _
    refine ⟨(hx.2.2 t).2.hasDerivWithinAt,?_⟩
    have d := ((smooth (hc t)).1.differentiableAt one_ne_zero).hasDerivAt
    apply HasDerivAt.hasDerivWithinAt
    exact (d.comp t (hx.2.2 t).1).neg.congr_deriv (by simp [q])
  obtain ⟨s,hs,hs',adj⟩ := Stiff.first hl hr cq sol lo hi hx.2.1 (neg_ne_zero.mpr hne)
  refine ⟨2*s,twice hx adj (Symmetry.reflect lip hx stay),?_,?_⟩
  · rw [mul_div_assoc]; linarith
  · rw [mul_div_assoc]; linarith

def Answer (V : ℝ → ℝ) (a w : ℝ) : Prop :=
  Data V a w ∧ 0 < w ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ x, Motion V a h x →
    ∃ T, Least x T ∧ |2*π/T - w| < ε ∧ |T - 2*π/w| < ε

lemma answer (d : Data V a w) (hw : 0 < w) : Answer V a w := by
  refine ⟨d,hw,fun ε he => ?_⟩
  have ct : ContinuousAt (fun z => 2*π/z) w :=
    continuousAt_const.div continuousAt_id hw.ne'
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp ct ε he
  let e := min (min w ε) δ / 2
  have ep : 0 < e := by unfold e; positivity
  have el : e < w ∧ e < ε ∧ e < δ := by
    have h : e < min (min w ε) δ := by unfold e at *; linarith
    exact ⟨(lt_min_iff.mp (lt_min_iff.mp h).1).1,(lt_min_iff.mp (lt_min_iff.mp h).1).2,
      (lt_min_iff.mp h).2⟩
  obtain ⟨K,U,hu,lip⟩ := (smooth d.2.2).1.exists_lipschitzOnWith
  have near : ∀ᶠ z in 𝓝 a, z ∈ U ∧ ContDiffAt ℝ 2 V z ∧
      (w-e)^2 < deriv (deriv V) z ∧ deriv (deriv V) z < (w+e)^2 ∧
      (z ≠ a → deriv V z ≠ 0) := by
    have pre : deriv (deriv V) a ∈ Ioo ((w-e)^2) ((w+e)^2) := by
      rw [d.1.2.2.deriv]
      exact ⟨by nlinarith [el.1],by nlinarith⟩
    filter_upwards [hu,d.2.2.eventually (by norm_num),
      (smooth d.2.2).2 (isOpen_Ioo.mem_nhds pre),
      eventually_nhdsWithin_iff.mp (d.1.2.2.eventually_ne (c := 0) (by positivity))]
      with z hz h1 h2 h3
    exact ⟨hz,h1,h2.1,h2.2,h3⟩
  filter_upwards [Energy.stays d _ near, self_mem_nhdsWithin] with h st hne
  intro x hx
  have stay := st x hx
  have ne : x 0 ≠ a := by
    rw [hx.1]
    exact fun heq => (show h ≠ 0 from hne) (by linarith)
  obtain ⟨T,least,lo,hi⟩ := turn lip hx (fun t => (stay t).1) (fun t => (stay t).2.1)
    ((stay 0).2.2.2.2 ne) (sub_pos.mpr el.1) (add_pos hw ep)
    (fun t => (stay t).2.2.1) (fun t => (stay t).2.2.2.1)
  have tp : 0 < T := least.1.1
  have fw : |2*π/T - w| < e := by
    rw [abs_lt]
    have l := (div_lt_iff₀ (add_pos hw ep)).mp lo
    have u := (lt_div_iff₀ (sub_pos.mpr el.1)).mp hi
    constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ tp]; nlinarith
    · rw [sub_lt_iff_lt_add,div_lt_iff₀ tp]; nlinarith
  have z := hh (x := 2*π/T) (by rw [Real.dist_eq]; exact fw.trans el.2.2)
  change dist (2*π/(2*π/T)) (2*π/w) < ε at z
  rw [Real.dist_eq,div_div_cancel₀ (by positivity : 2*π ≠ 0)] at z
  exact ⟨T,least,fw.trans el.2.1,z⟩

theorem small_periods :
    Answer (fun x => 2*x^2+x^3) 0 2 ∧ Answer (fun x => 2*x^4-4*x^2) 1 4 ∧
    Answer (fun x => 9*(x-log x)) 1 3 :=
  ⟨answer small1 (by norm_num),answer small2 (by norm_num),answer small3 (by norm_num)⟩

theorem which_keep_time :
    Answer (fun x => 3*x^2) 0 (√6) ∧ Data (fun x => x^4) 0 0 ∧
    Answer (fun x => 1-cos x) 0 1 ∧ Answer (fun x => x^2+x^4) 0 (√2) ∧
    Data (fun x => x^6) 0 0 ∧
    Powers.Scales (fun x => x^4) 2 ∧ Powers.Scales (fun x => x^6) 4 ∧
    Powers.Diverges (fun x => x^4) ∧ Powers.Diverges (fun x => x^6) :=
  ⟨answer keep1 (by positivity),keep2,answer keep3 one_pos,answer keep4 (by positivity),
   keep5,Powers.powers⟩
end
end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Clock


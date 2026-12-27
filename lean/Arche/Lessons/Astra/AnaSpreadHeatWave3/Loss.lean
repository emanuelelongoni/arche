import Arche.Lessons.Astra.AnaSpreadHeatWave3.Balance
open Filter Topology
namespace Arche.Lessons.Astra.AnaSpreadHeatWave3.Loss
open MeasureTheory Real Set
noncomputable section
def wave (ε t x : ℝ) := 1 / (1 + exp ((x-t/2)/(2*ε)))
def prim (y : ℝ) := y^3/6 - y^2/4

lemma left {ι : Type*} {l : Filter ι} {a : ι → ℝ} (h : Tendsto a l atBot) :
    Tendsto (fun i => 1/(1+exp (a i))) l (𝓝 1) := by
  simpa [Pi.div_def] using! (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_exp_atBot.comp h).const_add 1) (by norm_num)

lemma right {ι : Type*} {l : Filter ι} {a : ι → ℝ} (h : Tendsto a l atTop) :
    Tendsto (fun i => 1/(1+exp (a i))) l (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 (tendsto_exp_atTop.comp h))

lemma dissipation {ε : ℝ} (he : 0 < ε) (t : ℝ) :
    ε * (∫ x, (deriv (wave ε t) x)^2) = 1/12 := by
  let w := wave ε t
  have dw (x : ℝ) : HasDerivAt w (-1/(2*ε)*w x*(1-w x)) x := by
    have d := ((((hasDerivAt_id' x).sub_const (t/2)).div_const (2*ε)).exp.const_add 1)
    convert! d.inv (by positivity) using 1
    · ext y; simp [w,wave]
    · unfold w wave
      field_simp
      ring
  let F := fun x => prim (w x)
  let f := fun x => ε * (deriv w x)^2
  have df (x) : HasDerivAt F (f x) x := by
    convert! (((dw x).pow 3).div_const 6).sub (((dw x).pow 2).div_const 4) using 1
    simp [f,(dw x).deriv]
    field_simp
    ring
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (dw x).continuousAt
  have cf : Continuous f := by
    unfold f; simp_rw [fun x => (dw x).deriv]; fun_prop
  have hb : Tendsto w atBot (𝓝 1) :=
    left (a := fun x => (x-t/2)/(2*ε)) ((tendsto_div_const_atBot_of_pos
      (by positivity : 0 < 2*ε)).mpr (by simpa only [sub_eq_add_neg,id_eq] using tendsto_atBot_add_const_right atBot (-(t/2)) tendsto_id))
  have ht : Tendsto w atTop (𝓝 0) :=
    right (a := fun x => (x-t/2)/(2*ε)) ((tendsto_div_const_atTop_of_pos
      (by positivity : 0 < 2*ε)).mpr (by simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-(t/2)) tendsto_id))
  have cp : Continuous prim := by unfold prim; fun_prop
  have h : Tendsto (fun x => F x - F (-x)) atTop (𝓝 (1/12)) := by
    have q := (cp.continuousAt.tendsto.comp ht).sub
      ((cp.continuousAt.tendsto.comp hb).comp tendsto_neg_atTop_atBot)
    rw [show prim 0 - prim 1 = 1/12 by norm_num [prim]] at q
    exact q
  rw [← integral_const_mul]
  refine (aecover_Ioc (μ := volume) (α := ℝ) tendsto_neg_atTop_atBot tendsto_id).integral_eq_of_tendsto_of_nonneg_ae
    (f := f) _ (ae_of_all _ fun x => by unfold f; positivity)
    (fun x => cf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (h.congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  exact ((intervalIntegral.integral_of_le (by linarith : -x ≤ x)).symm.trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => df y) (cf.intervalIntegrable _ _))).symm

def jump (t x : ℝ) := if x ≤ t/2 then (1:ℝ) else 0
def energy (a b t : ℝ) := ∫ x in a..b, (jump t x)^2/2

lemma total {a b t : ℝ} (ha : a < t/2) (hb : t/2 < b) :
    energy a b t = (t/2-a)/2 := by
  unfold energy
  rw [intervalIntegral.integral_of_le (ha.trans hb).le,
    ← Ioc_union_Ioc_eq_Ioc ha.le hb.le]
  have i : EqOn (fun x => (jump t x)^2/2) (fun _ => 1/2) (Ioc a (t/2)) :=
    fun x hx => by simp [jump,hx.2]
  have j : EqOn (fun x => (jump t x)^2/2) (fun _ => 0) (Ioc (t/2) b) :=
    fun x hx => by simp [jump,not_le.mpr hx.1]
  rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    ((integrableOn_const (measure_Ioc_lt_top.ne)).congr_fun i.symm measurableSet_Ioc)
    ((integrableOn_const (measure_Ioc_lt_top.ne)).congr_fun j.symm measurableSet_Ioc),
    setIntegral_congr_fun measurableSet_Ioc i,setIntegral_congr_fun measurableSet_Ioc j]
  simp [Real.volume_real_Ioc_of_le ha.le]
  ring

theorem certificate : Balance.Claim ∧
    (∀ ε : ℝ, 0 < ε → ∀ t, ε * (∫ x, (deriv (wave ε t) x)^2) = 1/12) ∧
    (∀ x t : ℝ, x ≠ t/2 → Tendsto (fun ε => wave ε t x) (𝓝[>] 0) (𝓝 (jump t x))) ∧
    (∀ a b t : ℝ, a < t/2 → t/2 < b →
      HasDerivAt (energy a b) (1/4) t ∧
      (jump t a)^3/3 - (jump t b)^3/3 - deriv (energy a b) t = 1/12) ∧
    (∀ s : ℝ, s * (1^2/2 - 0^2/2) = 1^3/3 - 0^3/3 ↔ s = 2/3) := by
  refine ⟨Balance.balance,fun _ h => dissipation h,?_,?_,?_⟩
  · intro x t h
    rcases lt_or_gt_of_ne h with l|r
    · rw [jump,ite_eq_left l.le]
      apply left (a := fun ε => (x-t/2)/(2*ε))
      simp_rw [show ∀ ε : ℝ, (x-t/2)/(2*ε) = ((x-t/2)/2)*ε⁻¹ by intro ε; ring]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by linarith)
    · rw [jump,ite_eq_right r.not_ge]
      apply right (a := fun ε => (x-t/2)/(2*ε))
      simp_rw [show ∀ ε : ℝ, (x-t/2)/(2*ε) = ((x-t/2)/2)*ε⁻¹ by intro ε; ring]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by linarith)
  · intro a b t l r
    have d : HasDerivAt (energy a b) (1/4) t := by
      have q := (((hasDerivAt_id' t).div_const 2).sub_const a).div_const 2
      norm_num at q
      apply q.congr_of_eventuallyEq
      have k : Continuous (fun s : ℝ => s/2) := by fun_prop
      filter_upwards [k.continuousAt.preimage_mem_nhds (Ioo_mem_nhds l r)] with s hs
      exact total hs.1 hs.2
    exact ⟨d,by rw [d.deriv]; norm_num [jump,l.le,r.not_ge]⟩
  · intro s
    constructor <;> intro <;> linarith
end
end Arche.Lessons.Astra.AnaSpreadHeatWave3.Loss

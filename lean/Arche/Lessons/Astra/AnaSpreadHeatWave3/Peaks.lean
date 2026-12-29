import Arche.Lessons.Astra.AnaSpreadHeatWave3.Shared
open Real Set Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave3.Peaks
open Shared

def F (t x : ℝ) := tanh (x / (2*t)) - x
def slopeF (t x : ℝ) := 1/(2*t) / cosh (x / (2*t))^2 - 1

lemma df (t x : ℝ) : HasDerivAt (F t) (slopeF t x) x := by
  have h := (hasDerivAt_id' x).div_const (2*t)
  unfold F slopeF
  simp_rw [tanh_eq_sinh_div_cosh]
  convert (h.sinh.div h.cosh (cosh_pos _).ne').sub (hasDerivAt_id' x) using 1
  congr 1
  congr 1
  linear_combination -(1/(2*t)) * cosh_sq_sub_sinh_sq (x / (2*t))

lemma cf (t : ℝ) : Continuous (F t) := continuous_iff_continuousAt.mpr
  fun x => (df t x).continuousAt

@[simp] lemma fzero (t : ℝ) : F t 0 = 0 := by simp [F]
@[simp] lemma szero (t : ℝ) : slopeF t 0 = 1/(2*t)-1 := by simp [slopeF]

variable {t : ℝ}

lemma anti (ht : 0 < t) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    slopeF t y < slopeF t x := by
  unfold slopeF
  rw [sub_lt_sub_iff_right]
  refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
  apply (sq_lt_sq₀ (cosh_pos _).le (cosh_pos _).le).mpr
  rw [cosh_lt_cosh, abs_of_nonneg (by positivity), abs_of_nonneg
    (div_nonneg (hx.trans h.le) (by positivity))]
  exact div_lt_div_of_pos_right h (by positivity)

lemma secant (ht : 0 < t) {x y : ℝ} (hx : 0 < x) (h : x < y) :
    F t y * x < F t x * y := by
  obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope (F t) (slopeF t) hx (cf t).continuousOn
    fun z _ => df t z
  obtain ⟨b,hb,eb⟩ := exists_hasDerivAt_eq_slope (F t) (slopeF t) h (cf t).continuousOn
    fun z _ => df t z
  have e := anti ht ha.1.le (ha.2.trans hb.1)
  rw [ea,eb,fzero,sub_zero,sub_zero,div_lt_div_iff₀ (sub_pos.mpr h) hx] at e
  nlinarith

lemma root (ht : 0 < t) (h : t < 1/2) : ∃ a, 0 < a ∧ F t a = 0 := by
  have p : 0 < slopeF t 0 := by
    rw [szero, sub_pos, one_lt_div (by positivity)]
    linarith
  have a := (df t 0).tendsto_slope_zero_right.eventually (lt_mem_nhds p)
  obtain ⟨x,hx,hx',e⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    ((eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds |>.and a)).exists
  simp only [zero_add,fzero,sub_zero,smul_eq_mul] at e
  have fp := pos_of_mul_pos_right e (inv_pos.mpr hx).le
  obtain ⟨a,ha,hfa⟩ := intermediate_value_Ioo' hx'.le (cf t).continuousOn
    (show (0:ℝ) ∈ Ioo (F t 1) (F t x) from ⟨sub_neg.mpr (tanh_lt_one _),fp⟩)
  exact ⟨a,hx.trans ha.1,hfa⟩

lemma late (ht : 0 < t) (h : 1/2 ≤ t) {x : ℝ} (hx : 0 < x) : F t x < 0 := by
  obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope (F t) (slopeF t) hx (cf t).continuousOn
    fun z _ => df t z
  have e := anti ht le_rfl ha.1
  rw [ea, szero, fzero, sub_zero, sub_zero] at e
  have l : 1/(2*t) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact (div_lt_iff₀ hx).mp (show F t x / x < 0 by linarith) |>.trans_le (by simp)

lemma pos (ht : 0 < t) (x : ℝ) : 0 < u x t := by unfold u K; positivity
lemma same (t x : ℝ) : u (-x) t = u x t := by
  unfold u K
  rw [show (-x-1)^2=(x+1)^2 by ring, show (-x+1)^2=(x-1)^2 by ring, add_comm]

lemma formula (_ht : 0 < t) (x : ℝ) :
    u x t = (1 / √(π*t) * exp (-(x^2+1)/(4*t))) * cosh (x/(2*t)) := by
  unfold u K
  rw [show 4*π*t=2^2*(π*t) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num : (0:ℝ) ≤ 2),
    show -(x-1)^2/(4*t) = -(x^2+1)/(4*t)+x/(2*t) by ring,
    show -(x+1)^2/(4*t) = -(x^2+1)/(4*t)+ -(x/(2*t)) by ring,
    exp_add, exp_add, cosh_eq]
  ring

lemma dlog (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => log (u y t)) (F t x / (2*t)) x := by
  have a (y : ℝ) : log (u y t) = log (1/√(π*t)) + (-(y^2+1)/(4*t)) + log (cosh (y/(2*t))) := by
    rw [formula ht, log_mul (by positivity) (cosh_pos _).ne',
      log_mul (by positivity) (exp_pos _).ne', log_exp]
  simp_rw [a]
  have d := (((hasDerivAt_id' x).pow 2).add_const 1).neg.div_const (4*t)
  have k := ((hasDerivAt_id' x).div_const (2*t)).cosh.log (cosh_pos _).ne'
  convert (d.const_add (log (1/√(π*t)))).add k using 1
  simp only [F, tanh_eq_sinh_div_cosh]
  ring

def Peak (t a : ℝ) : Prop :=
  (∀ x, 0 < x → x < a → 0 < F t x) ∧ (∀ x, a < x → F t x < 0)

lemma early (ht : 0 < t) (h : t < 1/2) : ∃ a, 0 < a ∧ Peak t a := by
  obtain ⟨a,ha,hfa⟩ := root ht h
  refine ⟨a,ha,?_,?_⟩
  · intro x hx hxa
    have e := secant ht hx hxa
    rw [hfa,zero_mul] at e
    exact pos_of_mul_pos_left e ha.le
  intro x hxa
  have e := secant ht ha hxa
  rw [hfa,zero_mul] at e
  exact neg_of_mul_neg_left e ha.le

lemma mean (ht : 0 < t) {x y : ℝ} (h : x < y) :
    ∃ z ∈ Ioo x y, F t z / (2*t) = (log (u y t) - log (u x t))/(y-x) :=
  exists_hasDerivAt_eq_slope (fun x => log (u x t)) (fun z => F t z / (2*t)) h
    (continuous_iff_continuousAt.mpr (fun z => (dlog ht z).continuousAt)).continuousOn
    fun z _ => dlog ht z

lemma rise (ht : 0 < t) {a : ℝ} (hp : Peak t a) {x y : ℝ}
    (hx : 0 ≤ x) (h : x < y) (hy : y ≤ a) : u x t < u y t := by
  obtain ⟨z,hz,e⟩ := mean ht h
  have p := div_pos (hp.1 z (hx.trans_lt hz.1) (hz.2.trans_le hy))
    (by positivity : 0 < 2*t)
  rw [e] at p
  exact (log_lt_log_iff (pos ht _) (pos ht _)).mp
    (sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr h)).mp p))

lemma fall (ht : 0 < t) {a : ℝ} (hp : Peak t a) {x y : ℝ}
    (hx : a ≤ x) (h : x < y) : u y t < u x t := by
  obtain ⟨z,hz,e⟩ := mean ht h
  have p := div_neg_of_neg_of_pos (hp.2 z (hx.trans_lt hz.1)) (by positivity : 0 < 2*t)
  rw [e] at p
  exact (log_lt_log_iff (pos ht _) (pos ht _)).mp
    (sub_neg.mp (by simpa using (div_lt_iff₀ (sub_pos.mpr h)).mp p))

lemma symm (t x : ℝ) : u |x| t = u x t := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,same]

lemma char (ht : 0 < t) {a : ℝ} (hp : Peak t a) (x : ℝ) :
    (∀ y, u y t ≤ u x t) ↔ |x| = a := by
  have cmp (y : ℝ) (h : |y| ≠ a) : u y t < u a t := by
    rw [← symm t y]
    rcases lt_or_gt_of_ne h with l|l
    · exact rise ht hp (abs_nonneg _) l le_rfl
    exact fall ht hp le_rfl l
  refine ⟨fun h => by_contra fun hn => (cmp x hn).not_ge (h a), fun hx y => ?_⟩
  rw [← symm t x,hx]
  by_cases h : |y| = a
  · rw [← symm t y,h]
  exact (cmp y h).le

lemma peak0 (ht : 0 < t) (h : 1/2 ≤ t) : Peak t 0 :=
  ⟨fun _ hx hy => absurd hy hx.not_gt, fun _ hx => late ht h hx⟩

theorem valley {t : ℝ} (ht : 0 < t) : IsLocalMin (fun x => u x t) 0 ↔ t < 1/2 := by
  constructor
  · intro h
    by_contra! ht'
    obtain ⟨x,hx,e⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
    exact (fall ht (peak0 ht ht') le_rfl hx).not_ge e
  intro h
  obtain ⟨a,ha,hp⟩ := early ht h
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos ha) ha] with x hx
  change u 0 t ≤ u x t
  rw [← symm t x]
  rcases (abs_nonneg x).eq_or_lt with e|e
  · rw [← e]
  exact (rise ht hp le_rfl e (abs_lt.mpr hx).le).le

def Result : Prop := ∀ t : ℝ, 0 < t →
  (t < 1/2 → ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, (∀ y, u y t ≤ u x t) ↔ x = a ∨ x = -a) ∧
  (1/2 ≤ t → ∀ x : ℝ, (∀ y, u y t ≤ u x t) ↔ x = 0)

theorem result : Result := by
  intro t ht
  constructor
  · intro h
    obtain ⟨a,ha,hp⟩ := early ht h
    exact ⟨a,ha,fun x => (char ht hp x).trans (abs_eq ha.le)⟩
  intro h x
  rw [char ht (peak0 ht h), abs_eq_zero]

end Arche.Lessons.Astra.AnaSpreadHeatWave3.Peaks

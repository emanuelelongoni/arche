import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers1.Wave

noncomputable section
open Real Set Filter Topology
set_option maxHeartbeats 100000
def base (k : ℕ) : ℝ := k * π
def bump (k : ℕ) (t : ℝ) := exp (-((t + base k)^2)) * sin t
def slope (k : ℕ) (t : ℝ) := cos t - 2 * (t + base k) * sin t
lemma bd (k : ℕ) : 0 ≤ base k := by unfold base; positivity
lemma db (k : ℕ) (t : ℝ) :
    HasDerivAt (bump k) (exp (-((t + base k)^2)) * slope k t) t := by
  convert ((((hasDerivAt_id' t).add_const (base k)).pow 2).neg.exp.mul (hasDerivAt_sin t)) using 1
  · rfl
  · simp [slope]; ring

lemma compareSlope {x y : ℝ} (k : ℕ) (hx : 0 < x) (hy : y < π) (h : x < y) :
    slope k y * sin x < slope k x * sin y := by
  have a := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (show y-x < π by linarith)
  rw [sin_sub] at a
  have b := mul_pos (mul_pos (sub_pos.mpr h)
    (sin_pos_of_pos_of_lt_pi hx (h.trans hy))) (sin_pos_of_pos_of_lt_pi (hx.trans h) hy)
  unfold slope
  linarith

lemma peakEx (k : ℕ) : ∃ x ∈ Ioo 0 π, slope k x = 0 := by
  apply intermediate_value_Ioo' pi_pos.le (show Continuous (slope k) by unfold slope; fun_prop).continuousOn
  simp [slope]

def v (k : ℕ) := (peakEx k).choose
lemma vp (k : ℕ) : v k ∈ Ioo 0 π := (peakEx k).choose_spec.1
lemma vz (k : ℕ) : slope k (v k) = 0 := (peakEx k).choose_spec.2
lemma vs (k : ℕ) : 0 < sin (v k) := sin_pos_of_pos_of_lt_pi (vp k).1 (vp k).2

lemma left (k : ℕ) {t : ℝ} (ht : 0 < t) (h : t < v k) : 0 < slope k t := by
  have e := compareSlope k ht (vp k).2 h
  rw [vz, zero_mul] at e
  exact pos_of_mul_pos_left e (vs k).le

lemma right (k : ℕ) {t : ℝ} (ht : t < π) (h : v k < t) : slope k t < 0 := by
  have e := compareSlope k (vp k).1 ht h
  rw [vz, zero_mul] at e
  exact neg_of_mul_neg_left e (vs k).le


lemma bc (k : ℕ) : Continuous (bump k) := by unfold bump; fun_prop
lemma rise (k : ℕ) : StrictMonoOn (bump k) (Icc 0 (v k)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (bc k).continuousOn
  rw [interior_Icc]
  intro t h
  rw [(db k t).deriv]
  exact mul_pos (exp_pos _) (left k h.1 h.2)
lemma fall (k : ℕ) : StrictAntiOn (bump k) (Icc (v k) π) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (bc k).continuousOn
  rw [interior_Icc]
  intro t h
  rw [(db k t).deriv]
  exact mul_neg_of_pos_of_neg (exp_pos _) (right k h.2 h.1)

def u (k : ℕ) := v k + base k
def M (k : ℕ) := bump k (v k)
lemma mp (k : ℕ) : 0 < M k := mul_pos (exp_pos _) (vs k)
lemma mx (k : ℕ) {t : ℝ} (h : t ∈ Icc 0 π) : bump k t ≤ M k := by
  rcases le_total t (v k) with e|e
  · exact (rise k).monotoneOn ⟨h.1,e⟩ ⟨(vp k).1.le,le_rfl⟩ e
  exact (fall k).antitoneOn ⟨le_rfl,(vp k).2.le⟩ ⟨e,h.2⟩ e

lemma down : StrictAnti M := by
  intro i j h
  apply lt_of_lt_of_le _ (mx i (Ioo_subset_Icc_self (vp j)))
  apply mul_lt_mul_of_pos_right _ (vs j)
  rw [exp_lt_exp, neg_lt_neg_iff]
  exact pow_lt_pow_left₀ (add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) pi_pos) _)
    (add_nonneg (vp j).1.le (bd i)) (by decide)


lemma up (k : ℕ) : 0 < u k := add_pos_of_pos_of_nonneg (vp k).1 (bd k)
lemma lim : Tendsto M atTop (𝓝 0) := by
  have ht : Tendsto base atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos
  have hu : Tendsto u atTop atTop := tendsto_atTop_mono
    (show base ≤ u from fun k => le_add_of_nonneg_left (vp k).1.le) ht
  have e : Tendsto (fun k => exp (-((u k)^2))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (n := 2) (by decide)).comp hu))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
    (fun k => (mp k).le) (fun k => mul_le_of_le_one_right (exp_pos _).le (sin_le_one _))

def g (t : ℝ) := exp (-(t^2)) * sin t
def f (x : ℝ) := g (1/x)
lemma shift (k : ℕ) (x : ℝ) : g (x + base k) = (-1)^k * bump k x := by
  unfold g bump base
  rw [sin_add_nat_mul_pi]; ring
lemma ab (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 π) : |g (x + base k)| = bump k x := by
  rw [shift, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (show 0 < bump k x from mul_pos (exp_pos _) (sin_pos_of_pos_of_lt_pi hx.1 hx.2))]

lemma crit (k : ℕ) : HasDerivAt g 0 (u k) := by
  have d := db 0 (u k)
  have z : slope 0 (u k) = 0 := by
    have e := vz k
    unfold slope at *
    simp only [u,base,Nat.cast_zero,zero_mul,add_zero,cos_add_nat_mul_pi,sin_add_nat_mul_pi]
    unfold base at e
    linear_combination (-1:ℝ)^k * e
  rw [z,mul_zero] at d
  rw [show bump 0 = g by ext; simp [bump,base,g]] at d
  exact d

theorem small (ε : ℝ) (h : 0 < ε) :
    ∃ x, HasDerivAt f 0 x ∧ 0 < |f x| ∧ |f x| < ε := by
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds h)).exists
  have e : |f (1/u k)| = M k := by
    unfold f; rw [one_div_one_div]; exact ab k (vp k)
  refine ⟨1/u k, ?_, by rw [e]; exact mp k, by rw [e]; exact hk⟩
  have a := (hasDerivAt_const (1/u k) (1:ℝ)).div (hasDerivAt_id' (1/u k)) (one_div_ne_zero (up k).ne')
  have b : HasDerivAt g 0 (1/(1/u k)) := by rw [one_div_one_div]; exact crit k
  have c := b.comp (1/u k) a
  rw [zero_mul] at c
  exact c
lemma tangent (k : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    tan (x + base k) = 1/(2*(x + base k)) ↔ x = v k := by
  rw [show tan (x+base k) = tan x from tan_add_nat_mul_pi x k, tan_eq_sin_div_cos]
  have hp := add_pos_of_pos_of_nonneg hx.1 (bd k)
  have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  constructor
  · intro e
    have hc : cos x ≠ 0 := by
      intro h
      rw [h, div_zero] at e
      exact (show 0 < 1/(2*(x+base k)) by positivity).ne e
    rw [div_eq_div_iff hc (by positivity)] at e
    have z : slope k x = 0 := by unfold slope; linarith
    rcases lt_trichotomy x (v k) with a|a|a
    · exact ((left k hx.1 a).ne' z).elim
    · exact a
    exact ((right k hx.2 a).ne z).elim
  intro eq
  subst x
  have z := vz k
  unfold slope at z
  have hc : cos (v k) ≠ 0 := by nlinarith [mul_pos hp hs]
  rw [div_eq_div_iff hc (by positivity)]
  linarith

end
end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers1.Wave

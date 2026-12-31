import Mathlib

open Filter MeasureTheory Real Set
open scoped Topology

namespace Arche.Lessons.Astra.ClaimsDevGeoEightSignItOnlyFalls2.Sign

noncomputable section

def kernel (k s t : ℝ) : ℝ := k*exp (2*π*t)*exp (-π*s*t)
def continued (k s : ℝ) : ℝ := 4*sin (π*s/2)^2*(k/(π*(s-2)))

theorem beside_two (k : ℝ) (hk : 0 < k) :
    (∀ s > 2, IntegrableOn (kernel k s) (Ioi 0) ∧
      (∫ t in Ioi 0, kernel k s t) = k/(π*(s-2))) ∧
    ∀ s > 0, s ≠ 2 → (continued k s < 0 ↔ s < 2) := by
  constructor
  · intro s hs
    have eq : kernel k s = fun t => k*exp (-(π*(s-2))*t) := by
      funext t
      rw [kernel, mul_assoc, ← exp_add]
      congr 2
      ring
    have hn : -(π*(s-2)) < 0 := neg_neg_of_pos (mul_pos pi_pos (sub_pos.mpr hs))
    rw [eq]
    refine ⟨(integrableOn_exp_mul_Ioi hn 0).const_mul k, ?_⟩
    rw [integral_const_mul, integral_exp_mul_Ioi hn]
    simp [div_eq_mul_inv, mul_comm]
  · intro s hs he
    constructor
    · intro hn
      by_contra ht
      have hh : 0 ≤ continued k s := by
        unfold continued
        have hg : 0 ≤ s-2 := sub_nonneg.mpr (le_of_not_gt ht)
        positivity
      exact (not_lt_of_ge hh) hn
    · intro ht
      have hw : 0 < sin (π*s/2) :=
        sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [mul_pos pi_pos (sub_pos.mpr ht)])
      have hv : π*(s-2) < 0 := mul_neg_of_pos_of_neg pi_pos (sub_neg.mpr ht)
      unfold continued
      exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_pos_of_neg hk hv)

def principalA (t : ℝ) := -5*exp (2*π*t) + 12*t - 40
def principalB (t : ℝ) := exp (2*π*t) + 6

theorem what_is_left (a b : ℝ → ℝ)
    (ha : Tendsto (fun t => a t - principalA t) atTop (𝓝 0))
    (hb : Tendsto (fun t => b t - principalB t) atTop (𝓝 0)) :
    (∀ c t : ℝ, a t+c*b t =
      (-5+c)*exp (2*π*t) + 12*t + (6*c-40) +
        (a t - principalA t) + c*(b t - principalB t)) ∧
    (∀ c : ℝ, -5+c = 0 ↔ c = 5) ∧
    Tendsto (fun t => a t + 5*b t - (12*t-10)) atTop (𝓝 0) ∧
    36/π^2*144 - 18144/π^2 = -12960/π^2 := by
  have eq (c t : ℝ) : a t+c*b t =
      (-5+c)*exp (2*π*t) + 12*t + (6*c-40) +
        (a t - principalA t) + c*(b t - principalB t) := by
    unfold principalA principalB
    ring
  refine ⟨eq, fun c => ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩, ?_, ?_⟩
  · have hh : Tendsto (fun t => (a t-principalA t) + 5*(b t-principalB t)) atTop (𝓝 0) := by
      simpa using ha.add (tendsto_const_nhds.mul hb)
    apply hh.congr'
    exact Eventually.of_forall (fun t => by unfold principalA principalB; ring)
  · ring

def bracket (U J E : ℝ) : ℝ := (3/4)*U^2 + (1/4)*J*(J-2*E)

theorem last_bracket :
    (∀ U J E : ℝ, 0 < U → 0 < J → E ≤ 1 → 2 ≤ J → 0 < bracket U J E) ∧
    (∃ U J E : ℝ, 0 < U ∧ 0 < J ∧ E ≤ 1 ∧ bracket U J E ≤ 0) ∧
    (∃ U J E : ℝ, 0 < U ∧ 0 < J ∧ 2 ≤ J ∧ bracket U J E ≤ 0) ∧
    (∃ U J E : ℝ, 0 < U ∧ 0 < J ∧ E ≤ J ∧ bracket U J E ≤ 0) := by
  refine ⟨?_, ⟨1/10, 1, 1, ?_⟩, ⟨1/10, 2, 2, ?_⟩, ⟨1/10, 1, 1, ?_⟩⟩
  · intro U J E hU hJ hE h2
    have h : 0 ≤ J-2*E := by linarith
    unfold bracket
    positivity
  all_goals norm_num [bracket]

end

end Arche.Lessons.Astra.ClaimsDevGeoEightSignItOnlyFalls2.Sign

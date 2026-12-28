import Arche.Lessons.Astra.AnaRates1.Memory
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesMemoryCellarInOctober1.Cooling
open Set
noncomputable section
open Real Arche.Lessons.Astra.AnaRates1.Memory

theorem gap {I : Set ℝ} (hI : Convex ℝ I) (a b A x y : ℝ → ℝ)
    (dA : ∀ t ∈ I, HasDerivWithinAt A (a t) I t)
    (dx : ∀ t ∈ I, HasDerivWithinAt x (a t * (b t - x t)) I t)
    (dy : ∀ t ∈ I, HasDerivWithinAt y (a t * (b t - y t)) I t)
    (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
    exp (A t) * (x t - y t) = exp (A s) * (x s - y s) := by
  let F := fun u => exp (A u) * (x u - y u)
  have dF (u) (hu : u ∈ I) : HasDerivWithinAt F 0 I u := by
    exact ((dA u hu).exp.mul ((dx u hu).sub (dy u hu))).congr_deriv (by rw [Pi.sub_apply]; ring)
  exact same (y := fun _ => F s) (g := fun _ => 0) hI hs rfl dF
    (fun u _ => hasDerivWithinAt_const _ _ _) ht

variable {I : Set ℝ} {a : ℝ} {u : ℝ → ℝ}

lemma solution_gap (hI : Convex ℝ I) (h0 : 0 ∈ I)
    (hu : ∀ t ∈ I, HasDerivWithinAt u (-a*u t) I t) (t : ℝ) (ht : t ∈ I) :
    u t = u 0 * exp (-a*t) := by
  have e := gap hI (fun _ => a) (fun _ => 0) (fun s => a*s) u (fun _ => 0)
    (fun s _ => by simpa using (hasDerivWithinAt_id s I).const_mul a)
    (fun s hs => (hu s hs).congr_deriv (by ring))
    (fun s _ => by simp; exact hasDerivWithinAt_const _ _ _) 0 h0 t ht
  simp only [sub_zero, mul_zero, exp_zero, one_mul] at e
  rw [← e, mul_right_comm, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_mul]

theorem halves (ha : 0 < a) (hI : Convex ℝ I) (h0 : 0 ∈ I) (u : ℝ → ℝ) :
    ((∀ t ∈ I, HasDerivWithinAt u (-a*u t) I t) ↔
      ∀ t ∈ I, u t = u 0 * exp (-a*t)) ∧
    ((∀ t ∈ I, HasDerivWithinAt u (-a*u t) I t) →
      ∀ t ∈ I, t + log 2/a ∈ I → u (t + log 2/a) = u t / 2) ∧
    exp (-a * (10 * (log 2/a))) = (1/2:ℝ)^10 ∧ (1/2:ℝ)^10 < 1/1000 := by
  have h : exp (-a * (log 2/a)) = 1/2 := by
    rw [neg_mul, mul_div_cancel₀ _ ha.ne', exp_neg, exp_log (by norm_num), one_div]
  refine ⟨⟨solution_gap hI h0, ?_⟩, ?_, ?_, by norm_num⟩
  · intro he t ht
    have d := (((hasDerivWithinAt_id t I).const_mul (-a)).exp).const_mul (u 0)
    apply HasDerivWithinAt.congr _ (fun x hx => he x hx) (he t ht)
    exact d.congr_deriv (by rw [he t ht]; simp; ring)
  · intro hu t ht ht'
    rw [solution_gap hI h0 hu _ ht', solution_gap hI h0 hu _ ht, mul_add, exp_add,h]
    ring
  · rw [show -a * (10 * (log 2/a)) = (↑(10:ℕ) : ℝ) * (-a * (log 2/a)) by push_cast; ring,
      exp_natCast_mul, h]

theorem frost (ha : 0 < a) (hI : Convex ℝ I) (h0 : 0 ∈ I)
    (hh : log 2 / a ∈ I) (hu : ∀ t ∈ I, HasDerivWithinAt u (a*(0-u t)) I t)
    (init : u 0 = 20) : u (log 2/a) = 10 ∧ u (log 2/a/2) = 20 / √2 := by
  have hv : ∀ t ∈ I, HasDerivWithinAt u (-a*u t) I t :=
    fun t ht => (hu t ht).congr_deriv (by ring)
  have hm : log 2/a/2 ∈ I := hI.ordConnected.out h0 hh
    ⟨by positivity, half_le_self (by positivity)⟩
  constructor
  · simpa [init,show (20:ℝ)/2 = 10 by norm_num] using (halves ha hI h0 u).2.1 hv 0 h0 (by simpa using hh)
  · rw [solution_gap hI h0 hv _ hm, init, neg_mul, ← mul_div_assoc, mul_div_cancel₀ _ ha.ne',
      exp_neg, exp_half, exp_log (by norm_num), div_eq_mul_inv]

theorem recover (ha : a ≠ 0) (b x : ℝ → ℝ) (t : ℝ)
    (h : HasDerivAt x (a*(b t-x t)) t) : b t = x t + deriv x t / a := by
  rw [h.deriv, mul_div_cancel_left₀ _ ha]
  ring
end
end Arche.Lessons.Astra.ClaimsDevAnaRatesMemoryCellarInOctober1.Cooling

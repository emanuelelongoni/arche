import Arche.Lessons.Astra.NtOscillation1.Regular
import Arche.Lessons.Astra.NtOscillation1.Bridge
namespace Arche.Lessons.Astra.NtOscillation1.Sided
noncomputable section
open Regular Set Filter Complex
def ratio (a x : ℝ) := (Chebyshev.psi x - x) / x ^ a

theorem strip {a : ℝ} (ha : 1/2 ≤ a) (ha1 : a < 1) (K : ℝ)
    (hb : (∀ᶠ x in atTop, ratio a x ≤ K) ∨ (∀ᶠ x in atTop, -K ≤ ratio a x))
    {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) (hz : riemannZeta s = 0) :
    1-a ≤ s.re ∧ s.re ≤ a := by
  let U := {z : ℂ | 0 < z.re} ∩ {z : ℂ | R (z+a) ≠ 0}
  have ho : IsOpen U := by
    have hc : Continuous R := continuous_iff_continuousAt.mpr fun z => (ra z trivial).continuousAt
    exact (isOpen_lt continuous_const continuous_re).inter
      (isOpen_ne_fun (hc.comp (continuous_id.add continuous_const)) continuous_const)
  have hu (x : ℝ) (hx : 0 < x) : (x:ℂ) ∈ U := by
    refine ⟨hx,?_⟩
    simpa using regular (x+a) (by linarith)
  have hh : DifferentiableOn ℂ (fun z => H (z+a)) U := by
    intro z hz
    have hp : 0 < z.re := hz.1
    have hn : R (z+a) ≠ 0 := hz.2
    have hn' : z+a ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hr := ra (z+a) trivial
    have hd := hr.deriv.differentiableAt
    have hd' := hr.differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    unfold H
    fun_prop
  have he (u : ℝ) : Mellin.err a u = ratio a (Real.exp u) := by
    rw [Mellin.err,ratio,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
      neg_mul,Real.exp_neg,mul_comm a u,div_eq_mul_inv]
  have hk : (∀ᶠ u in atTop, Mellin.err a u ≤ K) ∨ (∀ᶠ u in atTop, -K ≤ Mellin.err a u) := by
    simp_rw [he]
    exact hb.imp (fun h => Real.tendsto_exp_atTop.eventually h)
      (fun h => Real.tendsto_exp_atTop.eventually h)
  obtain ⟨F,hF,hE⟩ := Bridge.bridge ha1 K _ _ ho hu hh
    (fun z hz => eqH (by simp; linarith)) hk
  have right (w : ℂ) (hw : w.re < 1) (h : riemannZeta w = 0) : w.re ≤ a := by
    by_contra! hc
    have h1 : w ≠ 1 := fun e => by simp [e] at hw
    exact exclude ha1 F hF hE hc (by rw [Regular.prod h1,h,mul_zero])
  refine ⟨?_,right s ht hz⟩
  have h1 : s ≠ 1 := fun e => by simp [e] at ht
  have hn (n : ℕ) : s ≠ -↑n := fun e => by simp [e] at hs; exact (Nat.cast_nonneg n).not_gt hs
  have h := right (1-s) (by simp [hs]) (by rw [riemannZeta_one_sub hn h1,hz,mul_zero])
  simp at h
  linarith

theorem certificate {a : ℝ} (ha : 1/2 ≤ a) (ha1 : a < 1)
    {s : ℂ} (hs : 0 < s.re) (hz : riemannZeta s = 0) :
    (∀ K : ℝ, ((∀ᶠ x in atTop, Chebyshev.psi x - x ≤ K * x^a) ∨
      (∀ᶠ x in atTop, -K * x^a ≤ Chebyshev.psi x - x)) → 1-a ≤ s.re ∧ s.re ≤ a) ∧
    (a < s.re → ∀ B : ℝ, (∃ᶠ x in atTop, B < ratio a x) ∧
      (∃ᶠ x in atTop, ratio a x < B)) := by
  have ht : s.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
  constructor
  · intro K hb
    refine strip ha ha1 K ?_ hs ht hz
    rcases hb with h | h
    · left
      filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x hx hx0
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hx0 a)).mpr hx
    · right
      filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x hx hx0
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hx0 a)).mpr hx
  · intro h B
    constructor
    · simp only [Filter.Frequently,not_lt]
      exact fun hb => h.not_ge (strip ha ha1 B (.inl hb) hs ht hz).2
    · simp only [Filter.Frequently,not_lt]
      exact fun hb => h.not_ge (strip ha ha1 (-B) (.inr (by simpa using hb)) hs ht hz).2
end
end Arche.Lessons.Astra.NtOscillation1.Sided

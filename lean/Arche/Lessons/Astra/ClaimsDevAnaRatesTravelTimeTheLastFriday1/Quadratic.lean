import Mathlib

open Set Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday1.Quadratic

private lemma monotone {I : Set ℝ} (hI : Convex ℝ I) {x v : ℝ → ℝ}
    (h : ∀ t ∈ I, HasDerivWithinAt x (v t) I t) (hn : ∀ t ∈ I, 0 ≤ v t) :
    MonotoneOn x I :=
  monotoneOn_of_hasDerivWithinAt_nonneg hI (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).mono interior_subset)
    (fun t ht => hn t (interior_subset ht))

private lemma blowup {k x₀ : ℝ} (hk : 0 < k) (hx : 0 < x₀) :
    Tendsto (fun t => x₀ / (1 - k*x₀*t)) (𝓝[<] (1/(k*x₀))) atTop := by
  have h : Tendsto (fun t => (1 - k*x₀*t) / x₀) (𝓝[<] (1/(k*x₀))) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have he : Continuous (fun t => (1 - k*x₀*t) / x₀) := by fun_prop
      simpa only [sub_self, zero_div, mul_one_div_cancel (show k*x₀ ≠ 0 by positivity)] using
        (he.continuousWithinAt (x := 1/(k*x₀)) (s := Iio (1/(k*x₀)))).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos (sub_pos.mpr ((lt_div_iff₀' (by positivity : 0 < k*x₀)).mp ht)) hx
  simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h

/-- The reciprocal is affine on the nonnegative part of any interval of solution. -/
theorem m5 {k x₀ : ℝ} (hk : 0 < k) (hx : 0 < x₀) {I : Set ℝ} (hI : OrdConnected I)
    (h0 : 0 ∈ I) (x : ℝ → ℝ) (init : x 0 = x₀)
    (ode : ∀ t ∈ I, HasDerivWithinAt x (k * x t ^ 2) I t) :
    (∀ t ∈ I, t < 1 / (k*x₀)) ∧
    (∀ t ∈ I, 0 ≤ t → x₀ ≤ x t ∧ 1 / x t = 1 / x₀ - k*t ∧
      x t = x₀ / (1 - k*x₀*t)) ∧
    Tendsto (fun t => x₀ / (1 - k*x₀*t)) (𝓝[<] (1/(k*x₀))) atTop := by
  have hc : Convex ℝ I := hI.convex
  have hm := monotone hc ode (fun _ _ => by positivity)
  let J := I ∩ Ici 0
  have hj : Convex ℝ J := hc.inter (convex_Ici _)
  have hz : 0 ∈ J := ⟨h0, mem_Ici.mpr le_rfl⟩
  have lower (t) (ht : t ∈ J) : x₀ ≤ x t := init ▸ hm h0 ht.1 ht.2
  have pos (t) (ht : t ∈ J) := hx.trans_le (lower t ht)
  let f (t : ℝ) := (x t)⁻¹ + k*t
  have hd (t) (ht : t ∈ J) : HasDerivWithinAt f 0 J t := by
    have := ((ode t ht.1).inv (pos t ht).ne').add
      (((hasDerivAt_id' t).const_mul k).hasDerivWithinAt (s := I))
    rw [show -(k * x t ^ 2) / x t ^ 2 + k * 1 = 0 by
      have hp := pos t ht
      field_simp
      ring] at this
    exact this.mono inter_subset_left
  have hf := monotone hj hd (fun _ _ => le_rfl)
  have hg := monotone hj (x := -f) (v := fun _ => -(0:ℝ))
    (fun t ht => (hd t ht).neg) (fun _ _ => by simp)
  have eq (t) (ht : t ∈ J) : 1 / x t = 1 / x₀ - k*t := by
    have hs : f 0 = f t := le_antisymm (hf hz ht ht.2) (neg_le_neg_iff.mp (hg hz ht ht.2))
    simp [f, init] at hs
    rw [one_div, one_div, hs, add_sub_cancel_right]
  have bound (t) (ht : t ∈ J) : t < 1 / (k*x₀) := by
    have hp : 0 < 1 / x₀ - k*t := (eq t ht) ▸ one_div_pos.mpr (pos t ht)
    rw [lt_div_iff₀ (by positivity)]
    have := (lt_div_iff₀ hx).mp (sub_pos.mp hp)
    linarith
  refine ⟨fun t ht => ?_, fun t ht hn => ⟨lower t ⟨ht, hn⟩, eq t ⟨ht, hn⟩, ?_⟩, blowup hk hx⟩
  · rcases le_total 0 t with h | h
    · exact bound t ⟨ht,h⟩
    · exact h.trans_lt (by positivity)
  · have he := eq t ⟨ht,hn⟩
    have hp := pos t ⟨ht,hn⟩
    have hu : 0 < 1 - k*x₀*t := sub_pos.mpr ((lt_div_iff₀' (by positivity)).mp (bound t ⟨ht,hn⟩))
    rw [eq_div_iff hu.ne']
    field_simp at he
    linarith

noncomputable def curve (t : ℝ) := 200 / (200-t)

private lemma travel {y : ℝ} (hy : 0 < y) :
    (∫ s in (1:ℝ)..y, 200/s^2) = 200 * (1 - 1/y) := by
  have pos (s) (hs : s ∈ uIcc 1 y) : 0 < s :=
    lt_of_lt_of_le (lt_min zero_lt_one hy) hs.1
  have h (s) (hs : s ∈ uIcc 1 y) :
      HasDerivAt (fun z : ℝ => -200 * z⁻¹) (200/s^2) s := by
    convert! (hasDerivAt_inv (pos s hs).ne').const_mul (-200) using 1
    ring
  have hi : ContinuousOn (fun s : ℝ => 200/s^2) (uIcc 1 y) :=
    (continuousOn_const (c := (200 : ℝ))).div (continuousOn_id.pow 2) (fun s hs => pow_ne_zero _ (pos s hs).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hi.intervalIntegrable]
  simp only [inv_one]
  ring

theorem m1 :
    curve 0 = 1 ∧
    (∀ t ∈ Ico (0:ℝ) 200, HasDerivAt curve (curve t ^ 2 / 200) t) ∧
    (∀ I : Set ℝ, I.OrdConnected → 0 ∈ I → ∀ x : ℝ → ℝ, x 0 = 1 →
      (∀ t ∈ I, HasDerivWithinAt x (x t ^ 2 / 200) I t) →
      (∀ t ∈ I, t < 200) ∧ ∀ t ∈ I, 0 ≤ t → x t = curve t) ∧
    curve 100 = 2 ∧ curve 150 = 4 ∧ curve 175 = 8 ∧ curve 187.5 = 16 ∧
    (∀ c : ℝ, 0 < c → ∀ (I : Set ℝ) (x : ℝ → ℝ),
      (∀ t ∈ I, HasDerivWithinAt x (x t / 70) I t) →
      ∀ t ∈ I, HasDerivWithinAt (fun s => c*x s) (c*x t / 70) I t) ∧
    (∀ y : ℝ, 0 < y → (∫ s in (1:ℝ)..y, 200/s^2) = 200 * (1-1/y) ∧
      200 * (1-1/y) < 200) ∧
    (∫ s in (1:ℝ)..2, 200/s^2) = 100 := by
  refine ⟨by norm_num [curve], ?_, ?_, by norm_num [curve], by norm_num [curve],
    by norm_num [curve], by norm_num [curve], ?_, ?_, ?_⟩
  · intro t ht
    have h := sub_pos.mpr ht.2
    convert! (hasDerivAt_const t (200:ℝ)).div
      ((hasDerivAt_const t (200:ℝ)).sub (hasDerivAt_id' t)) h.ne' using 1
    simp only [curve, Pi.sub_apply, zero_mul, zero_sub, mul_neg, mul_one, neg_neg, div_pow]
    ring
  · intro I hI h0 x init ode
    have ho (t) (ht : t ∈ I) : HasDerivWithinAt x (1/200 * x t ^ 2) I t := by
      rw [show 1/200 * x t ^ 2 = x t ^ 2 / 200 by ring]
      exact ode t ht
    obtain ⟨bound, eq, _⟩ := m5 (by norm_num : (0:ℝ) < 1/200) zero_lt_one hI h0 x init ho
    refine ⟨by norm_num at bound; exact bound, fun t ht hn => ?_⟩
    rw [(eq t ht hn).2.2, curve, show (1:ℝ)-1/200*1*t = (200-t)/200 by ring]
    rw [div_div_eq_mul_div]
    ring
  · intro c _ I x hx t ht
    rw [mul_div_assoc]
    exact (hx t ht).const_mul c
  · intro y hy
    exact ⟨travel hy, by linarith [one_div_pos.mpr hy]⟩
  · rw [travel (by norm_num)]
    norm_num

end Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday1.Quadratic

import Arche.Lessons.Next.N10Roads.Lanes

namespace Arche.Lessons.Next.N10Roads.Centres
open Set SharedA Lanes
open Arche.Lessons.Curves.Curvature (U unit)
noncomputable section

variable {γ : ℝ → ℂ} {θ κ ρ : ℝ → ℝ} {a b : ℝ}

/-- The centres `γ + ρ N`. -/
def centre (γ : ℝ → ℂ) (θ ρ : ℝ → ℝ) (s : ℝ) : ℂ := γ s + ρ s • N (θ s)

/-- Step 1: `c' = ρ' N`, for a curve with the speed `v`, whose angle has the derivative `w` with
`ρ w = v`. For the parameter arc length `v = 1` and `w = κ`. -/
lemma centre_deriv {S : Set ℝ} {s v w r : ℝ} (hg : HasDerivWithinAt γ (v • U (θ s)) S s)
    (ht : HasDerivWithinAt θ w S s) (hr : HasDerivWithinAt ρ r S s) (hv : ρ s * w = v) :
    HasDerivWithinAt (centre γ θ ρ) (r • N (θ s)) S s := by
  have := hg.add (hr.smul (N_deriv ht))
  rw [show r • N (θ s) = v • U (θ s) + (ρ s • (-w) • U (θ s) + r • N (θ s)) by
    rw [smul_smul, mul_neg, hv, neg_smul]; abel]
  exact this

/-- Step 3: the length of the way of the centres is `∫ |ρ'|`, and `ρ'` has one sign. -/
lemma way_length {s t : ℝ} (hst : s < t) {c : ℝ → ℂ} {r : ℝ → ℝ}
    (hd : ∀ u ∈ Icc s t, HasDerivWithinAt c (r u • N (θ u)) (Icc s t) u)
    (hr : ∀ u ∈ Icc s t, HasDerivWithinAt ρ (r u) (Icc s t) u)
    (hc : ContinuousOn r (Icc s t)) (h0 : ∀ u ∈ Ioo s t, r u ≠ 0) :
    length c s t = |ρ t - ρ s| := by
  have h1 : length c s t = ∫ u in s..t, |r u| :=
    length_eq hst hd fun u _ => by rw [norm_smul, N_norm, mul_one, Real.norm_eq_abs]
  have h2 := ftc hst.le hr hc
  have sign : (∀ u ∈ Ioo s t, 0 ≤ r u) ∨ ∀ u ∈ Ioo s t, r u ≤ 0 := by
    by_contra! hn
    obtain ⟨⟨u, hu, hu0⟩, v, hv, hv0⟩ := hn
    obtain ⟨w, hw, e⟩ := isPreconnected_Ioo.intermediate_value hu hv
      (hc.mono Ioo_subset_Icc_self) ⟨hu0.le, hv0.le⟩
    exact h0 w hw e
  have key : ∀ f g : ℝ → ℝ, (∀ u ∈ Ioo s t, f u = g u) → (∫ u in s..t, f u) = ∫ u in s..t, g u :=
    fun f g h => by
      rw [intervalIntegral.integral_of_le hst.le, intervalIntegral.integral_of_le hst.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h
  have nonneg : 0 ≤ ∫ u in s..t, |r u| :=
    intervalIntegral.integral_nonneg hst.le fun u _ => abs_nonneg _
  rw [h1, ← h2]
  rcases sign with h | h
  · have e := key (fun u => |r u|) r fun u hu => abs_of_nonneg (h u hu)
    rw [e] at nonneg ⊢
    exact (abs_of_nonneg nonneg).symm
  · have e := key (fun u => |r u|) (fun u => -r u) fun u hu => abs_of_nonpos (h u hu)
    rw [e, intervalIntegral.integral_neg] at nonneg ⊢
    exact (abs_of_nonpos (by linarith)).symm

/-- geo.roads.centres.proof. A road on `[a,b]` with the curvature `κ > 0`, which has a continuous
derivative; `ρ = 1/κ`, `c = γ + ρ N` and `r = ρ'`. -/
theorem centres (hab : a < b) (h : Road (Icc a b) γ θ κ) (hk : ContDiffOn ℝ 1 κ (Icc a b))
    (hpos : ∀ s ∈ Icc a b, 0 < κ s) (hρ : ∀ s, ρ s = 1 / κ s) :
    ∃ r : ℝ → ℝ, (∀ s ∈ Icc a b, HasDerivWithinAt ρ (r s) (Icc a b) s) ∧
      -- (a)
      (∀ s ∈ Icc a b, HasDerivWithinAt (centre γ θ ρ) (r s • N (θ s)) (Icc a b) s) ∧
      -- (b)
      (∀ s ∈ Icc a b, HasDerivWithinAt (lane γ θ (ρ s)) 0 (Icc a b) s ∧
        lane γ θ (ρ s) s = centre γ θ ρ s ∧
        ∀ d, d < ρ s → ¬HasDerivWithinAt (lane γ θ d) 0 (Icc a b) s) ∧
      -- (c)
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → (∀ u ∈ Ioo s t, r u ≠ 0) →
        length (centre γ θ ρ) s t = |ρ t - ρ s|) ∧
      (∀ s ∈ Icc a b, r s ≠ 0 → γ s ≠ centre γ θ ρ s ∧ r s • N (θ s) ≠ 0 ∧
        ∀ w : ℂ, (∃ x : ℝ, w = γ s + x • (centre γ θ ρ s - γ s)) ↔
          ∃ x : ℝ, w = centre γ θ ρ s + x • (r s • N (θ s))) := by
  have ud := uniqueDiffOn_Icc hab
  have hρ0 : ∀ s ∈ Icc a b, 0 < ρ s := fun s hs => by rw [hρ]; exact one_div_pos.2 (hpos s hs)
  have hρk : ∀ s ∈ Icc a b, ρ s * κ s = 1 := fun s hs => by
    rw [hρ]; exact one_div_mul_cancel (hpos s hs).ne'
  have hs1 : ContDiffOn ℝ 1 ρ (Icc a b) := by
    rw [show ρ = fun s => 1 / κ s from funext hρ]
    exact contDiffOn_const.div hk fun s hs => (hpos s hs).ne'
  let r := derivWithin ρ (Icc a b)
  have hr : ∀ s ∈ Icc a b, HasDerivWithinAt ρ (r s) (Icc a b) s := fun s hs =>
    (hs1.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  have hrc : ContinuousOn r (Icc a b) := hs1.continuousOn_derivWithin ud le_rfl
  have ha : ∀ s ∈ Icc a b, HasDerivWithinAt (centre γ θ ρ) (r s • N (θ s)) (Icc a b) s :=
    fun s hs => centre_deriv (v := 1) (by rw [one_smul]; exact h.vel s hs) (h.ang s hs)
      (hr s hs) (hρk s hs)
  refine ⟨r, hr, ha, fun s hs => ⟨?_, rfl, fun d hd h0 => ?_⟩, fun s hs t ht hst h0 => ?_,
    fun s hs h0 => ?_⟩
  · have := lane_deriv h (ρ s) hs
    rwa [hρk s hs, sub_self, zero_smul] at this
  · have e := (ud s hs).eq_deriv _ h0 (lane_deriv h d hs)
    have e1 : 1 - d * κ s = 0 := (smul_eq_zero.1 e.symm).resolve_right (U_ne _)
    have := mul_lt_mul_of_pos_right hd (hpos s hs)
    rw [hρk s hs] at this
    linarith
  · have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    exact way_length hst (fun u hu => (ha u (sub hu)).mono sub)
      (fun u hu => (hr u (sub hu)).mono sub) (hrc.mono sub) h0
  · have hN : N (θ s) ≠ 0 := norm_ne_zero_iff.1 (by rw [N_norm]; exact one_ne_zero)
    have hd : centre γ θ ρ s - γ s = ρ s • N (θ s) := add_sub_cancel_left _ _
    have hp := (hρ0 s hs).ne'
    refine ⟨fun e => smul_ne_zero hp hN (by rw [← hd, ← e, sub_self]), smul_ne_zero h0 hN,
      fun w => ?_⟩
    rw [hd]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(x - 1) * ρ s / r s, ?_⟩
      rw [smul_smul, smul_smul, div_mul_cancel₀ _ h0, sub_mul, one_mul, sub_smul]
      unfold centre; abel
    · rintro ⟨x, rfl⟩
      refine ⟨1 + x * r s / ρ s, ?_⟩
      rw [smul_smul, smul_smul, add_mul, one_mul, div_mul_cancel₀ _ hp, add_smul]
      unfold centre; abel

end
end Arche.Lessons.Next.N10Roads.Centres

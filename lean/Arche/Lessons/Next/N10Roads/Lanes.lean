import Arche.Lessons.Next.N10Roads.SharedA
import Arche.Lessons.Curves.RotationIndex

namespace Arche.Lessons.Next.N10Roads.Lanes
open Set SharedA Real
open Arche.Lessons.Curves.Curvature (U unit)
noncomputable section

variable {γ : ℝ → ℂ} {θ κ : ℝ → ℝ} {L : ℝ}

/-- The lane `γ + d N`, on the left for `d > 0`. -/
def lane (γ : ℝ → ℂ) (θ : ℝ → ℝ) (d : ℝ) (s : ℝ) : ℂ := γ s + d • N (θ s)

/-- Step 1: `γ_d' = (1 - dκ) γ'`. No closed road is needed here. -/
lemma lane_deriv {S : Set ℝ} (h : Road S γ θ κ) (d : ℝ) {s : ℝ} (hs : s ∈ S) :
    HasDerivWithinAt (lane γ θ d) ((1 - d * κ s) • U (θ s)) S s := by
  have := (h.vel s hs).add ((N_deriv (h.ang s hs)).const_smul d)
  rw [show (1 - d * κ s) • U (θ s) = U (θ s) + d • (-κ s) • U (θ s) by
    rw [sub_smul, one_smul, mul_smul, neg_smul, smul_neg]; abel]
  exact this

/-- Step 2: the length is the integral of `1 - dκ`. -/
lemma lane_length (hL : 0 < L) (h : Road (Icc 0 L) γ θ κ) (hc : ContinuousOn κ (Icc 0 L))
    {d : ℝ} (hd : ∀ s ∈ Icc 0 L, d * κ s ≤ 1) :
    length (lane γ θ d) 0 L = L - d * (θ L - θ 0) := by
  have h1 : length (lane γ θ d) 0 L = ∫ s in (0 : ℝ)..L, (1 - d * κ s) :=
    length_eq hL (fun s hs => lane_deriv h d hs) fun s hs => by
      rw [norm_smul, unit, mul_one, norm_of_nonneg (by linarith [hd s hs])]
  have hi : IntervalIntegrable κ MeasureTheory.volume 0 L := hc.intervalIntegrable_of_Icc hL.le
  rw [h1, intervalIntegral.integral_sub (by simp) (hi.const_mul d),
    intervalIntegral.integral_const_mul, ftc hL.le h.ang hc]
  simp

/-- geo.roads.lanes.proof. A closed road `γ` of the length `L`, whose direction changes by the
angle `2πm`. For a road without crossings `m = ±1`, and the road with the inside on its left is
the one with `m > 0`. -/
theorem lanes (hL : 0 < L) (h : Road (Icc 0 L) γ θ κ) (hc : ContinuousOn κ (Icc 0 L))
    (hp : γ 0 = γ L) (hv : U (θ 0) = U (θ L)) :
    (∃ m : ℤ, θ L - θ 0 = 2 * π * m) ∧ ∀ m : ℤ, θ L - θ 0 = 2 * π * m →
      -- (a)
      (∀ d, ∀ s ∈ Icc 0 L,
        HasDerivWithinAt (lane γ θ d) ((1 - d * κ s) • U (θ s)) (Icc 0 L) s) ∧
      -- (b)
      (∀ d, (∀ s ∈ Icc 0 L, d * κ s ≤ 1) → length (lane γ θ d) 0 L = L - 2 * π * m * d) ∧
      -- the last claim
      (InjOn γ (Ico 0 L) → (m = 1 ∨ m = -1) ∧
        (0 < m → m = 1 ∧ ∀ d, 0 < d → (∀ s ∈ Icc 0 L, κ s < 0 → d ≤ 1 / |κ s|) →
          length (lane γ θ (-d)) 0 L = L + 2 * π * d)) := by
  refine ⟨?_, fun m hm => ?_⟩
  · obtain ⟨m, e⟩ := (U_eq _ _).1 hv.symm
    exact ⟨m, by rw [e]; ring⟩
  have hb : ∀ d, (∀ s ∈ Icc 0 L, d * κ s ≤ 1) →
      length (lane γ θ d) 0 L = L - 2 * π * m * d := fun d hd => by
    rw [lane_length hL h hc hd, hm]; ring
  refine ⟨fun d s hs => lane_deriv h d hs, hb, fun hi => ?_⟩
  have ct : ContinuousOn θ (Icc 0 L) := fun s hs => (h.ang s hs).continuousWithinAt
  have hr := Curves.RotationIndex.rotation (T := fun s => U (θ s)) hL
    (fun s hs => (h.vel s hs).continuousWithinAt) (U_cont.comp_continuousOn ct)
    (fun s hs => (h.vel s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    hp hv hi (fun s _ => unit _) ct (fun s _ => rfl)
  have hm1 : m = 1 ∨ m = -1 := by
    rw [hm] at hr
    refine hr.imp (fun e => ?_) fun e => ?_
    · have : (m : ℝ) = 1 := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
      exact_mod_cast this
    · have : (m : ℝ) = -1 := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
      exact_mod_cast this
  refine ⟨hm1, fun h0 => ?_⟩
  obtain rfl : m = 1 := hm1.resolve_right (by omega)
  refine ⟨rfl, fun d hd hk => ?_⟩
  rw [hb (-d) fun s hs => ?_]
  · push_cast; ring
  · -- where `κ ≥ 0` the condition holds, and for `κ < 0` it is the condition on the radius
    rcases le_or_gt 0 (κ s) with hk0 | hk0
    · nlinarith
    · have := (le_div_iff₀ (abs_pos.2 hk0.ne)).1 (hk s hs hk0)
      rw [abs_of_neg hk0] at this
      linarith

end
end Arche.Lessons.Next.N10Roads.Lanes

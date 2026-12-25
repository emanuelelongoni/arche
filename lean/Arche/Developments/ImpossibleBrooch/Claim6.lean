import Arche.Developments.ImpossibleBrooch.Claim4
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.ProperSpace.Real

set_option autoImplicit false

namespace Arche.Developments.ImpossibleBrooch.Claim6

/-!
Certificate for the claim `m6` of `dev.geo.motions.centre.impossible-brooch`, the problem
"The smallest box".

The first parts hold in every Euclidean space `E` of finite dimension, so in particular in the plane.
The closed disc of radius `R` about `M` is `Metric.closedBall M R`. For the figure with infinitely
many symmetries the plane is modelled by the complex numbers `ℂ`, and the angle of `x` degrees is
`x · π/180`.
-/

open Complex Metric
open Arche.Developments.ImpossibleBrooch.Claim4 (turn turn_apply turn_eq_self)

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The computation of the first part, from `|a + b|² + |a - b|² = 2|a|² + 2|b|²`. -/
theorem dist_midpoint_sq (X M N : E) : dist X (midpoint ℝ M N) ^ 2 =
    dist X M ^ 2 / 2 + dist X N ^ 2 / 2 - dist M N ^ 2 / 4 := by
  have h1 : X - midpoint ℝ M N = (2⁻¹ : ℝ) • ((X - M) + (X - N)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have h2 := parallelogram_law_with_norm ℝ (X - M) (X - N)
  rw [show X - M - (X - N) = N - M by abel] at h2
  rw [dist_eq_norm, h1, norm_smul, dist_eq_norm X, dist_eq_norm X, dist_comm M N, dist_eq_norm N,
    mul_pow, Real.norm_eq_abs, sq_abs]
  linear_combination h2 / 4

/-- A set in two closed discs of the same radius lies in a smaller one. -/
theorem smaller_disc {F : Set E} (hF : F.Nonempty) {M N : E} {R : ℝ} (hMN : M ≠ N)
    (hM : F ⊆ closedBall M R) (hN : F ⊆ closedBall N R) :
    ∃ r, 0 ≤ r ∧ r < R ∧ F ⊆ closedBall (midpoint ℝ M N) r := by
  have hd : 0 < dist M N := dist_pos.2 hMN
  have key : ∀ X ∈ F, dist X (midpoint ℝ M N) ^ 2 ≤ R ^ 2 - dist M N ^ 2 / 4 := fun X hX => by
    have h1 := pow_le_pow_left₀ dist_nonneg (mem_closedBall.1 (hM hX)) 2
    have h2 := pow_le_pow_left₀ dist_nonneg (mem_closedBall.1 (hN hX)) 2
    rw [dist_midpoint_sq]
    linarith
  obtain ⟨Y, hY⟩ := hF
  have hR : 0 ≤ R := dist_nonneg.trans (mem_closedBall.1 (hM hY))
  refine ⟨√(R ^ 2 - dist M N ^ 2 / 4), Real.sqrt_nonneg _, ?_, fun X hX => ?_⟩
  · have hR' : 0 < R := by
      refine hR.lt_of_ne fun h => ?_
      have := key Y hY
      rw [← h] at this
      nlinarith [sq_nonneg (dist Y (midpoint ℝ M N))]
    rw [Real.sqrt_lt' hR']
    have := pow_pos hd 2
    linarith
  · exact mem_closedBall.2 (Real.le_sqrt_of_sq_le (key X hX))

/-- The disc of radius `R` about `c` is a smallest closed disc in which `F` lies. -/
def IsSmallest (F : Set E) (c : E) (R : ℝ) : Prop :=
  F ⊆ closedBall c R ∧ ∀ c' R', F ⊆ closedBall c' R' → R ≤ R'

theorem unique_centre {F : Set E} (hF : F.Nonempty) {c c' : E} {R R' : ℝ} (h : IsSmallest F c R)
    (h' : IsSmallest F c' R') : c' = c ∧ R' = R := by
  obtain rfl : R' = R := le_antisymm (h'.2 _ _ h.1) (h.2 _ _ h'.1)
  refine ⟨?_, rfl⟩
  by_contra hne
  obtain ⟨r, -, hr, hs⟩ := smaller_disc hF hne h'.1 h.1
  exact absurd (h.2 _ _ hs) (not_le.2 hr)

/-- A smallest closed disc exists: the radius of the disc about `c` that just contains `F` depends
continuously on `c`, and it is large if `c` is far away. -/
theorem exists_smallest [FiniteDimensional ℝ E] {F : Set E} (hF : F.Nonempty)
    (hb : Bornology.IsBounded F) : ∃ c R, IsSmallest F c R := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨Y, hY⟩ := hF
  let ρ : E → ℝ := fun c => sSup ((fun X => dist X c) '' F)
  have bdd : ∀ c, BddAbove ((fun X => dist X c) '' F) := fun c => by
    obtain ⟨R, hR⟩ := hb.subset_closedBall c
    exact ⟨R, by rintro _ ⟨X, hX, rfl⟩; exact hR hX⟩
  have le : ∀ c, ∀ X ∈ F, dist X c ≤ ρ c := fun c X hX => le_csSup (bdd c) ⟨X, hX, rfl⟩
  have least : ∀ c R, F ⊆ closedBall c R → ρ c ≤ R := fun c R h =>
    csSup_le ⟨_, Y, hY, rfl⟩ (by rintro _ ⟨X, hX, rfl⟩; exact h hX)
  have lip : LipschitzWith 1 ρ := LipschitzWith.of_le_add fun c c' =>
    least _ _ fun X hX => mem_closedBall.2 <| by
      have := dist_triangle X c' c
      have := le c' X hX
      rw [dist_comm c c']
      linarith
  have far : Filter.Tendsto ρ (Filter.cocompact E) Filter.atTop :=
    Filter.tendsto_atTop_mono (fun c => le c Y hY) (tendsto_dist_left_cocompact_atTop Y)
  obtain ⟨c, hc⟩ := lip.continuous.exists_forall_le far
  exact ⟨c, ρ c, fun X hX => le c X hX, fun c' R' h => (hc c').trans (least c' R' h)⟩

/-- An isometry that sends `F` onto itself fixes the centre of the smallest disc. -/
theorem centre_fixed {F : Set E} (hF : F.Nonempty) {c : E} {R : ℝ} (h : IsSmallest F c R)
    {g : E ≃ᵢ E} (hg : g '' F = F) : g c = c := by
  refine (unique_centre hF h ⟨?_, h.2⟩).1
  rw [← hg, ← g.image_closedBall]
  exact Set.image_mono h.1

end

/-! ### A figure with infinitely many symmetries -/

/-- The point of the unit circle at the angle of `k √2` degrees. -/
noncomputable def point (k : ℤ) : ℂ := exp ((k * √2 * (Real.pi / 180) : ℝ) * I)

/-- The points of the unit circle at the angles `k √2` degrees, for all integers `k`. -/
noncomputable def brooch : Set ℂ := Set.range point

/-- The turn about 0 by `√2` degrees. -/
noncomputable def tau : ℂ ≃ᵢ ℂ := turn 0 (√2 * (Real.pi / 180))

theorem point_zero : point 0 = 1 := by simp [point]

theorem point_add (k l : ℤ) : point (k + l) = point k * point l := by
  rw [point, point, point, ← exp_add]; congr 1; push_cast; ring

theorem tau_apply (z : ℂ) : tau z = point 1 * z := by
  rw [tau, turn_apply, point]; simp

theorem tau_zpow (k : ℤ) : ∀ z : ℂ, (tau ^ k) z = point k * z := by
  induction k using Int.induction_on with
  | zero => intro z; rw [point_zero, one_mul]; rfl
  | succ n ih =>
    intro z
    rw [zpow_add_one]
    change (tau ^ (n : ℤ)) (tau z) = _
    rw [ih, tau_apply, point_add, mul_assoc]
  | pred n ih =>
    intro z
    rw [zpow_sub_one]
    change (tau ^ (-n : ℤ)) (tau.symm z) = _
    have h : tau.symm z = point (-1) * z := by
      rw [tau.symm_apply_eq, tau_apply, ← mul_assoc, ← point_add]
      simp [point_zero]
    rw [ih, h, ← mul_assoc, ← point_add, sub_eq_add_neg]

/-- `k √2` is an integer only for `k = 0`. -/
theorem eq_zero_of_mul_sqrt {k n : ℤ} (h : (k : ℝ) * √2 = n) : k = 0 := by
  by_contra hk
  exact (irrational_sqrt_two.intCast_mul hk).ne_int n h

theorem point_injective : Function.Injective point := fun k l h => by
  rw [point, point, exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h1 := congrArg im hn
  simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, intCast_re, intCast_im, mul_re,
    re_ofNat, im_ofNat] at h1
  have h2 : ((k - l : ℤ) : ℝ) * √2 = ((360 * n : ℤ) : ℝ) := by
    apply mul_right_cancel₀ (b := Real.pi / 180) (by positivity)
    push_cast
    linear_combination h1
  exact sub_eq_zero.1 (eq_zero_of_mul_sqrt h2)

theorem neg_one_notMem : (-1 : ℂ) ∉ brooch := by
  rintro ⟨k, h⟩
  rw [point, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have h1 := congrArg im hn
  simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, intCast_re, intCast_im, mul_re,
    re_ofNat, im_ofNat] at h1
  have h2 : (k : ℝ) * √2 = ((180 + 360 * n : ℤ) : ℝ) := by
    apply mul_right_cancel₀ (b := Real.pi / 180) (by positivity)
    push_cast
    linear_combination h1
  obtain rfl := eq_zero_of_mul_sqrt h2
  rw [Int.cast_zero, zero_mul] at h2
  have h3 : 180 + 360 * n = 0 := by exact_mod_cast h2.symm
  omega

theorem zpow_image (k : ℤ) : (tau ^ k) '' brooch = brooch := by
  ext z
  constructor
  · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
    exact ⟨k + l, by rw [tau_zpow, point_add]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨point (l - k), ⟨_, rfl⟩, by rw [tau_zpow, ← point_add, add_sub_cancel]⟩

theorem zpow_injective : Function.Injective fun k : ℤ => tau ^ k := fun k l h => by
  have h1 := congrArg (fun g : ℂ ≃ᵢ ℂ => g 1) h
  simp only [tau_zpow, mul_one] at h1
  exact point_injective h1

theorem tau_image : tau '' brooch = brooch := by simpa using zpow_image 1

theorem brooch_nonempty : brooch.Nonempty := ⟨_, 0, rfl⟩

theorem brooch_bounded : Bornology.IsBounded brooch :=
  (isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset <| by
    rintro _ ⟨k, rfl⟩
    rw [mem_closedBall, dist_zero_right, point, norm_exp_ofReal_mul_I]

/-- The claim `m6`. -/
theorem certificate :
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      -- `K` is the midpoint of `M` and `N`
      (∀ X M N : E, dist X (midpoint ℝ M N) ^ 2 =
        dist X M ^ 2 / 2 + dist X N ^ 2 / 2 - dist M N ^ 2 / 4) ∧
      ∀ F : Set E, F.Nonempty → Bornology.IsBounded F →
        -- in two discs of the same radius, then in a smaller one about the midpoint
        (∀ (M N : E) (R : ℝ), M ≠ N → F ⊆ closedBall M R → F ⊆ closedBall N R →
          ∃ r, 0 ≤ r ∧ r < R ∧ F ⊆ closedBall (midpoint ℝ M N) r) ∧
        -- there is exactly one smallest closed disc, given by its centre and its radius
        (∃! p : E × ℝ, IsSmallest F p.1 p.2) ∧
        -- its centre is fixed by every isometry that sends `F` onto itself
        ∀ (c : E) (R : ℝ), IsSmallest F c R → ∀ g : E ≃ᵢ E, g '' F = F → g c = c) ∧
    -- the points of the unit circle at the angles `k √2` degrees
    ((brooch = {z | ∃ k : ℤ, z = exp ((k * √2 * (Real.pi / 180) : ℝ) * I)}) ∧
      brooch.Nonempty ∧ Bornology.IsBounded brooch ∧
      -- the turn by `√2` degrees sends the set onto itself, and its powers are pairwise different
      turn 0 (√2 * (Real.pi / 180)) '' brooch = brooch ∧
      (∀ k l : ℤ, k ≠ l →
        turn 0 (√2 * (Real.pi / 180)) ^ k ≠ turn 0 (√2 * (Real.pi / 180)) ^ l) ∧
      {g : ℂ ≃ᵢ ℂ | g '' brooch = brooch}.Infinite ∧
      -- the half turn about 0 does not send it onto itself
      turn 0 Real.pi '' brooch ≠ brooch ∧
      -- 0 is the only point that all symmetries leave alone
      ∀ x : ℂ, (∀ g : ℂ ≃ᵢ ℂ, g '' brooch = brooch → g x = x) ↔ x = 0) := by
  refine ⟨fun E _ _ _ => ⟨dist_midpoint_sq, fun F hF hb =>
    ⟨fun M N R hMN hM hN => smaller_disc hF hMN hM hN, ?_,
      fun c R h g hg => centre_fixed hF h hg⟩⟩, ?_, brooch_nonempty, brooch_bounded, tau_image,
    fun k l hkl h => hkl (zpow_injective h),
    Set.infinite_of_injective_forall_mem zpow_injective zpow_image, fun h => ?_, ?_⟩
  · obtain ⟨c, R, h⟩ := exists_smallest hF hb
    refine ⟨(c, R), h, fun p hp => ?_⟩
    obtain ⟨h1, h2⟩ := unique_centre hF h hp
    exact Prod.ext h1 h2
  · ext z
    exact ⟨fun ⟨k, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, h.symm⟩⟩
  · refine neg_one_notMem ?_
    rw [← h]
    exact ⟨1, ⟨0, point_zero⟩, by rw [turn_apply, exp_pi_mul_I]; ring⟩
  · have ne : tau ≠ 1 := fun h => by
      have := @zpow_injective 1 0 (by simpa using h)
      omega
    have only : ∀ x, tau x = x → x = 0 := fun x hx => (turn_eq_self ne x).1 hx
    refine fun x => ⟨fun h => only x (h tau tau_image), ?_⟩
    rintro rfl g hg
    -- the centre of the smallest disc is fixed by all symmetries, so it is the centre of the turn
    obtain ⟨c, R, h⟩ := exists_smallest brooch_nonempty brooch_bounded
    obtain rfl := only c (centre_fixed brooch_nonempty h tau_image)
    exact centre_fixed brooch_nonempty h hg

end Arche.Developments.ImpossibleBrooch.Claim6

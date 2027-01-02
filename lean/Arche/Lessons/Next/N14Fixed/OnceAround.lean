import Arche.Lessons.Next.N14Fixed.Shared
import Arche.Lessons.Next.N14Orbits.LimitSetBasics
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-! Once around the circle: a fixed point that attracts everything and is not stable. -/

namespace Arche.Lessons.Next.N14Fixed.OnceAround

open Filter Topology Set Function Arche.Lessons.Next.N14Fixed.Shared

noncomputable section

/-- The function on the line. -/
def F (x : ℝ) : ℝ := x + (1 - Real.cos (2 * Real.pi * x)) / 10

lemma F_continuous : Continuous F := by unfold F; fun_prop

lemma F_add_one (x : ℝ) : F (x + 1) = F x + 1 := by
  have : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
  rw [F, F, this, Real.cos_add_two_pi]
  ring

lemma F_periodic : Periodic (fun x : ℝ => (F x : UnitAddCircle)) 1 := fun x => by
  show ((F (x + 1) : ℝ) : UnitAddCircle) = F x
  rw [F_add_one, AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- The map `T(x) = x + (1 - cos 2πx)/10` of the circle `ℝ/ℤ`. -/
def T : UnitAddCircle → UnitAddCircle := F_periodic.lift

lemma T_coe (x : ℝ) : T (x : UnitAddCircle) = (F x : UnitAddCircle) := rfl

lemma T_continuous : Continuous T :=
  continuous_quot_lift _ ((AddCircle.continuous_mk' 1).comp F_continuous)

lemma T_iterate (n : ℕ) (x : ℝ) : T^[n] (x : UnitAddCircle) = (F^[n] x : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, T_coe, iterate_succ_apply']

lemma F_hasDerivAt (x : ℝ) :
    HasDerivAt F (1 + Real.pi / 5 * Real.sin (2 * Real.pi * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  exact ((hasDerivAt_id x).add ((h1.cos.const_sub 1).div_const 10)).congr_deriv (by ring)

lemma F_deriv_pos (x : ℝ) : 0 < 1 + Real.pi / 5 * Real.sin (2 * Real.pi * x) := by
  have h1 := Real.neg_one_le_sin (2 * Real.pi * x)
  nlinarith [Real.pi_pos, Real.pi_le_four]

lemma F_strictMono : StrictMono F :=
  strictMono_of_deriv_pos fun x => by rw [(F_hasDerivAt x).deriv]; exact F_deriv_pos x

lemma le_F (x : ℝ) : x ≤ F x := by
  have := Real.cos_le_one (2 * Real.pi * x)
  unfold F
  linarith

/-- The steps have at most the length `1/5`. -/
lemma F_le (x : ℝ) : F x ≤ x + 1 / 5 := by
  have := Real.neg_one_le_cos (2 * Real.pi * x)
  unfold F
  linarith

/-- The fixed points of `F` are the integers. -/
lemma F_fixed_iff (x : ℝ) : F x = x ↔ ∃ k : ℤ, x = k := by
  have h : F x = x ↔ Real.cos (2 * Real.pi * x) = 1 := by
    unfold F
    constructor <;> intro h <;> linarith
  rw [h, Real.cos_eq_one_iff]
  refine exists_congr fun k => ?_
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [mul_comm (k : ℝ), mul_right_inj' hpi, eq_comm]

lemma F_add_int (x : ℝ) (k : ℤ) : F (x + k) = F x + k := by
  have : 2 * Real.pi * (x + k) = 2 * Real.pi * x + k * (2 * Real.pi) := by ring
  rw [F, F, this, Real.cos_add_int_mul_two_pi]
  ring

lemma coe_eq_coe_iff (x y : ℝ) : (x : UnitAddCircle) = y ↔ ∃ k : ℤ, x = y + k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun k => ?_
  rw [zsmul_eq_mul, mul_one]
  constructor <;> intro h <;> linarith

lemma T_fixed_iff (z : UnitAddCircle) : T z = z ↔ z = 0 := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    change T (x : UnitAddCircle) = x ↔ (x : UnitAddCircle) = 0
    rw [T_coe, coe_eq_coe_iff, ← AddCircle.coe_zero, coe_eq_coe_iff]
    simp only [zero_add]
    rw [← F_fixed_iff]
    refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨0, by simpa using h⟩⟩
    have h1 := le_F x
    have h2 := F_le x
    have h3 : (-1 : ℝ) < k := by linarith
    have h4 : (k : ℝ) < 1 := by linarith
    have h5 : -1 < k := by exact_mod_cast h3
    have h6 : k < 1 := by exact_mod_cast h4
    have : k = 0 := by omega
    simpa [this] using hk

lemma T_isHomeomorph : IsHomeomorph T := by
  refine isHomeomorph_iff_continuous_bijective.2 ⟨T_continuous, ?_, ?_⟩
  · intro z w
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      induction w using QuotientAddGroup.induction_on with
      | H y =>
        change T (x : UnitAddCircle) = T (y : UnitAddCircle) → (x : UnitAddCircle) = y
        rw [T_coe, T_coe, coe_eq_coe_iff, coe_eq_coe_iff]
        rintro ⟨k, hk⟩
        rw [← F_add_int] at hk
        exact ⟨k, F_strictMono.injective hk⟩
  · intro z
    induction z using QuotientAddGroup.induction_on with
    | H y =>
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show y - 1 / 5 ≤ y by linarith)
        F_continuous.continuousOn
        (show y ∈ Icc (F (y - 1 / 5)) (F y) from ⟨by linarith [F_le (y - 1 / 5)], le_F y⟩)
      exact ⟨(x : UnitAddCircle), by rw [T_coe, hx]⟩

lemma orbit_mono (x : ℝ) : Monotone fun n : ℕ => F^[n] x :=
  monotone_nat_of_le_succ fun n => by rw [iterate_succ_apply']; exact le_F _

/-- For `0 < x < 1` the numbers `Fⁿ(x)` increase to `1`. -/
lemma orbit_tendsto {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 1) := by
  have hF1 : F 1 = 1 := (F_fixed_iff 1).2 ⟨1, by simp⟩
  have hlt : ∀ n : ℕ, F^[n] x < 1 := fun n => by
    induction n with
    | zero => exact hx1
    | succ n ih =>
      rw [iterate_succ_apply', ← hF1]
      exact F_strictMono ih
  have hb : BddAbove (range fun n : ℕ => F^[n] x) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hlt n).le⟩
  have hL := tendsto_atTop_ciSup (orbit_mono x) hb
  generalize (⨆ n : ℕ, F^[n] x) = L at hL
  have hfix := Arche.Lessons.Next.N14Orbits.LimitSetBasics.fixed_of_tendsto F_continuous hL
  have hL1 : L ≤ 1 := le_of_tendsto' hL fun n => (hlt n).le
  have hL0 : 0 < L := hx0.trans_le ((orbit_mono x).ge_of_tendsto hL 0)
  obtain ⟨k, rfl⟩ := (F_fixed_iff L).1 hfix
  have h1 : 0 < k := by exact_mod_cast hL0
  have h2 : k ≤ 1 := by exact_mod_cast hL1
  have : k = 1 := by omega
  simpa [this] using hL

/-- Every orbit tends to `0`. -/
lemma T_tendsto (z : UnitAddCircle) : Tendsto (fun n : ℕ => T^[n] z) atTop (𝓝 0) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (0 : ℝ) 1, (x : UnitAddCircle) = z := by
    have := (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).ge (mem_univ z)
    simpa using this
  rcases hx.1.eq_or_lt with rfl | hx0
  · have h0 : T ((0 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := (T_fixed_iff _).2 rfl
    simp only [iterate_fixed h0]
    exact tendsto_const_nhds
  · simp only [T_iterate]
    have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
    rw [← h1]
    exact ((AddCircle.continuous_mk' (1 : ℝ)).tendsto 1).comp (orbit_tendsto hx0 hx.2)

/-- Points of `[1/4, 3/4]` have at least the distance `1/4` from `0` on the circle. -/
lemma far {y : ℝ} (h1 : 1 / 4 ≤ y) (h2 : y ≤ 3 / 4) : 1 / 4 ≤ dist (y : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  generalize round y = m
  rcases le_or_gt m 0 with hm | hm
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    exact le_trans (by linarith) (le_abs_self _)
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact le_trans (by linarith) (neg_le_abs _)

/-- However near to `0` one starts, some orbit comes to the distance `1/4`. -/
lemma leaves (δ : ℝ) (hδ : 0 < δ) :
    ∃ z : UnitAddCircle, dist z 0 < δ ∧ ∃ n : ℕ, 1 / 4 ≤ dist (T^[n] z) 0 := by
  obtain ⟨x, hx0, hx⟩ := exists_between (lt_min hδ (show (0 : ℝ) < 1 / 4 by norm_num))
  have hxδ := hx.trans_le (min_le_left _ _)
  have hx4 := hx.trans_le (min_le_right _ _)
  refine ⟨(x : UnitAddCircle), ?_, ?_⟩
  · rw [dist_zero_right, UnitAddCircle.norm_eq]
    have := round_le x 0
    simp only [Int.cast_zero, sub_zero, abs_of_pos hx0] at this
    exact this.trans_lt hxδ
  · -- the first time at which `1/4` is reached
    have hex : ∃ n : ℕ, 1 / 4 ≤ F^[n] x :=
      ((orbit_tendsto hx0 (by linarith)).eventually_const_le (by norm_num)).exists
    classical
    have hn := Nat.find_spec hex
    have hmin : ∀ m, m < Nat.find hex → ¬ 1 / 4 ≤ F^[m] x := fun m hm => Nat.find_min hex hm
    generalize Nat.find hex = n at hn hmin
    refine ⟨n, ?_⟩
    rw [T_iterate]
    refine far hn ?_
    cases n with
    | zero =>
      simp only [iterate_zero, id] at hn
      linarith
    | succ m =>
      have h1 := not_le.1 (hmin m (Nat.lt_succ_self m))
      rw [iterate_succ_apply']
      linarith [F_le (F^[m] x)]

/-- Certifies `top.fixed.false-attracts.witness`: the map `T(x) = x + (1 - cos 2πx)/10` of the
compact circle `ℝ/ℤ` is a homeomorphism, `0` is its only fixed point, every orbit tends to `0`, and
`0` is not stable, since from arbitrarily near starts an orbit comes to the distance `1/4`. So the
claim `top.fixed.false-attracts` is false. -/
theorem once_around :
    ((∀ x : ℝ, T (x : UnitAddCircle) =
        ((x + (1 - Real.cos (2 * Real.pi * x)) / 10 : ℝ) : UnitAddCircle)) ∧
      Continuous T ∧ IsHomeomorph T ∧ (∀ z, T z = z ↔ z = 0) ∧
      (∀ z, Tendsto (fun n : ℕ => T^[n] z) atTop (𝓝 0)) ∧
      (∀ δ > 0, ∃ z, dist z 0 < δ ∧ ∃ n : ℕ, 1 / 4 ≤ dist (T^[n] z) 0) ∧ ¬ Stable T 0) ∧
    ¬ ∀ (X : Type) [MetricSpace X] [CompactSpace X] (S : X → X) (p : X), Continuous S → S p = p →
      (∀ x, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 p)) → Stable S p := by
  have hns : ¬ Stable T 0 := fun h => by
    obtain ⟨δ, hδ, hst⟩ := h (1 / 4) (by norm_num)
    obtain ⟨z, hz, n, hn⟩ := leaves δ hδ
    exact absurd (hst z hz n) (not_lt.2 hn)
  exact ⟨⟨T_coe, T_continuous, T_isHomeomorph, T_fixed_iff, T_tendsto, leaves, hns⟩, fun h =>
    hns (h UnitAddCircle T 0 T_continuous ((T_fixed_iff 0).2 rfl) T_tendsto)⟩

end

end Arche.Lessons.Next.N14Fixed.OnceAround

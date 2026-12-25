import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ImpossibleBrooch.Claim1

/-!
Certificate for the claim `m1` of `dev.geo.motions.centre.impossible-brooch`, stated in the opening
and in the section "Four moves".

The Euclidean plane is the plane `ℂ` of the complex numbers with the distance `|z - w|`. The maps of
the plane that keep distances form the group `ℂ ≃ᵢ ℂ`, in which `g * f` is "first `f`, then `g`" and
`f⁻¹` is "`f` backwards". The definitions of this file are used in the next claims, too.
-/

open Complex Bornology
open scoped ComplexConjugate Real

/-- The shift by the vector `v`. -/
noncomputable def shift (v : ℂ) : ℂ ≃ᵢ ℂ := IsometryEquiv.addRight v

/-- The turn about the point `c` that multiplies every arrow by the complex number `a` of absolute
value 1. The turn by the angle `θ`, against the clock, is `turn c (Circle.exp θ)`. -/
noncomputable def turn (c : ℂ) (a : Circle) : ℂ ≃ᵢ ℂ :=
  shift c * (rotation a).toIsometryEquiv * shift (-c)

@[simp] theorem shift_apply (v z : ℂ) : shift v z = z + v := rfl

theorem turn_apply (c : ℂ) (a : Circle) (z : ℂ) : turn c a z = c + a * (z - c) := by
  change a * (z + -c) + c = _
  ring

theorem shift_inv (v : ℂ) : (shift v)⁻¹ = shift (-v) := by
  rw [inv_eq_iff_mul_eq_one]
  ext z
  simp [IsometryEquiv.mul_apply]

theorem turn_inv (c : ℂ) (a : Circle) : (turn c a)⁻¹ = turn c a⁻¹ := by
  rw [inv_eq_iff_mul_eq_one]
  ext z
  rw [IsometryEquiv.mul_apply, turn_apply, turn_apply, add_sub_cancel_left, ← mul_assoc,
    ← Circle.coe_mul, mul_inv_cancel]
  simp

theorem shift_pow (v : ℂ) (k : ℕ) (z : ℂ) : (shift v ^ k) z = z + k * v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', IsometryEquiv.mul_apply, ih, shift_apply]; push_cast; ring

theorem shift_zpow (v : ℂ) (k : ℤ) (z : ℂ) : (shift v ^ k) z = z + k * v := by
  cases k with
  | ofNat k => simpa using shift_pow v k z
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, shift_inv, shift_pow]; push_cast; ring

/-- The maps that send `F` onto itself form a group. -/
theorem image_mul {F : Set ℂ} {f g : ℂ ≃ᵢ ℂ} (hf : f '' F = F) (hg : g '' F = F) :
    (f * g) '' F = F := by
  rw [IsometryEquiv.coe_mul, Set.image_comp, hg, hf]

theorem image_inv {F : Set ℂ} {f : ℂ ≃ᵢ ℂ} (hf : f '' F = F) : (f⁻¹ : ℂ ≃ᵢ ℂ) '' F = F := by
  conv_lhs => rw [← hf]
  rw [← Set.image_comp, ← IsometryEquiv.coe_mul, inv_mul_cancel]
  simp

theorem image_zpow {F : Set ℂ} {f : ℂ ≃ᵢ ℂ} (hf : f '' F = F) (k : ℤ) :
    (f ^ k : ℂ ≃ᵢ ℂ) '' F = F := by
  have key : ∀ n : ℕ, (f ^ n : ℂ ≃ᵢ ℂ) '' F = F := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ']; exact image_mul hf ih
  cases k with
  | ofNat k => simpa using key k
  | negSucc k => rw [zpow_negSucc]; exact image_inv (key _)

/-- If the shift by `v` sends `F` onto itself, then `F` contains `X + k v` with each point `X`. -/
theorem shifted_mem {F : Set ℂ} {v : ℂ} (h : shift v '' F = F) {X : ℂ} (hX : X ∈ F) (k : ℤ) :
    X + k * v ∈ F := by
  rw [← shift_zpow, ← image_zpow h k]
  exact Set.mem_image_of_mem _ hX

/-- The points `X`, `X + v`, `X + 2 v`, ... go beyond every border. -/
theorem not_isBounded_shifts (X : ℂ) {v : ℂ} (hv : v ≠ 0) :
    ¬ IsBounded (Set.range fun k : ℕ => X + k * v) := by
  intro hb
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  obtain ⟨k, hk⟩ := exists_nat_gt ((C + ‖X‖) / ‖v‖)
  rw [div_lt_iff₀ (norm_pos_iff.2 hv)] at hk
  have h1 := hC _ ⟨k, rfl⟩
  have h2 : ‖(k : ℂ) * v‖ ≤ ‖X + k * v‖ + ‖X‖ := by
    simpa using norm_sub_le (X + k * v) X
  rw [norm_mul, Complex.norm_natCast] at h2
  linarith

/-- A bounded non-empty set is not sent onto itself by a shift that is not 0. -/
theorem not_isBounded_of_shift {F : Set ℂ} (hF : F.Nonempty) {v : ℂ} (hv : v ≠ 0)
    (h : shift v '' F = F) : ¬ IsBounded F := by
  obtain ⟨X, hX⟩ := hF
  refine fun hb => not_isBounded_shifts X hv (hb.subset ?_)
  rintro _ ⟨k, rfl⟩
  simpa using shifted_mem h hX k

theorem third_coe : ((Circle.exp (2 * π / 3) : Circle) : ℂ) = ⟨-1 / 2, √3 / 2⟩ := by
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [Circle.coe_exp]
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re, h, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · rw [exp_ofReal_mul_I_im, h, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem third_back_coe : ((Circle.exp (-(2 * π / 3)) : Circle) : ℂ) = ⟨-1 / 2, -(√3 / 2)⟩ := by
  rw [Circle.exp_neg, Circle.coe_inv_eq_conj, third_coe]
  rfl

theorem half_coe : ((Circle.exp π : Circle) : ℂ) = -1 := by simp

theorem sqrt3_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem third_sq (w : ℂ) (hw : w = ⟨-1 / 2, √3 / 2⟩) : w * w = -1 - w := by
  subst hw
  apply Complex.ext
  · simp; linarith [sqrt3_sq]
  · simp; ring

/-- A distance in the net of the points `m + n ω`. -/
theorem one_le_norm_net {m n : ℤ} (h : ¬ (m = 0 ∧ n = 0)) :
    1 ≤ ‖(m : ℂ) + n * (⟨-1 / 2, √3 / 2⟩ : ℂ)‖ := by
  have h1 : (1 : ℤ) ≤ m * m - m * n + n * n := by
    by_contra hc
    have h0 : 4 * (m * m - m * n + n * n) = (2 * m - n) ^ 2 + 3 * n ^ 2 := by ring
    have hn : n = 0 := by
      have : n ^ 2 = 0 := by nlinarith [sq_nonneg (2 * m - n), sq_nonneg n]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    subst hn
    have : m ^ 2 = 0 := by nlinarith [sq_nonneg m]
    exact h ⟨pow_eq_zero_iff two_ne_zero |>.1 this, rfl⟩
  have h2 : (1 : ℝ) ≤ m * m - m * n + n * n := by exact_mod_cast h1
  have h3 : ‖(m : ℂ) + n * (⟨-1 / 2, √3 / 2⟩ : ℂ)‖ ^ 2 = m * m - m * n + n * n := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp
    linear_combination (n * n / 4 : ℝ) * sqrt3_sq
  nlinarith [norm_nonneg ((m : ℂ) + n * (⟨-1 / 2, √3 / 2⟩ : ℂ))]

/-- The claim `m1`. -/
theorem certificate (P Q : ℂ) (r h : ℂ ≃ᵢ ℂ) (d d' v : ℂ)
    -- `r` is the turn by 120 degrees about `P`, and `h` is the half turn about `Q`
    (hr : r = turn P (Circle.exp (2 * π / 3))) (hh : h = turn Q (Circle.exp π))
    -- `d` is the arrow from `P` to `Q`, `d'` is `d` turned by -120 degrees, and `v = 2 (d - d')`
    (hd : d = Q - P) (hd' : d' = turn 0 (Circle.exp (-(2 * π / 3))) d) (hv : v = 2 * (d - d')) :
    -- first `r`, then `h`, then `r` backwards, then `h` backwards: this is the shift by `v`
    h⁻¹ * r⁻¹ * h * r = shift v ∧
    -- the way of `P`
    (r P = P ∧ h P = P + 2 * d ∧ r⁻¹ (P + 2 * d) = P + 2 * d' ∧
      h⁻¹ (P + 2 * d') = P + 2 * d - 2 * d') ∧
    -- the length of `v`
    (‖v‖ = 2 * √3 * dist P Q ∧
      (P ≠ Q → 3.4 * dist P Q < ‖v‖ ∧ ‖v‖ < 3.5 * dist P Q)) ∧
    -- if the two centres are the same, nothing has happened in the end
    (P = Q → h⁻¹ * r⁻¹ * h * r = 1) ∧
    -- a non-empty set with both symmetries, for two different centres
    (P ≠ Q → ∀ F : Set ℂ, F.Nonempty → r '' F = F → h '' F = F →
      (∀ X ∈ F, ∀ k : ℤ, X + k * v ∈ F) ∧ ¬ IsBounded F) ∧
    -- the whole plane is such a set
    (r '' Set.univ = Set.univ ∧ h '' Set.univ = Set.univ) ∧
    -- there is also one in which different points have at least the distance `2 |PQ|`
    (∃ F : Set ℂ, F.Nonempty ∧ r '' F = F ∧ h '' F = F ∧
      ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → 2 * dist P Q ≤ dist X Y) ∧
    -- in the group that `r` and `h` generate there is a turn by a sixth of a full turn, and every
    -- set with the symmetries `r` and `h` has this symmetry, too
    ∃ c : ℂ, turn c (Circle.exp (2 * π / 6)) ∈ Subgroup.closure {r, h} ∧
      ∀ F : Set ℂ, r '' F = F → h '' F = F → turn c (Circle.exp (2 * π / 6)) '' F = F := by
  have hω := third_sq _ rfl
  have rap : ∀ z, r z = P + ⟨-1 / 2, √3 / 2⟩ * (z - P) := fun z => by
    rw [hr, turn_apply, third_coe]
  have rin : ∀ z, r⁻¹ z = P + ⟨-1 / 2, -(√3 / 2)⟩ * (z - P) := fun z => by
    rw [hr, turn_inv, ← Circle.exp_neg, turn_apply, third_back_coe]
  have hap : ∀ z, h z = 2 * Q - z := fun z => by rw [hh, turn_apply, half_coe]; ring
  have hin : ∀ z, h⁻¹ z = 2 * Q - z := fun z => by
    rw [hh, turn_inv, turn_apply, Circle.coe_inv, half_coe]; norm_num; ring
  have hdd : d' = ⟨-1 / 2, -(√3 / 2)⟩ * d := by
    rw [hd', turn_apply, third_back_coe]; ring
  have hbar : (⟨-1 / 2, -(√3 / 2)⟩ : ℂ) = -1 - ⟨-1 / 2, √3 / 2⟩ := by
    apply Complex.ext <;> simp; norm_num
  have h4 : h⁻¹ * r⁻¹ * h * r = shift v := by
    ext z
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hin, rin, hap,
      rap, shift_apply, hv, hdd, hd, hbar]
    linear_combination (P - z) * hω
  have hlen : ‖v‖ = 2 * √3 * dist P Q := by
    have e : v = 2 * (⟨3 / 2, √3 / 2⟩ * (Q - P)) := by
      have : (⟨3 / 2, √3 / 2⟩ : ℂ) = 1 - ⟨-1 / 2, -(√3 / 2)⟩ := by
        apply Complex.ext <;> simp; norm_num
      rw [hv, hdd, hd, this]; ring
    have e2 : ‖(⟨3 / 2, √3 / 2⟩ : ℂ)‖ = √3 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), ← normSq_eq_norm_sq, normSq_apply]
      simp
      linarith [sqrt3_sq]
    rw [e, norm_mul, norm_mul, e2, dist_comm, dist_eq_norm]
    norm_num [mul_assoc]
  have hv0 : P ≠ Q → v ≠ 0 := fun hne => by
    rw [← norm_pos_iff, hlen]
    have := dist_pos.2 hne
    positivity
  refine ⟨h4, ⟨?_, ?_, ?_, ?_⟩, ⟨hlen, fun hne => ?_⟩, ?_, fun hne F hF h1 h2 => ?_, ⟨?_, ?_⟩,
    ?_, ?_⟩
  · rw [rap]; ring
  · rw [hap, hd]; ring
  · rw [rin, hdd]; ring
  · rw [hin, hd]; ring
  · have h0 := dist_pos.2 hne
    have l1 : 1.7 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have l2 : √3 < 1.75 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [hlen]
    constructor <;> nlinarith
  · rintro rfl
    rw [h4, hv, hdd, hd]
    ext z
    simp
  · have hs : shift v '' F = F := by
      rw [← h4]
      exact image_mul (image_mul (image_mul (image_inv h2) (image_inv h1)) h2) h1
    exact ⟨fun X hX k => shifted_mem hs hX k, not_isBounded_of_shift hF (hv0 hne) hs⟩
  · exact Set.image_univ_of_surjective r.surjective
  · exact Set.image_univ_of_surjective h.surjective
  · refine ⟨{z | ∃ m n : ℤ, z = P + 2 * d * (m + n * ⟨-1 / 2, √3 / 2⟩)}, ⟨P, 0, 0, by simp⟩,
      Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_, ?_⟩
    · rintro _ ⟨_, ⟨m, n, rfl⟩, rfl⟩
      refine ⟨-n, m - n, ?_⟩
      rw [rap]; push_cast
      linear_combination (2 * d * n) * hω
    · rintro _ ⟨m, n, rfl⟩
      refine ⟨_, ⟨n - m, -m, rfl⟩, ?_⟩
      rw [rap]; push_cast
      linear_combination (-(2 * d * m)) * hω
    · rintro _ ⟨_, ⟨m, n, rfl⟩, rfl⟩
      refine ⟨1 - m, -n, ?_⟩
      rw [hap, hd]; push_cast; ring
    · rintro _ ⟨m, n, rfl⟩
      refine ⟨_, ⟨1 - m, -n, rfl⟩, ?_⟩
      rw [hap, hd]; push_cast; ring
    · rintro _ ⟨m, n, rfl⟩ _ ⟨m', n', rfl⟩ hne
      have hmn : ¬ (m - m' = 0 ∧ n - n' = 0) := by
        rintro ⟨h1, h2⟩
        obtain rfl := sub_eq_zero.1 h1
        obtain rfl := sub_eq_zero.1 h2
        exact hne rfl
      have e : P + 2 * d * (m + n * ⟨-1 / 2, √3 / 2⟩) - (P + 2 * d * (m' + n' * ⟨-1 / 2, √3 / 2⟩))
          = 2 * d * (((m - m' : ℤ) : ℂ) + ((n - n' : ℤ) : ℂ) * ⟨-1 / 2, √3 / 2⟩) := by
        push_cast; ring
      have hdn : ‖2 * d‖ = 2 * dist P Q := by
        rw [norm_mul, hd, dist_comm, dist_eq_norm]; norm_num
      rw [dist_eq_norm (P + _), e, norm_mul, hdn]
      exact le_mul_of_one_le_right (by positivity) (one_le_norm_net hmn)
  · have h6 : ((Circle.exp (2 * π / 6) : Circle) : ℂ) = ⟨1 / 2, √3 / 2⟩ := by
      have h : 2 * π / 6 = π / 3 := by ring
      rw [Circle.coe_exp]
      apply Complex.ext
      · rw [exp_ofReal_mul_I_re, h, Real.cos_pi_div_three]
      · rw [exp_ofReal_mul_I_im, h, Real.sin_pi_div_three]
    -- the centre is the fixed point of `h` followed by `r` backwards
    have key : turn (P + 2 * (⟨-1 / 2, -(√3 / 2)⟩ * d) * ⟨1 / 2, √3 / 2⟩) (Circle.exp (2 * π / 6))
        = r⁻¹ * h := by
      have e1 : (⟨1 / 2, √3 / 2⟩ : ℂ) = 1 + ⟨-1 / 2, √3 / 2⟩ := by
        apply Complex.ext <;> simp; norm_num
      ext z
      rw [IsometryEquiv.mul_apply, rin, hap, turn_apply, h6, hbar, e1, hd]
      generalize (⟨-1 / 2, √3 / 2⟩ : ℂ) = w at hω
      grind
    obtain ⟨c, key⟩ : ∃ c, turn c (Circle.exp (2 * π / 6)) = r⁻¹ * h := ⟨_, key⟩
    refine ⟨c, ?_, fun F h1 h2 => ?_⟩
    · rw [key]
      exact mul_mem (inv_mem (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp))
    · rw [key]
      exact image_mul (image_inv h1) h2

end Arche.Developments.ImpossibleBrooch.Claim1

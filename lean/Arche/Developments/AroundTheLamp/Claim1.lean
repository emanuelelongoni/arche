import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.AroundTheLamp.Claim1

open TopologicalSpace Complex
open scoped Real

/-!
Certificate for the claim `m1` of `dev.top.sheaves.exact.around-the-lamp`, stated in the section
"The mistake that moves". Angles are numbers of degrees.
-/

/-! ### Points, angles and sectors -/

/-- The plane without `0`. The lamp stands at `0`. -/
abbrev Plane : Type := {z : ℂ // z ≠ 0}

/-- The point `r e^{it}`, where `t` is a number of degrees. -/
noncomputable def polar (r t : ℝ) : ℂ := r * exp ((t * (π / 180) : ℝ) * I)

theorem polar_eq (r t : ℝ) : polar r t =
    r * (Complex.cos (t * (π / 180) : ℝ) + Complex.sin (t * (π / 180) : ℝ) * I) := by
  rw [polar, exp_mul_I]

theorem norm_polar {r : ℝ} (hr : 0 < r) (t : ℝ) : ‖polar r t‖ = r := by
  rw [polar, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]

theorem polar_ne_zero {r : ℝ} (hr : 0 < r) (t : ℝ) : polar r t ≠ 0 :=
  norm_pos_iff.1 ((norm_polar hr t).symm ▸ hr)

/-- Two numbers of degrees belong to the same direction exactly if they differ by whole turns. -/
theorem polar_eq_polar_iff {r : ℝ} (hr : 0 < r) {s t : ℝ} :
    polar r s = polar r t ↔ ∃ n : ℤ, s = t + 360 * n := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hπ := Real.pi_pos.ne'
  rw [polar, polar, mul_right_inj' hr', exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  rw [show ((t * (π / 180) : ℝ) : ℂ) * I + n * (2 * π * I)
    = ((t * (π / 180) + n * (2 * π) : ℝ) : ℂ) * I by push_cast; ring, mul_left_inj' I_ne_zero,
    ofReal_inj]
  constructor
  · intro h
    apply mul_right_cancel₀ (div_ne_zero hπ (by norm_num : (180 : ℝ) ≠ 0))
    rw [h]; ring
  · rintro rfl
    ring

/-- Each point has an angle between `a` and `a + 360`. -/
theorem exists_polar (a : ℝ) (z : Plane) : ∃ t ∈ Set.Ico a (a + 360), z.1 = polar ‖z.1‖ t := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (by norm_num : (0 : ℝ) < 360)
    (arg z.1 / (π / 180)) a
  refine ⟨_, hn, ?_⟩
  have h : z.1 = polar ‖z.1‖ (arg z.1 / (π / 180)) := by
    rw [polar, div_mul_cancel₀ _ (div_ne_zero Real.pi_pos.ne' (by norm_num))]
    exact (norm_mul_exp_arg_mul_I _).symm
  exact h.trans ((polar_eq_polar_iff (norm_pos_iff.2 z.2)).2 ⟨-n, by simp; ring⟩)

/-- The sector of all points `r e^{it}` with `r > 0` and `a < t < b`, in degrees. -/
def sector (a b : ℝ) : Opens Plane where
  carrier := {z | ∃ r > 0, ∃ t ∈ Set.Ioo a b, z.1 = polar r t}
  is_open' := by
    have ho : IsOpen {w : ℂ | w.im / (π / 180) ∈ Set.Ioo a b} :=
      isOpen_Ioo.preimage (continuous_im.div_const _)
    convert (isOpenMap_exp _ ho).preimage (continuous_subtypeVal (p := fun z : ℂ => z ≠ 0)) using 1
    have hπ : π / 180 ≠ 0 := div_ne_zero Real.pi_pos.ne' (by norm_num)
    ext z
    constructor
    · rintro ⟨r, hr, t, ht, hz⟩
      refine ⟨(Real.log r : ℂ) + (t * (π / 180) : ℝ) * I, ?_, ?_⟩
      · change ((Real.log r : ℂ) + (t * (π / 180) : ℝ) * I).im / (π / 180) ∈ Set.Ioo a b
        rw [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add, mul_div_cancel_right₀ _ hπ]
        exact ht
      · rw [hz, exp_add, ← ofReal_exp, Real.exp_log hr, polar]
    · rintro ⟨w, hw, hz⟩
      refine ⟨Real.exp w.re, Real.exp_pos _, _, hw, ?_⟩
      rw [← hz, polar, div_mul_cancel₀ _ hπ, ofReal_exp, ← exp_add, re_add_im]

theorem mem_sector {a b : ℝ} {z : Plane} :
    z ∈ sector a b ↔ ∃ t ∈ Set.Ioo a b, z.1 = polar ‖z.1‖ t := by
  constructor
  · rintro ⟨r, hr, t, ht, hz⟩
    exact ⟨t, ht, by rw [hz, norm_polar hr]⟩
  · rintro ⟨t, ht, hz⟩
    exact ⟨_, norm_pos_iff.2 z.2, t, ht, hz⟩

/-- The point of the unit circle with the angle `t`. -/
noncomputable def pt (t : ℝ) : Plane := ⟨polar 1 t, polar_ne_zero one_pos t⟩

theorem pt_mem {a b t : ℝ} (h : t ∈ Set.Ioo a b) : pt t ∈ sector a b := ⟨1, one_pos, t, h, rfl⟩

/-- A point that has the angle `t` lies in the sector exactly if the sector contains `t` up to
whole turns. -/
theorem mem_sector_iff {a b t : ℝ} {z : Plane} (hz : z.1 = polar ‖z.1‖ t) :
    z ∈ sector a b ↔ ∃ n : ℤ, t + 360 * n ∈ Set.Ioo a b := by
  have h0 := norm_pos_iff.2 z.2
  rw [mem_sector]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨n, rfl⟩ := (polar_eq_polar_iff h0).1 (h.symm.trans hz)
    exact ⟨n, hs⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, hn, hz.trans ((polar_eq_polar_iff h0).2 ⟨-n, by push_cast; ring⟩)⟩

/-- A sector is in one piece. -/
theorem sector_preconnected (a b : ℝ) : IsPreconnected (sector a b : Set Plane) := by
  refine (Topology.IsInducing.isPreconnected_image (f := (Subtype.val : Plane → ℂ))
    ⟨rfl⟩).1 ?_
  have e : Subtype.val '' (sector a b : Set Plane) =
      (fun p : ℝ × ℝ => polar p.1 p.2) '' (Set.Ioi 0 ×ˢ Set.Ioo a b) := by
    ext z
    constructor
    · rintro ⟨z, ⟨r, hr, t, ht, hz⟩, rfl⟩
      exact ⟨(r, t), ⟨hr, ht⟩, hz.symm⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
      exact ⟨⟨_, polar_ne_zero hr t⟩, ⟨r, hr, t, ht, rfl⟩, rfl⟩
  rw [e]
  refine (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  unfold polar
  fun_prop

/-! ### Angle functions -/

/-- `g` is a continuous function on `U` that gives each point an angle, in degrees. -/
def IsAngle (U : Opens Plane) (g : U → ℝ) : Prop :=
  Continuous g ∧ ∀ z : U, z.1.1 = polar ‖z.1.1‖ (g z)

/-- On a sector of at most one full turn there is an angle function with values in its interval. -/
theorem exists_angle {a b : ℝ} (hab : b - a ≤ 360) :
    ∃ g, IsAngle (sector a b) g ∧ ∀ z, g z ∈ Set.Ioo a b := by
  have hπ := Real.pi_pos
  have hπ' : π / 180 ≠ 0 := by positivity
  let m := (a + b) / 2
  let g : sector a b → ℝ := fun z => m + arg (z.1.1 * exp ((-m * (π / 180) : ℝ) * I)) / (π / 180)
  have key (z : sector a b) (t : ℝ) (ht : t ∈ Set.Ioo a b) (hz : z.1.1 = polar ‖z.1.1‖ t) :
      z.1.1 * exp ((-m * (π / 180) : ℝ) * I) ∈ slitPlane ∧ g z = t := by
    have h0 := norm_pos_iff.2 z.1.2
    have e : z.1.1 * exp ((-m * (π / 180) : ℝ) * I) = polar ‖z.1.1‖ (t - m) := by
      conv_lhs => rw [hz]
      rw [polar, polar, mul_assoc, ← exp_add]
      congr 2
      push_cast; ring
    have h1 : -π < (t - m) * (π / 180) := by
      have : -180 < t - m := by change _ < t - (a + b) / 2; linarith [ht.1]
      nlinarith
    have h2 : (t - m) * (π / 180) < π := by
      have : t - m < 180 := by change t - (a + b) / 2 < _; linarith [ht.2]
      nlinarith
    have ha : arg (polar ‖z.1.1‖ (t - m)) = (t - m) * (π / 180) := by
      rw [polar_eq]
      exact arg_mul_cos_add_sin_mul_I h0 ⟨h1, h2.le⟩
    refine ⟨?_, ?_⟩
    · rw [e, mem_slitPlane_iff_arg, ha]
      exact ⟨h2.ne, polar_ne_zero h0 _⟩
    · change m + arg _ / (π / 180) = t
      rw [e, ha, mul_div_cancel_right₀ _ hπ']
      ring
  refine ⟨g, ⟨?_, fun z => ?_⟩, fun z => ?_⟩
  · refine continuous_const.add (Continuous.div_const (continuous_iff_continuousAt.2 fun z => ?_) _)
    obtain ⟨t, ht, hz⟩ := mem_sector.1 z.2
    refine ContinuousAt.comp (f := fun z : sector a b => z.1.1 * exp ((-m * (π / 180) : ℝ) * I))
      (continuousAt_arg (key z t ht hz).1) ?_
    fun_prop
  · obtain ⟨t, ht, hz⟩ := mem_sector.1 z.2
    rw [(key z t ht hz).2]; exact hz
  · obtain ⟨t, ht, hz⟩ := mem_sector.1 z.2
    rw [(key z t ht hz).2]; exact ht

/-- Two angles of the same point differ by whole turns. -/
theorem angle_diff {z : Plane} {s t : ℝ} (hs : z.1 = polar ‖z.1‖ s) (ht : z.1 = polar ‖z.1‖ t) :
    ∃ n : ℤ, t - s = 360 * n := by
  obtain ⟨n, hn⟩ := (polar_eq_polar_iff (norm_pos_iff.2 z.2)).1 (ht.symm.trans hs)
  exact ⟨n, by rw [hn]; ring⟩

/-- On an open set in one piece two angle functions differ by the same whole number of turns
everywhere. -/
theorem angle_diff_const {U : Opens Plane} (hU : IsPreconnected (U : Set Plane)) {g g' : U → ℝ}
    (hg : IsAngle U g) (hg' : IsAngle U g') : ∃ n : ℤ, ∀ z, g' z - g z = 360 * n := by
  choose n hn using fun z : U => angle_diff (hg.2 z) (hg'.2 z)
  have hc : Continuous fun z => (n z : ℝ) := by
    refine ((hg'.1.sub hg.1).div_const 360).congr fun z => ?_
    change (g' z - g z) / 360 = _
    rw [hn z]; ring
  have hl : IsLocallyConstant n := (IsLocallyConstant.iff_continuous n).2
    (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hc)
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hU
  rcases isEmpty_or_nonempty U with h | ⟨⟨z₀⟩⟩
  · exact ⟨0, fun z => h.elim z⟩
  · exact ⟨n z₀, fun z => by rw [hn z, hl.apply_eq_of_preconnectedSpace z z₀]⟩

/-- Restricting an angle function gives an angle function. -/
theorem IsAngle.res {U V : Opens Plane} (h : V ≤ U) {g : U → ℝ} (hg : IsAngle U g) :
    IsAngle V fun z => g ⟨z.1, h z.2⟩ :=
  ⟨hg.1.comp (continuous_subtypeVal.subtype_mk _), fun z => hg.2 ⟨z.1, h z.2⟩⟩

/-- The sectors of the three friends. -/
def S : Fin 3 → Opens Plane := ![sector (-75) 75, sector 45 195, sector 165 315]

/-- The difference `g' - g` on the common part of `U` and `V` is `n` turns everywhere. -/
def Turns {U V : Opens Plane} (g : U → ℝ) (g' : V → ℝ) (n : ℤ) : Prop :=
  ∀ (z : Plane) (h : z ∈ U) (h' : z ∈ V), g' ⟨z, h'⟩ - g ⟨z, h⟩ = 360 * n

/-- A whole number `n` with `lo < 360 n < hi`. -/
theorem int_bounds {n : ℤ} {lo hi : ℝ} (h1 : lo < 360 * n) (h2 : 360 * n < hi) (a b : ℤ)
    (ha : (360 * a : ℝ) ≤ lo) (hb : hi ≤ 360 * b) : a < n ∧ n < b := by
  constructor
  · have : (a : ℝ) < n := by linarith
    exact_mod_cast this
  · have : (n : ℝ) < b := by linarith
    exact_mod_cast this

theorem cover : ⨆ k, S k = ⊤ := by
  refine top_le_iff.1 fun z _ => Opens.mem_iSup.2 ?_
  obtain ⟨t, ht, hz⟩ := exists_polar (-60) z
  obtain ⟨h1, h2⟩ := ht
  rcases lt_or_ge t 60 with h | h
  · exact ⟨0, mem_sector.2 ⟨t, ⟨by linarith, by linarith⟩, hz⟩⟩
  · rcases lt_or_ge t 180 with h' | h'
    · exact ⟨1, mem_sector.2 ⟨t, ⟨by linarith, by linarith⟩, hz⟩⟩
    · exact ⟨2, mem_sector.2 ⟨t, ⟨by linarith, by linarith⟩, hz⟩⟩

theorem inter01 : S 0 ⊓ S 1 = sector 45 75 := by
  ext z
  obtain ⟨t, ⟨h1, h2⟩, hz⟩ := exists_polar 0 z
  change z ∈ sector (-75) 75 ∧ z ∈ sector 45 195 ↔ z ∈ sector 45 75
  rw [mem_sector_iff hz, mem_sector_iff hz, mem_sector_iff hz]
  constructor
  · rintro ⟨⟨n, hn1, hn2⟩, m, hm1, hm2⟩
    have := int_bounds (n := n - m) (lo := -270) (hi := 30) (by push_cast; linarith)
      (by push_cast; linarith) (-1) 1 (by norm_num) (by norm_num)
    obtain rfl : n = m := by omega
    exact ⟨n, hm1, hn2⟩
  · rintro ⟨n, hn1, hn2⟩
    exact ⟨⟨n, by linarith, hn2⟩, n, hn1, by linarith⟩

theorem inter12 : S 1 ⊓ S 2 = sector 165 195 := by
  ext z
  obtain ⟨t, ⟨h1, h2⟩, hz⟩ := exists_polar 0 z
  change z ∈ sector 45 195 ∧ z ∈ sector 165 315 ↔ z ∈ sector 165 195
  rw [mem_sector_iff hz, mem_sector_iff hz, mem_sector_iff hz]
  constructor
  · rintro ⟨⟨n, hn1, hn2⟩, m, hm1, hm2⟩
    have := int_bounds (n := n - m) (lo := -270) (hi := 30) (by push_cast; linarith)
      (by push_cast; linarith) (-1) 1 (by norm_num) (by norm_num)
    obtain rfl : n = m := by omega
    exact ⟨n, hm1, hn2⟩
  · rintro ⟨n, hn1, hn2⟩
    exact ⟨⟨n, by linarith, hn2⟩, n, hn1, by linarith⟩

theorem inter02 : S 0 ⊓ S 2 = sector 285 315 := by
  ext z
  obtain ⟨t, ⟨h1, h2⟩, hz⟩ := exists_polar 0 z
  change z ∈ sector (-75) 75 ∧ z ∈ sector 165 315 ↔ z ∈ sector 285 315
  rw [mem_sector_iff hz, mem_sector_iff hz, mem_sector_iff hz]
  constructor
  · rintro ⟨⟨n, hn1, hn2⟩, m, hm1, hm2⟩
    have := int_bounds (n := n - m) (lo := -390) (hi := -90) (by push_cast; linarith)
      (by push_cast; linarith) (-2) 0 (by norm_num) (by norm_num)
    obtain rfl : m = n + 1 := by omega
    push_cast at hm1 hm2
    exact ⟨n + 1, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨n, hn1, hn2⟩
    exact ⟨⟨n - 1, by push_cast; linarith, by push_cast; linarith⟩, n, by linarith, hn2⟩

theorem no_triple (z : Plane) : ¬∀ k, z ∈ S k := by
  intro h
  obtain ⟨t, ⟨h1, h2⟩, hz⟩ := exists_polar 0 z
  have h01 : z ∈ sector 45 75 := inter01 ▸ (⟨h 0, h 1⟩ : z ∈ S 0 ⊓ S 1)
  have h12 : z ∈ sector 165 195 := inter12 ▸ (⟨h 1, h 2⟩ : z ∈ S 1 ⊓ S 2)
  obtain ⟨n, hn1, hn2⟩ := (mem_sector_iff hz).1 h01
  obtain ⟨m, hm1, hm2⟩ := (mem_sector_iff hz).1 h12
  have := int_bounds (n := m - n) (lo := 0) (hi := 360) (by push_cast; linarith)
      (by push_cast; linarith) 0 1 (by norm_num) (by norm_num)
  omega

/-- The interval of the `k`-th friend: `(-75, 75)`, `(45, 195)`, `(165, 315)`. -/
def J : Fin 3 → Set ℝ := ![Set.Ioo (-75) 75, Set.Ioo 45 195, Set.Ioo 165 315]

theorem exists_angles (k : Fin 3) : ∃ g, IsAngle (S k) g ∧ ∀ z, g z ∈ J k := by
  fin_cases k
  · exact exists_angle (by norm_num)
  · exact exists_angle (by norm_num)
  · exact exists_angle (by norm_num)

theorem S_preconnected (k : Fin 3) : IsPreconnected (S k : Set Plane) := by
  fin_cases k <;> exact sector_preconnected _ _

/-- With angles in the three intervals the differences are `0`, `0` and `1` turns. -/
theorem turns_of_mem {g : ∀ k, S k → ℝ} (hg : ∀ k, IsAngle (S k) (g k)) (hJ : ∀ k z, g k z ∈ J k) :
    Turns (g 0) (g 1) 0 ∧ Turns (g 1) (g 2) 0 ∧ Turns (g 0) (g 2) 1 := by
  refine ⟨fun z h h' => ?_, fun z h h' => ?_, fun z h h' => ?_⟩
  all_goals
    obtain ⟨n, hn⟩ := angle_diff ((hg _).2 ⟨z, h⟩) ((hg _).2 ⟨z, h'⟩)
    have h1 := hJ _ ⟨z, h⟩
    have h2 := hJ _ ⟨z, h'⟩
    simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Set.mem_Ioo]
      at h1 h2
    change g _ ⟨z, h'⟩ - g _ ⟨z, h⟩ = 360 * n at hn
  · have := int_bounds (n := n) (lo := -30) (hi := 270) (by linarith) (by linarith) (-1) 1
      (by norm_num) (by norm_num)
    obtain rfl : n = 0 := by omega
    exact hn
  · have := int_bounds (n := n) (lo := -30) (hi := 270) (by linarith) (by linarith) (-1) 1
      (by norm_num) (by norm_num)
    obtain rfl : n = 0 := by omega
    exact hn
  · have := int_bounds (n := n) (lo := 90) (hi := 390) (by linarith) (by linarith) 0 2
      (by norm_num) (by norm_num)
    obtain rfl : n = 1 := by omega
    exact hn

theorem overlap_points : pt 60 ∈ S 0 ⊓ S 1 ∧ pt 180 ∈ S 1 ⊓ S 2 ∧ pt 300 ∈ S 0 ⊓ S 2 := by
  rw [inter01, inter12, inter02]
  exact ⟨pt_mem ⟨by norm_num, by norm_num⟩, pt_mem ⟨by norm_num, by norm_num⟩,
    pt_mem ⟨by norm_num, by norm_num⟩⟩

/-- For any angle functions on the three sectors the differences are whole numbers of turns, and
`c_01 + c_12 - c_02 = -1`. -/
theorem invariant {g : ∀ k, S k → ℝ} (hg : ∀ k, IsAngle (S k) (g k)) :
    ∃ c₀₁ c₁₂ c₀₂ : ℤ, Turns (g 0) (g 1) c₀₁ ∧ Turns (g 1) (g 2) c₁₂ ∧ Turns (g 0) (g 2) c₀₂ ∧
      c₀₁ + c₁₂ - c₀₂ = -1 := by
  choose e he hJ using exists_angles
  choose n hn using fun k => angle_diff_const (S_preconnected k) (he k) (hg k)
  obtain ⟨h1, h2, h3⟩ := turns_of_mem he hJ
  refine ⟨n 1 - n 0, n 2 - n 1, 1 + n 2 - n 0, fun z h h' => ?_, fun z h h' => ?_,
    fun z h h' => ?_, by ring⟩
  · have := h1 z h h'; have := hn 0 ⟨z, h⟩; have := hn 1 ⟨z, h'⟩
    push_cast at *; linarith
  · have := h2 z h h'; have := hn 1 ⟨z, h⟩; have := hn 2 ⟨z, h'⟩
    push_cast at *; linarith
  · have := h3 z h h'; have := hn 0 ⟨z, h⟩; have := hn 2 ⟨z, h'⟩
    push_cast at *; linarith

/-- A difference that is `n` turns at a point is not also `m` turns there. -/
theorem Turns.unique {U V : Opens Plane} {g : U → ℝ} {g' : V → ℝ} {n m : ℤ} {z : Plane}
    (hz : z ∈ U ⊓ V) (h : Turns g g' n) (h' : Turns g g' m) : n = m := by
  have : (360 * n : ℝ) = 360 * m := (h z hz.1 hz.2).symm.trans (h' z hz.1 hz.2)
  have : (n : ℝ) = m := by linarith
  exact_mod_cast this

/-- The claim `m1`. -/
theorem certificate :
    -- the three sectors cover the plane without 0
    (⨆ k, S k = ⊤) ∧
    -- any two of them meet in a sector of 30 degrees
    (S 0 ⊓ S 1 = sector 45 75 ∧ S 1 ⊓ S 2 = sector 165 195 ∧ S 0 ⊓ S 2 = sector 285 315) ∧
    -- no point lies in all three
    (∀ z, ¬∀ k, z ∈ S k) ∧
    -- on each of them there is a continuous angle function with values in its interval
    (∀ k, ∃ g, IsAngle (S k) g ∧ ∀ z, g z ∈ J k) ∧
    -- two continuous angle functions on `S k` differ by a constant whole number of turns, and
    -- each whole number occurs
    (∀ k g, IsAngle (S k) g → ∀ g' : S k → ℝ,
      IsAngle (S k) g' ↔ ∃ n : ℤ, ∀ z, g' z = g z + 360 * n) ∧
    -- for any three angle functions the differences are constant whole numbers, exactly one for
    -- each overlap, and `c₀₁ + c₁₂ - c₀₂ = -1`
    (∀ g : ∀ k, S k → ℝ, (∀ k, IsAngle (S k) (g k)) →
      (∃! c : ℤ, Turns (g 0) (g 1) c) ∧ (∃! c : ℤ, Turns (g 1) (g 2) c) ∧
      (∃! c : ℤ, Turns (g 0) (g 2) c) ∧
      ∀ c₀₁ c₁₂ c₀₂ : ℤ, Turns (g 0) (g 1) c₀₁ → Turns (g 1) (g 2) c₁₂ → Turns (g 0) (g 2) c₀₂ →
        c₀₁ + c₁₂ - c₀₂ = -1) ∧
    -- for the angle functions with values in the three intervals they are 0, 0, 1
    (∀ g : ∀ k, S k → ℝ, (∀ k, IsAngle (S k) (g k)) → (∀ k z, g k z ∈ J k) →
      Turns (g 0) (g 1) 0 ∧ Turns (g 1) (g 2) 0 ∧ Turns (g 0) (g 2) 1) ∧
    -- there is no continuous angle function on the plane without 0
    ¬∃ g : (⊤ : Opens Plane) → ℝ, IsAngle ⊤ g := by
  obtain ⟨p1, p2, p3⟩ := overlap_points
  refine ⟨cover, ⟨inter01, inter12, inter02⟩, no_triple, exists_angles, fun k g hg g' => ?_,
    fun g hg => ?_, fun g hg hJ => turns_of_mem hg hJ, ?_⟩
  · constructor
    · intro hg'
      obtain ⟨n, hn⟩ := angle_diff_const (S_preconnected k) hg hg'
      exact ⟨n, fun z => by rw [← hn z]; ring⟩
    · rintro ⟨n, hn⟩
      refine ⟨(hg.1.add continuous_const).congr fun z => (hn z).symm, fun z => ?_⟩
      exact (hg.2 z).trans
        ((polar_eq_polar_iff (norm_pos_iff.2 z.1.2)).2 ⟨-n, by rw [hn z]; push_cast; ring⟩)
  · obtain ⟨a, b, c, ha, hb, hc, h⟩ := invariant hg
    refine ⟨⟨a, ha, fun _ h => h.unique p1 ha⟩, ⟨b, hb, fun _ h => h.unique p2 hb⟩,
      ⟨c, hc, fun _ h => h.unique p3 hc⟩, fun a' b' c' ha' hb' hc' => ?_⟩
    rw [ha'.unique p1 ha, hb'.unique p2 hb, hc'.unique p3 hc, h]
  · rintro ⟨g, hg⟩
    obtain ⟨a, b, c, ha, hb, hc, h⟩ := invariant fun k => hg.res (le_top : S k ≤ ⊤)
    have z0 (j k) : Turns (fun z : S j => g ⟨z.1, trivial⟩) (fun z : S k => g ⟨z.1, trivial⟩) 0 :=
      fun z h h' => by simp
    have e1 := ha.unique p1 (z0 0 1)
    have e2 := hb.unique p2 (z0 1 2)
    have e3 := hc.unique p3 (z0 0 2)
    omega

end Arche.Developments.AroundTheLamp.Claim1

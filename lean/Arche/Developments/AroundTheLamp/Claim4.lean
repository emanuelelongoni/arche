import Arche.Lessons.LocalChoices.SharedClasses
import Arche.Lessons.Sheaves.Exact
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Instances.AddCircle.Defs

set_option autoImplicit false

namespace Arche.Developments.AroundTheLamp.Claim4

open TopologicalSpace Complex
open Arche.Lessons.Sheaves Arche.Lessons.LocalChoices.SharedClasses
open scoped Real

/-!
Certificate for the claim `m4` of `dev.top.sheaves.exact.around-the-lamp`, stated in the section
"The lamp once more". Angles are numbers of degrees. The group `H F U 1` is the first
cohomology group of the cover `U`, `Z1 F U` is the group of the cocycles `f_ij`, and `cls F U f` is
the class of `f`.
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

/-- An angle in an interval of at most one full turn is determined by the point. -/
theorem angle_unique {a b s t : ℝ} (hab : b - a ≤ 360) {z : Plane} (hs : z.1 = polar ‖z.1‖ s)
    (ht : z.1 = polar ‖z.1‖ t) (hs' : s ∈ Set.Ioo a b) (ht' : t ∈ Set.Ioo a b) : s = t := by
  obtain ⟨n, hn⟩ := angle_diff hs ht
  have h1 : (n : ℝ) < (1 : ℤ) := by push_cast; linarith [hs'.1, ht'.2]
  have h2 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hs'.2, ht'.1]
  have h1' : n < 1 := by exact_mod_cast h1
  have h2' : -1 < n := by exact_mod_cast h2
  obtain rfl : n = 0 := by omega
  push_cast at hn
  linarith

/-! ### Sections with whole numbers as values -/

/-- The sheaf of the functions to the whole numbers that are constant near each point. -/
noncomputable abbrev F : Presheaf Plane := constantSheaf Plane ℤ

/-- The constant section `n`. -/
def const (U : Opens Plane) (n : ℤ) : F.sec U := ⟨fun _ => n, IsLocallyConstant.const n⟩

/-- On an open set in one piece a section is one whole number. -/
theorem section_eq {U : Opens Plane} (hU : IsPreconnected (U : Set Plane)) (s : F.sec U)
    (x y : U) : s.1 x = s.1 y := by
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hU
  exact IsLocallyConstant.apply_eq_of_preconnectedSpace s.2 x y

/-- The sectors of the three friends. -/
def S : Fin 3 → Opens Plane := ![sector (-75) 75, sector 45 195, sector 165 315]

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

theorem overlap_points : pt 60 ∈ S 0 ⊓ S 1 ∧ pt 180 ∈ S 1 ⊓ S 2 ∧ pt 300 ∈ S 0 ⊓ S 2 := by
  rw [inter01, inter12, inter02]
  exact ⟨pt_mem ⟨by norm_num, by norm_num⟩, pt_mem ⟨by norm_num, by norm_num⟩,
    pt_mem ⟨by norm_num, by norm_num⟩⟩

/-! ### Cocycles for the three sectors -/

theorem S_preconnected (k : Fin 3) : IsPreconnected (S k : Set Plane) := by
  fin_cases k <;> exact sector_preconnected _ _

/-- The common part of any two of the sectors is in one piece. -/
theorem inter_preconnected (j k : Fin 3) : IsPreconnected ((S j ⊓ S k : Opens Plane) : Set Plane) := by
  have h01 : IsPreconnected ((S 0 ⊓ S 1 : Opens Plane) : Set Plane) :=
    inter01 ▸ sector_preconnected _ _
  have h12 : IsPreconnected ((S 1 ⊓ S 2 : Opens Plane) : Set Plane) :=
    inter12 ▸ sector_preconnected _ _
  have h02 : IsPreconnected ((S 0 ⊓ S 2 : Opens Plane) : Set Plane) :=
    inter02 ▸ sector_preconnected _ _
  have self (k : Fin 3) : IsPreconnected ((S k ⊓ S k : Opens Plane) : Set Plane) := by
    rw [inf_idem]; exact S_preconnected k
  fin_cases j <;> fin_cases k
  · exact self 0
  · exact h01
  · exact h02
  · exact inf_comm (S 0) (S 1) ▸ h01
  · exact self 1
  · exact h12
  · exact inf_comm (S 0) (S 2) ▸ h02
  · exact inf_comm (S 1) (S 2) ▸ h12
  · exact self 2

/-- A cocycle is known if one knows it for the pairs `01`, `12` and `02`. -/
theorem Z1_ext {f f' : Z1 F S} (h01 : f.1 0 1 = f'.1 0 1) (h12 : f.1 1 2 = f'.1 1 2)
    (h02 : f.1 0 2 = f'.1 0 2) : f = f' := by
  have back {i j : Fin 3} (h : f.1 i j = f'.1 i j) : f.1 j i = f'.1 j i := by
    have h1 := Z1.symm f.2 (i := i) (j := j) (V := S j ⊓ S i) (le_inf inf_le_right inf_le_left) le_rfl
    have h2 := Z1.symm f'.2 (i := i) (j := j) (V := S j ⊓ S i) (le_inf inf_le_right inf_le_left)
      le_rfl
    rw [F.res_self] at h1 h2
    rw [h1, h2, h]
  have self (i : Fin 3) : f.1 i i = f'.1 i i := by rw [Z1.self f.2, Z1.self f'.2]
  apply Subtype.ext
  funext i j
  fin_cases i <;> fin_cases j
  · exact self 0
  · exact h01
  · exact h02
  · exact back h01
  · exact self 1
  · exact h12
  · exact back h02
  · exact back h12
  · exact self 2

/-- The table of a triple: `f_ii = 0` and `f_ji = -f_ij`. -/
def table (a b c : ℤ) : Fin 3 → Fin 3 → ℤ := ![![0, a, c], ![-a, 0, b], ![-c, -b, 0]]

theorem table_rule (a b c : ℤ) (i j k : Fin 3) :
    table a b c i j + table a b c j k = table a b c i k ∨ ∀ l, l = i ∨ l = j ∨ l = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | (left; simp [table]; done) | (right; decide)

/-- Any three whole numbers are a cocycle, because no point lies in all three sectors. -/
noncomputable def triple (a b c : ℤ) : Z1 F S :=
  ⟨fun i j => const _ (table a b c i j), fun i j k => Subtype.ext (funext fun x => by
    change table a b c i j + table a b c j k = table a b c i k
    refine (table_rule a b c i j k).resolve_right fun h => no_triple x.1 fun l => ?_
    rcases h l with rfl | rfl | rfl
    exacts [x.2.1.1, x.2.1.2, x.2.2])⟩

/-- The number `c_01 + c_12 - c_02` of a cocycle, read off at three points of the overlaps. -/
noncomputable def number : Z1 F S →+ ℤ := AddMonoidHom.mk'
  (fun f => (f.1 0 1).1 ⟨pt 60, overlap_points.1⟩ + (f.1 1 2).1 ⟨pt 180, overlap_points.2.1⟩ -
    (f.1 0 2).1 ⟨pt 300, overlap_points.2.2⟩) fun f f' => by
    change (f.1 0 1).1 _ + (f'.1 0 1).1 _ + ((f.1 1 2).1 _ + (f'.1 1 2).1 _) -
      ((f.1 0 2).1 _ + (f'.1 0 2).1 _) = _
    ring

/-- It can be read off anywhere. -/
theorem number_eq (f : Z1 F S) (x : ↥(S 0 ⊓ S 1)) (y : ↥(S 1 ⊓ S 2)) (z : ↥(S 0 ⊓ S 2)) :
    number f = (f.1 0 1).1 x + (f.1 1 2).1 y - (f.1 0 2).1 z := by
  rw [section_eq (inter_preconnected 0 1) (f.1 0 1) x ⟨pt 60, overlap_points.1⟩,
    section_eq (inter_preconnected 1 2) (f.1 1 2) y ⟨pt 180, overlap_points.2.1⟩,
    section_eq (inter_preconnected 0 2) (f.1 0 2) z ⟨pt 300, overlap_points.2.2⟩]
  rfl

theorem number_triple (a b c : ℤ) : number (triple a b c) = a + b - c := rfl

theorem number_surjective : Function.Surjective number := fun n =>
  ⟨triple n 0 0, by rw [number_triple]; ring⟩

/-- A cocycle is a correction exactly if its number is `0`. -/
theorem cls_eq_zero (f : Z1 F S) : cls F S f = 0 ↔ number f = 0 := by
  rw [cls_eq_zero_iff]
  constructor
  · rintro ⟨g, hg⟩
    have val (i j) (x : ↥(S i ⊓ S j)) :
        (f.1 i j).1 x = (g j).1 ⟨x.1, x.2.2⟩ - (g i).1 ⟨x.1, x.2.1⟩ :=
      congrFun (congrArg Subtype.val (hg i j)) x
    rw [number_eq f ⟨pt 60, overlap_points.1⟩ ⟨pt 180, overlap_points.2.1⟩
      ⟨pt 300, overlap_points.2.2⟩, val, val, val,
      section_eq (S_preconnected 0) (g 0) ⟨pt 60, _⟩ ⟨pt 300, overlap_points.2.2.1⟩,
      section_eq (S_preconnected 1) (g 1) ⟨pt 60, _⟩ ⟨pt 180, overlap_points.2.1.1⟩,
      section_eq (S_preconnected 2) (g 2) ⟨pt 180, _⟩ ⟨pt 300, overlap_points.2.2.2⟩]
    ring
  · intro h
    let a := (f.1 0 1).1 ⟨pt 60, overlap_points.1⟩
    let b := (f.1 1 2).1 ⟨pt 180, overlap_points.2.1⟩
    let c := (f.1 0 2).1 ⟨pt 300, overlap_points.2.2⟩
    have h' : a + b - c = 0 := h
    -- take `s_0 = 0`, `s_1 = c_01` and `s_2 = c_02`
    let s : Fin 3 → ℤ := ![0, a, c]
    let f' : Z1 F S := ⟨fun i j => const _ (s j - s i), fun i j k => Subtype.ext (funext fun x => by
      change s j - s i + (s k - s j) = s k - s i
      ring)⟩
    have e : f = f' := by
      refine Z1_ext (Subtype.ext (funext fun x => ?_)) (Subtype.ext (funext fun x => ?_))
        (Subtype.ext (funext fun x => ?_))
      · refine (section_eq (inter_preconnected 0 1) _ x ⟨pt 60, overlap_points.1⟩).trans ?_
        change a = a - 0
        ring
      · refine (section_eq (inter_preconnected 1 2) _ x ⟨pt 180, overlap_points.2.1⟩).trans ?_
        change b = c - a
        omega
      · refine (section_eq (inter_preconnected 0 2) _ x ⟨pt 300, overlap_points.2.2⟩).trans ?_
        change c = c - 0
        ring
    exact ⟨fun i => const _ (s i), fun i j => by rw [e]; rfl⟩

/-- The isomorphism from the first cohomology group to the whole numbers. -/
noncomputable def iso : Arche.Lessons.Sheaves.H F S 1 ≃+ ℤ :=
  equivOf number number_surjective cls_eq_zero

theorem iso_cls (f : Z1 F S) : iso (cls F S f) = number f := equivOf_cls _ _ _ f

/-! ### Directions -/

/-- The group of directions: numbers of degrees up to whole turns. -/
abbrev Directions : Type := AddCircle (360 : ℝ)

theorem coe_eq_zero_iff {t : ℝ} : (t : Directions) = 0 ↔ ∃ n : ℤ, t = 360 * n := by
  rw [AddCircle.coe_eq_zero_iff]
  refine exists_congr fun n => ?_
  rw [zsmul_eq_mul, mul_comm]
  exact eq_comm

theorem coe_eq_coe_iff {s t : ℝ} : (s : Directions) = t ↔ ∃ n : ℤ, s - t = 360 * n := by
  rw [← coe_eq_zero_iff, AddCircle.coe_sub, sub_eq_zero]

/-- The sheaf of the continuous functions of numbers. -/
noncomputable abbrev G : Presheaf Plane := continuousSheaf Plane ℝ

/-- The sheaf of the continuous functions of directions. -/
noncomputable abbrev Dir : Presheaf Plane := continuousSheaf Plane Directions

/-- The map `ι`: `n` turns are `360 n` degrees. -/
noncomputable def turns : Hom F G where
  app _ := AddMonoidHom.mk' (fun n => ⟨fun x => 360 * (n.1 x : ℝ),
      continuous_const.mul (Int.isClosedEmbedding_coe_real.continuous.comp
        ((IsLocallyConstant.iff_continuous n.1).1 n.2))⟩)
    fun a b => Subtype.ext (funext fun x => by
      change 360 * ((a.1 x + b.1 x : ℤ) : ℝ) = 360 * (a.1 x : ℝ) + 360 * (b.1 x : ℝ)
      push_cast; ring)
  naturality _ _ := rfl

/-- The map `π`: a number has a direction. -/
noncomputable def direction : Hom G Dir where
  app _ := AddMonoidHom.mk' (fun g => ⟨fun x => (g.1 x : Directions),
      (AddCircle.continuous_mk' 360).comp g.2⟩) fun _ _ => rfl
  naturality _ _ := rfl

/-- The direction of the point `z`, seen from the lamp. -/
noncomputable def dir (z : ℂ) : Directions := ((arg z / (π / 180) : ℝ) : Directions)

/-- The point `r e^{it}` has the direction `t`. -/
theorem dir_polar {r : ℝ} (hr : 0 < r) (t : ℝ) : dir (polar r t) = (t : Directions) := by
  have h : polar r t = polar r (arg (polar r t) / (π / 180)) := by
    conv_rhs => rw [polar, div_mul_cancel₀ _ (div_ne_zero Real.pi_pos.ne' (by norm_num))]
    simpa only [norm_polar hr] using (norm_mul_exp_arg_mul_I (polar r t)).symm
  obtain ⟨n, hn⟩ := (polar_eq_polar_iff hr).1 h
  exact (coe_eq_coe_iff.2 ⟨n, by linarith⟩).symm

theorem polar_pow (r t : ℝ) (n : ℕ) : polar r t ^ n = polar (r ^ n) (n * t) := by
  rw [polar, polar, mul_pow, ← exp_natCast_mul]
  push_cast
  congr 2
  ring

/-- The direction of `z ^ n` is `n` times an angle of `z`. -/
theorem dir_pow {z : Plane} {t : ℝ} (h : z.1 = polar ‖z.1‖ t) (n : ℕ) :
    dir (z.1 ^ n) = ((n * t : ℝ) : Directions) := by
  rw [h, polar_pow]
  exact dir_polar (pow_pos (norm_pos_iff.2 z.2) n) _

/-- The interval of the `k`-th friend: `(-75, 75)`, `(45, 195)`, `(165, 315)`. -/
def J : Fin 3 → Set ℝ := ![Set.Ioo (-75) 75, Set.Ioo 45 195, Set.Ioo 165 315]

theorem exists_angles (k : Fin 3) : ∃ g, IsAngle (S k) g ∧ ∀ z, g z ∈ J k := by
  fin_cases k
  · exact exists_angle (by norm_num)
  · exact exists_angle (by norm_num)
  · exact exists_angle (by norm_num)

/-- The section `h(z) =` direction of `z ^ n` over the whole plane without `0`. -/
noncomputable def powDirection (n : ℕ) : Dir.sec ⊤ := ⟨fun z => dir (z.1.1 ^ n), by
  refine (continuousCondition Plane Directions).loc fun x _ => ?_
  obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (cover ▸ Opens.mem_top x : x ∈ ⨆ k, S k)
  obtain ⟨e, he, -⟩ := exists_angles k
  refine ⟨S k, hk, le_top, ?_⟩
  refine Continuous.congr (f := fun z => ((n * e z : ℝ) : Directions))
    ((AddCircle.continuous_mk' 360).comp (continuous_const.mul he.1)) fun z => ?_
  exact (dir_pow (he.2 z) n).symm⟩

/-- There are lifts over the three sectors: `n` times the angles. -/
theorem exists_lifts (n : ℕ) : ∃ g, Exact.Lifts direction S (powDirection n) g := by
  choose e he _ using exists_angles
  exact ⟨fun k => ⟨fun z => n * e k z, continuous_const.mul (he k).1⟩, fun k =>
    Subtype.ext (funext fun z => (dir_pow ((he k).2 z) n).symm)⟩

/-- The differences of lifts are a cocycle of whole turns. -/
theorem exists_compares {h : Dir.sec ⊤} {g : ∀ k, G.sec (S k)} (hg : Exact.Lifts direction S h g) :
    ∃! f : Z1 F S, Exact.Compares turns g f := by
  have val (k) (z : S k) : ((g k).1 z : Directions) = h.1 ⟨z.1, trivial⟩ :=
    congrFun (congrArg Subtype.val (hg k)) z
  have ex (i j) (x : ↥(S i ⊓ S j)) :
      ∃ n : ℤ, (g j).1 ⟨x.1, x.2.2⟩ - (g i).1 ⟨x.1, x.2.1⟩ = 360 * n :=
    coe_eq_coe_iff.1 ((val j ⟨x.1, x.2.2⟩).trans (val i ⟨x.1, x.2.1⟩).symm)
  choose n hn using ex
  have cn (i j) : IsLocallyConstant (n i j) := by
    refine (IsLocallyConstant.iff_continuous _).2
      (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_)
    have hc : Continuous fun x : ↥(S i ⊓ S j) =>
        ((g j).1 ⟨x.1, x.2.2⟩ - (g i).1 ⟨x.1, x.2.1⟩) / 360 :=
      ((Continuous.comp (g j).2 (continuous_subtypeVal.subtype_mk _)).sub
        (Continuous.comp (g i).2 (continuous_subtypeVal.subtype_mk _))).div_const _
    refine hc.congr fun x => ?_
    change _ = (n i j x : ℝ)
    rw [hn i j x]; ring
  refine ⟨⟨fun i j => ⟨n i j, cn i j⟩, fun i j k => Subtype.ext (funext fun x => ?_)⟩,
    fun i j => Subtype.ext (funext fun x => (hn i j x).symm), fun f' hf' => Subtype.ext
      (funext fun i => funext fun j => Subtype.ext (funext fun x => ?_))⟩
  · change n i j ⟨x.1, x.2.1⟩ + n j k ⟨x.1, x.2.1.2, x.2.2⟩ = n i k ⟨x.1, x.2.1.1, x.2.2⟩
    have h1 := hn i j ⟨x.1, x.2.1⟩
    have h2 := hn j k ⟨x.1, x.2.1.2, x.2.2⟩
    have h3 := hn i k ⟨x.1, x.2.1.1, x.2.2⟩
    have : ((n i j ⟨x.1, x.2.1⟩ + n j k ⟨x.1, x.2.1.2, x.2.2⟩ : ℤ) : ℝ) =
        n i k ⟨x.1, x.2.1.1, x.2.2⟩ := by
      push_cast; linarith
    exact_mod_cast this
  · have h1 : 360 * ((f'.1 i j).1 x : ℝ) = (g j).1 ⟨x.1, x.2.2⟩ - (g i).1 ⟨x.1, x.2.1⟩ :=
      congrFun (congrArg Subtype.val (hf' i j)) x
    have h2 : ((f'.1 i j).1 x : ℝ) = n i j x := by linarith [hn i j x]
    exact_mod_cast h2

/-- For any lifts of the direction of `z ^ n` the number of the differences is `-n`. -/
theorem number_pow (n : ℕ) {g : ∀ k, G.sec (S k)} (hg : Exact.Lifts direction S (powDirection n) g)
    {f : Z1 F S} (hf : Exact.Compares turns g f) : number f = -n := by
  choose e he hJ using exists_angles
  -- `g_k` is `n` times the angle in the `k`-th interval, plus a constant number of turns
  have ex (k) (z : S k) : ∃ m : ℤ, (g k).1 z - n * e k z = 360 * m :=
    coe_eq_coe_iff.1 ((congrFun (congrArg Subtype.val (hg k)) z).trans (dir_pow ((he k).2 z) n))
  choose m hm using ex
  have cm (k) : IsLocallyConstant (m k) := by
    refine (IsLocallyConstant.iff_continuous _).2
      (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_)
    have hc : Continuous fun z => ((g k).1 z - n * e k z) / 360 :=
      (Continuous.sub (g k).2 (continuous_const.mul (he k).1)).div_const _
    refine hc.congr fun x => ?_
    change _ = (m k x : ℝ)
    rw [hm k x]; ring
  have hm' (k) (x y : S k) : m k x = m k y := section_eq (S_preconnected k) ⟨m k, cm k⟩ x y
  have val (i j) (x : ↥(S i ⊓ S j)) :
      360 * ((f.1 i j).1 x : ℝ) = (g j).1 ⟨x.1, x.2.2⟩ - (g i).1 ⟨x.1, x.2.1⟩ :=
    congrFun (congrArg Subtype.val (hf i j)) x
  have at_pt (t : ℝ) : (pt t).1 = polar ‖(pt t).1‖ t := by
    change polar 1 t = polar ‖polar 1 t‖ t
    rw [norm_polar one_pos]
  have at_300 : (pt 300).1 = polar ‖(pt 300).1‖ (-60) :=
    (at_pt 300).trans ((polar_eq_polar_iff (norm_pos_iff.2 (pt 300).2)).2 ⟨1, by norm_num⟩)
  obtain ⟨p1, p2, p3⟩ := overlap_points
  have e1 : e 0 ⟨pt 60, p1.1⟩ = 60 := angle_unique (a := -75) (b := 75) (by norm_num)
    ((he 0).2 _) (at_pt 60) (hJ 0 _) ⟨by norm_num, by norm_num⟩
  have e2 : e 1 ⟨pt 60, p1.2⟩ = 60 := angle_unique (a := 45) (b := 195) (by norm_num)
    ((he 1).2 _) (at_pt 60) (hJ 1 _) ⟨by norm_num, by norm_num⟩
  have e3 : e 1 ⟨pt 180, p2.1⟩ = 180 := angle_unique (a := 45) (b := 195) (by norm_num)
    ((he 1).2 _) (at_pt 180) (hJ 1 _) ⟨by norm_num, by norm_num⟩
  have e4 : e 2 ⟨pt 180, p2.2⟩ = 180 := angle_unique (a := 165) (b := 315) (by norm_num)
    ((he 2).2 _) (at_pt 180) (hJ 2 _) ⟨by norm_num, by norm_num⟩
  have e5 : e 2 ⟨pt 300, p3.2⟩ = 300 := angle_unique (a := 165) (b := 315) (by norm_num)
    ((he 2).2 _) (at_pt 300) (hJ 2 _) ⟨by norm_num, by norm_num⟩
  have e6 : e 0 ⟨pt 300, p3.1⟩ = -60 := angle_unique (a := -75) (b := 75) (by norm_num)
    ((he 0).2 _) at_300 (hJ 0 _) ⟨by norm_num, by norm_num⟩
  have v1 := val 0 1 ⟨pt 60, p1⟩
  have v2 := val 1 2 ⟨pt 180, p2⟩
  have v3 := val 0 2 ⟨pt 300, p3⟩
  have a1 := hm 0 ⟨pt 60, p1.1⟩
  have a2 := hm 1 ⟨pt 60, p1.2⟩
  have a3 := hm 1 ⟨pt 180, p2.1⟩
  have a4 := hm 2 ⟨pt 180, p2.2⟩
  have a5 := hm 2 ⟨pt 300, p3.2⟩
  have a6 := hm 0 ⟨pt 300, p3.1⟩
  rw [e1, hm' 0 _ ⟨pt 300, p3.1⟩] at a1
  rw [e2, hm' 1 _ ⟨pt 180, p2.1⟩] at a2
  rw [e3] at a3
  rw [e4, hm' 2 _ ⟨pt 300, p3.2⟩] at a4
  rw [e5] at a5
  rw [e6] at a6
  rw [number_eq f ⟨pt 60, p1⟩ ⟨pt 180, p2⟩ ⟨pt 300, p3⟩]
  have : (((f.1 0 1).1 ⟨pt 60, p1⟩ + (f.1 1 2).1 ⟨pt 180, p2⟩ - (f.1 0 2).1 ⟨pt 300, p3⟩ : ℤ) : ℝ) =
      ((-n : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- The claim `m4`. -/
theorem certificate :
    -- the three sectors are an open cover
    (⨆ k, S k = ⊤) ∧
    -- a section over a sector, or over the common part of two of them, is one whole number
    ((∀ k (s : F.sec (S k)), ∃! n : ℤ, ∀ x, s.1 x = n) ∧
      ∀ j k (s : F.sec (S j ⊓ S k)), ∃! n : ℤ, ∀ x, s.1 x = n) ∧
    -- any three whole numbers are the values `c₀₁, c₁₂, c₀₂` of exactly one cocycle, and it is a
    -- correction exactly if `c₀₁ + c₁₂ = c₀₂`
    (∀ a b c : ℤ, ∃! f : Z1 F S,
      (∀ x, (f.1 0 1).1 x = a) ∧ (∀ x, (f.1 1 2).1 x = b) ∧ ∀ x, (f.1 0 2).1 x = c) ∧
    (∀ (a b c : ℤ) (f : Z1 F S),
      (∀ x, (f.1 0 1).1 x = a) → (∀ x, (f.1 1 2).1 x = b) → (∀ x, (f.1 0 2).1 x = c) →
      ((∃ s : ∀ i, F.sec (S i),
        ∀ i j, f.1 i j = F.res inf_le_right (s j) - F.res inf_le_left (s i)) ↔ a + b = c)) ∧
    -- `dir` is the direction, and `powDirection n` is the section `z ↦ dir (z ^ n)`
    ((∀ r > 0, ∀ t : ℝ, dir (polar r t) = (t : Directions)) ∧
      (∀ n z, (powDirection n).1 z = dir (z.1.1 ^ n)) ∧
      ∀ z, (powDirection 1).1 z = dir z.1.1) ∧
    -- `c ↦ c₀₁ + c₁₂ - c₀₂` gives an isomorphism of the first cohomology group onto the integers
    ∃ Φ : Arche.Lessons.Sheaves.H F S 1 ≃+ ℤ,
      (∀ (f : Z1 F S) x y z, Φ (cls F S f) = (f.1 0 1).1 x + (f.1 1 2).1 y - (f.1 0 2).1 z) ∧
      -- the direction of `z ^ n` has lifts over the sectors; the differences of any lifts are
      -- exactly one cocycle, and its class goes to `-n`
      (∀ n : ℕ, (∃ g, Exact.Lifts direction S (powDirection n) g) ∧
        ∀ g, Exact.Lifts direction S (powDirection n) g →
          (∃! f : Z1 F S, Exact.Compares turns g f) ∧
          ∀ f : Z1 F S, Exact.Compares turns g f → Φ (cls F S f) = -n) ∧
      -- so `-1` for the direction of `z`, and `-2` for the direction of `z ^ 2`
      (∀ g f, Exact.Lifts direction S (powDirection 1) g → Exact.Compares turns g f →
        Φ (cls F S f) = -1) ∧
      ∀ g f, Exact.Lifts direction S (powDirection 2) g → Exact.Compares turns g f →
        Φ (cls F S f) = -2 := by
  have one {U : Opens Plane} (hU : IsPreconnected (U : Set Plane)) (hp : ∃ z, z ∈ U)
      (s : F.sec U) : ∃! n : ℤ, ∀ x, s.1 x = n := by
    obtain ⟨z, hz⟩ := hp
    let p : U := ⟨z, hz⟩
    exact ⟨s.1 p, fun x => section_eq hU s x p, fun n hn => (hn p).symm⟩
  obtain ⟨p1, p2, p3⟩ := overlap_points
  refine ⟨cover, ⟨fun k s => ?_, fun j k s => ?_⟩, fun a b c => ?_, fun a b c f ha hb hc => ?_,
    ⟨fun r hr t => dir_polar hr t, fun n z => rfl, fun z => ?_⟩,
    iso, fun f x y z => (iso_cls f).trans (number_eq f x y z), fun n => ⟨exists_lifts n,
      fun g hg => ⟨exists_compares hg, fun f hf => (iso_cls f).trans (number_pow n hg hf)⟩⟩,
    fun g f hg hf => (iso_cls f).trans (number_pow 1 hg hf),
    fun g f hg hf => (iso_cls f).trans (number_pow 2 hg hf)⟩
  · refine one (S_preconnected k) ?_ s
    fin_cases k
    exacts [⟨_, p1.1⟩, ⟨_, p1.2⟩, ⟨_, p2.2⟩]
  · refine one (inter_preconnected j k) ?_ s
    fin_cases j <;> fin_cases k
    exacts [⟨_, p1.1, p1.1⟩, ⟨_, p1⟩, ⟨_, p3⟩, ⟨_, p1.2, p1.1⟩, ⟨_, p1.2, p1.2⟩, ⟨_, p2⟩,
      ⟨_, p3.2, p3.1⟩, ⟨_, p2.2, p2.1⟩, ⟨_, p2.2, p2.2⟩]
  · refine ⟨triple a b c, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun f ⟨h1, h2, h3⟩ => ?_⟩
    exact Z1_ext (Subtype.ext (funext h1)) (Subtype.ext (funext h2)) (Subtype.ext (funext h3))
  · rw [← cls_eq_zero_iff, cls_eq_zero, number_eq f ⟨_, p1⟩ ⟨_, p2⟩ ⟨_, p3⟩, ha, hb, hc, sub_eq_zero]
  · change dir (z.1.1 ^ 1) = _
    rw [pow_one]

end Arche.Developments.AroundTheLamp.Claim4

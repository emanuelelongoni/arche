import Arche.Lessons.LocalChoices.SharedClasses
import Arche.Lessons.Sheaves.Exact
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Instances.AddCircle.Defs

set_option autoImplicit false

namespace Arche.Developments.AroundTheLamp.Claim5

open TopologicalSpace Complex
open Arche.Lessons.Sheaves Arche.Lessons.LocalChoices.SharedClasses
open scoped Real

/-!
Certificate for the claim `m5` of `dev.top.sheaves.exact.around-the-lamp`, stated in the section
"Two friends are enough". Angles are numbers of degrees. The group `H F U 1` is the first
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

/-! ### The sectors of the two friends -/

/-- The sectors of the two friends. -/
def T : Fin 2 → Opens Plane := ![sector (-100) 100, sector 80 280]

/-- The overlap around the north. -/
def North : Opens Plane := sector 80 100

/-- The overlap around the south. -/
def South : Opens Plane := sector 260 280

theorem cover : ⨆ k, T k = ⊤ := by
  refine top_le_iff.1 fun z _ => Opens.mem_iSup.2 ?_
  obtain ⟨t, ⟨h1, h2⟩, hz⟩ := exists_polar (-90) z
  rcases lt_or_ge t 90 with h | h
  · exact ⟨0, mem_sector.2 ⟨t, ⟨by linarith, by linarith⟩, hz⟩⟩
  · exact ⟨1, mem_sector.2 ⟨t, ⟨by linarith, by linarith⟩, hz⟩⟩

/-- The common part of the two sectors consists of the two smaller ones. -/
theorem inter_eq : T 0 ⊓ T 1 = North ⊔ South := by
  ext z
  change z ∈ sector (-100) 100 ∧ z ∈ sector 80 280 ↔ z ∈ sector 80 100 ∨ z ∈ sector 260 280
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨t, ⟨h1, h2⟩, hz⟩ := mem_sector.1 h1
    rcases lt_or_ge t 100 with h | h
    · exact Or.inl (mem_sector.2 ⟨t, ⟨h1, h⟩, hz⟩)
    · obtain ⟨n, hn1, hn2⟩ := (mem_sector_iff hz).1 h0
      have a1 : (n : ℝ) < (1 : ℤ) := by push_cast; linarith
      have a2 : ((-2 : ℤ) : ℝ) < n := by push_cast; linarith
      have a1' : n < 1 := by exact_mod_cast a1
      have a2' : -2 < n := by exact_mod_cast a2
      obtain rfl | rfl : n = 0 ∨ n = -1 := by omega
      · push_cast at hn2; linarith
      · push_cast at hn1
        exact Or.inr (mem_sector.2 ⟨t, ⟨by linarith, h2⟩, hz⟩)
  · rintro (h | h)
    · obtain ⟨t, ⟨h1, h2⟩, hz⟩ := mem_sector.1 h
      exact ⟨mem_sector.2 ⟨t, ⟨by linarith, h2⟩, hz⟩, mem_sector.2 ⟨t, ⟨h1, by linarith⟩, hz⟩⟩
    · obtain ⟨t, ⟨h1, h2⟩, hz⟩ := mem_sector.1 h
      exact ⟨(mem_sector_iff hz).2 ⟨-1, by push_cast; linarith, by push_cast; linarith⟩,
        mem_sector.2 ⟨t, ⟨by linarith, h2⟩, hz⟩⟩

theorem disjoint_pieces : Disjoint North South := by
  rw [disjoint_iff_inf_le]
  rintro z ⟨h, h'⟩
  obtain ⟨t, ⟨h1, h2⟩, hz⟩ := mem_sector.1 h
  obtain ⟨n, hn1, hn2⟩ := (mem_sector_iff hz).1 h'
  have a1 : (n : ℝ) < (1 : ℤ) := by push_cast; linarith
  have a2 : ((0 : ℤ) : ℝ) < n := by push_cast; linarith
  have a1' : n < 1 := by exact_mod_cast a1
  have a2' : 0 < n := by exact_mod_cast a2
  omega

theorem north_le : North ≤ T 0 ⊓ T 1 := inter_eq ▸ le_sup_left
theorem south_le : South ≤ T 0 ⊓ T 1 := inter_eq ▸ le_sup_right

theorem north_mem : pt 90 ∈ North := pt_mem ⟨by norm_num, by norm_num⟩
theorem south_mem : pt 270 ∈ South := pt_mem ⟨by norm_num, by norm_num⟩

theorem T_preconnected (k : Fin 2) : IsPreconnected (T k : Set Plane) := by
  fin_cases k <;> exact sector_preconnected _ _

/-- With angles in the two intervals the difference is `0` in the north and one turn in the
south. -/
theorem differences {g₀ : T 0 → ℝ} {g₁ : T 1 → ℝ} (h₀ : IsAngle (T 0) g₀) (h₁ : IsAngle (T 1) g₁)
    (i₀ : ∀ z, g₀ z ∈ Set.Ioo (-100) 100) (i₁ : ∀ z, g₁ z ∈ Set.Ioo 80 280) (z : ↥(T 0 ⊓ T 1)) :
    (z.1 ∈ North → g₁ ⟨z.1, z.2.2⟩ - g₀ ⟨z.1, z.2.1⟩ = 360 * (0 : ℤ)) ∧
    (z.1 ∈ South → g₁ ⟨z.1, z.2.2⟩ - g₀ ⟨z.1, z.2.1⟩ = 360 * (1 : ℤ)) := by
  constructor
  · intro h
    obtain ⟨t, ⟨h1, h2⟩, hz⟩ := mem_sector.1 h
    rw [angle_unique (by norm_num) (h₀.2 _) hz (i₀ _) ⟨by linarith, h2⟩,
      angle_unique (by norm_num) (h₁.2 _) hz (i₁ _) ⟨h1, by linarith⟩]
    simp
  · intro h
    obtain ⟨t, ⟨h1, h2⟩, hz⟩ := mem_sector.1 h
    have hz' : z.1.1 = polar ‖z.1.1‖ (t - 360) :=
      hz.trans ((polar_eq_polar_iff (norm_pos_iff.2 z.1.2)).2 ⟨1, by push_cast; ring⟩)
    rw [angle_unique (by norm_num) (h₀.2 _) hz' (i₀ _) ⟨by linarith, by linarith⟩,
      angle_unique (by norm_num) (h₁.2 _) hz (i₁ _) ⟨by linarith, h2⟩]
    push_cast; ring

/-! ### Cocycles for the two sectors -/

/-- The section `s` over the overlap has the value `a` in the north and `b` in the south. -/
def Values (s : F.sec (T 0 ⊓ T 1)) (a b : ℤ) : Prop :=
  (∀ x (h : x ∈ North), s.1 ⟨x, north_le h⟩ = a) ∧ ∀ x (h : x ∈ South), s.1 ⟨x, south_le h⟩ = b

theorem values_self (s : F.sec (T 0 ⊓ T 1)) :
    Values s (s.1 ⟨pt 90, north_le north_mem⟩) (s.1 ⟨pt 270, south_le south_mem⟩) :=
  ⟨fun x h => section_eq (sector_preconnected _ _) (F.res north_le s) ⟨x, h⟩ ⟨_, north_mem⟩,
    fun x h => section_eq (sector_preconnected _ _) (F.res south_le s) ⟨x, h⟩ ⟨_, south_mem⟩⟩

theorem Values.unique {s : F.sec (T 0 ⊓ T 1)} {a b a' b' : ℤ} (h : Values s a b)
    (h' : Values s a' b') : a = a' ∧ b = b' :=
  ⟨(h.1 _ north_mem).symm.trans (h'.1 _ north_mem), (h.2 _ south_mem).symm.trans (h'.2 _ south_mem)⟩

theorem Values.ext {s s' : F.sec (T 0 ⊓ T 1)} {a b : ℤ} (h : Values s a b)
    (h' : Values s' a b) : s = s' := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : x.1 ∈ North ⊔ South := inter_eq ▸ x.2
  rcases hx with hx | hx
  · exact (h.1 _ hx).trans (h'.1 _ hx).symm
  · exact (h.2 _ hx).trans (h'.2 _ hx).symm

/-- A cocycle for two sets is known if one knows it for the pair `01`. -/
theorem Z1_ext {f f' : Z1 F T} (h01 : f.1 0 1 = f'.1 0 1) : f = f' := by
  have back : f.1 1 0 = f'.1 1 0 := by
    have h1 := Z1.symm f.2 (i := 0) (j := 1) (V := T 1 ⊓ T 0) (le_inf inf_le_right inf_le_left) le_rfl
    have h2 := Z1.symm f'.2 (i := 0) (j := 1) (V := T 1 ⊓ T 0) (le_inf inf_le_right inf_le_left)
      le_rfl
    rw [F.res_self] at h1 h2
    rw [h1, h2, h01]
  have self (i : Fin 2) : f.1 i i = f'.1 i i := by rw [Z1.self f.2, Z1.self f'.2]
  apply Subtype.ext
  funext i j
  fin_cases i <;> fin_cases j
  · exact self 0
  · exact h01
  · exact back
  · exact self 1

open Classical in
/-- The function that is `a` in the north and `b` elsewhere. -/
noncomputable def step (a b : ℤ) (z : Plane) : ℤ := if z ∈ North then a else b

theorem step_north {a b : ℤ} {z : Plane} (h : z ∈ North) : step a b z = a := by
  classical exact ite_eq_left h

theorem step_south {a b : ℤ} {z : Plane} (h : z ∈ South) : step a b z = b := by
  classical exact ite_eq_right fun h' => (disjoint_pieces.le_bot ⟨h', h⟩ : z ∈ (⊥ : Opens Plane))

theorem step_locallyConstant (a b : ℤ) :
    IsLocallyConstant fun z : ↥(T 0 ⊓ T 1) => step a b z.1 := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  have hx : x.1 ∈ North ⊔ South := inter_eq ▸ x.2
  rcases hx with hx | hx
  · exact ⟨_, North.2.preimage continuous_subtypeVal, hx, fun y hy =>
      (step_north hy).trans (step_north hx).symm⟩
  · exact ⟨_, South.2.preimage continuous_subtypeVal, hx, fun y hy =>
      (step_south hy).trans (step_south hx).symm⟩

/-- Two functions, defined on all points, whose differences give the cocycle `(a, b)`. -/
noncomputable def base (a b : ℤ) : Fin 2 → Plane → ℤ := ![fun _ => 0, step a b]

theorem base_good (a b : ℤ) (i j : Fin 2) :
    IsLocallyConstant fun z : ↥(T i ⊓ T j) => base a b j z.1 - base a b i z.1 := by
  have h := step_locallyConstant a b
  have h' : IsLocallyConstant fun z : ↥(T 1 ⊓ T 0) => step a b z.1 :=
    IsLocallyConstant.comp_continuous (g := fun z : ↥(T 0 ⊓ T 1) => step a b z.1)
      (f := fun z : ↥(T 1 ⊓ T 0) => ⟨z.1, z.2.2, z.2.1⟩) h (continuous_subtypeVal.subtype_mk _)
  have self (i : Fin 2) : IsLocallyConstant fun z : ↥(T i ⊓ T i) =>
      base a b i z.1 - base a b i z.1 :=
    (congrArg IsLocallyConstant (funext fun z => (sub_self _).symm)).mp (IsLocallyConstant.const 0)
  fin_cases i <;> fin_cases j
  · exact self 0
  · simpa [base] using h
  · exact (congrArg IsLocallyConstant (funext fun z => (zero_sub _).symm)).mp h'.neg
  · exact self 1

/-- The cocycle with the values `(a, b)`. -/
noncomputable def pair (a b : ℤ) : Z1 F T :=
  ⟨fun i j => ⟨fun z => base a b j z.1 - base a b i z.1, base_good a b i j⟩,
    fun i j k => Subtype.ext (funext fun x => by
      change base a b j x.1 - base a b i x.1 + (base a b k x.1 - base a b j x.1) =
        base a b k x.1 - base a b i x.1
      ring)⟩

theorem values_pair (a b : ℤ) : Values ((pair a b).1 0 1) a b :=
  ⟨fun x h => by change step a b x - 0 = a; rw [step_north h, sub_zero],
    fun x h => by change step a b x - 0 = b; rw [step_south h, sub_zero]⟩

/-- `(a, b)` is a difference of sections over the two sectors exactly if `a = b`. -/
theorem difference_iff {s : F.sec (T 0 ⊓ T 1)} {a b : ℤ} (h : Values s a b) :
    (∃ (s₀ : F.sec (T 0)) (s₁ : F.sec (T 1)),
      s = F.res inf_le_right s₁ - F.res inf_le_left s₀) ↔ a = b := by
  constructor
  · rintro ⟨s₀, s₁, rfl⟩
    have v (x : ↥(T 0 ⊓ T 1)) :
        (F.res inf_le_right s₁ - F.res inf_le_left s₀ : F.sec (T 0 ⊓ T 1)).1 x =
          s₁.1 ⟨x.1, x.2.2⟩ - s₀.1 ⟨x.1, x.2.1⟩ := rfl
    rw [← h.1 _ north_mem, ← h.2 _ south_mem, v, v,
      section_eq (T_preconnected 0) s₀ _ ⟨pt 90, (north_le north_mem).1⟩,
      section_eq (T_preconnected 1) s₁ _ ⟨pt 90, (north_le north_mem).2⟩,
      section_eq (T_preconnected 0) s₀ ⟨pt 270, _⟩ ⟨pt 90, (north_le north_mem).1⟩,
      section_eq (T_preconnected 1) s₁ ⟨pt 270, _⟩ ⟨pt 90, (north_le north_mem).2⟩]
  · rintro rfl
    exact ⟨const _ 0, const _ a, h.ext ⟨fun _ _ => sub_zero a, fun _ _ => sub_zero a⟩⟩

/-- The number `a - b` of a cocycle. -/
noncomputable def number : Z1 F T →+ ℤ := AddMonoidHom.mk'
  (fun f => (f.1 0 1).1 ⟨pt 90, north_le north_mem⟩ - (f.1 0 1).1 ⟨pt 270, south_le south_mem⟩)
  fun f f' => by
    change (f.1 0 1).1 _ + (f'.1 0 1).1 _ - ((f.1 0 1).1 _ + (f'.1 0 1).1 _) = _
    ring

theorem number_eq {f : Z1 F T} {a b : ℤ} (h : Values (f.1 0 1) a b) : number f = a - b := by
  obtain ⟨rfl, rfl⟩ := h.unique (values_self _)
  rfl

theorem cls_eq_zero (f : Z1 F T) : cls F T f = 0 ↔ number f = 0 := by
  rw [cls_eq_zero_iff, number_eq (values_self _), sub_eq_zero, ← difference_iff (values_self _)]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g 0, g 1, hg 0 1⟩
  · rintro ⟨s₀, s₁, h⟩
    let g : ∀ i, F.sec (T i) := Fin.cons s₀ (Fin.cons s₁ fun i => i.elim0)
    let f' : Z1 F T := ⟨fun i j => F.res inf_le_right (g j) - F.res inf_le_left (g i),
      fun i j k => by simp only [map_sub, F.res_res]; abel⟩
    have e : f = f' := Z1_ext h
    exact ⟨g, fun i j => by rw [e]⟩

/-- The isomorphism from the first cohomology group to the whole numbers. -/
noncomputable def iso : Arche.Lessons.Sheaves.H F T 1 ≃+ ℤ :=
  equivOf number (fun n => ⟨pair n 0, by rw [number_eq (values_pair _ _), sub_zero]⟩) cls_eq_zero

theorem iso_cls (f : Z1 F T) : iso (cls F T f) = number f := equivOf_cls _ _ _ f

/-- The claim `m5`. -/
theorem certificate :
    -- the two sectors are an open cover, and their common part consists of two disjoint sectors
    (⨆ k, T k = ⊤) ∧ (T 0 ⊓ T 1 = North ⊔ South ∧ Disjoint North South) ∧
    -- there are angle functions with values in the two intervals
    ((∃ g, IsAngle (T 0) g ∧ ∀ z, g z ∈ Set.Ioo (-100) 100) ∧
      ∃ g, IsAngle (T 1) g ∧ ∀ z, g z ∈ Set.Ioo 80 280) ∧
    -- their difference is 0 turns in the north and 1 turn in the south
    (∀ g₀ g₁, IsAngle (T 0) g₀ → IsAngle (T 1) g₁ → (∀ z, g₀ z ∈ Set.Ioo (-100) 100) →
      (∀ z, g₁ z ∈ Set.Ioo 80 280) → ∀ z : ↥(T 0 ⊓ T 1),
      (z.1 ∈ North → g₁ ⟨z.1, z.2.2⟩ - g₀ ⟨z.1, z.2.1⟩ = 360 * (0 : ℤ)) ∧
      (z.1 ∈ South → g₁ ⟨z.1, z.2.2⟩ - g₀ ⟨z.1, z.2.1⟩ = 360 * (1 : ℤ))) ∧
    -- a section over the common part is a pair `(a, b)`, and each pair is the value of exactly one
    -- cocycle
    (∀ s : F.sec (T 0 ⊓ T 1), ∃! p : ℤ × ℤ, Values s p.1 p.2) ∧
    (∀ a b : ℤ, ∃! f : Z1 F T, Values (f.1 0 1) a b) ∧
    -- `(a, b)` is a difference `s₁ - s₀` of sections over the two sectors exactly if `a = b`
    (∀ (s : F.sec (T 0 ⊓ T 1)) (a b : ℤ), Values s a b →
      ((∃ (s₀ : F.sec (T 0)) (s₁ : F.sec (T 1)),
        s = F.res inf_le_right s₁ - F.res inf_le_left s₀) ↔ a = b)) ∧
    -- `(a, b) ↦ a - b` gives an isomorphism of the first cohomology group onto the integers, and the
    -- pair `(0, 1)` goes to `-1`
    ∃ Φ : Arche.Lessons.Sheaves.H F T 1 ≃+ ℤ,
      (∀ (f : Z1 F T) (a b : ℤ), Values (f.1 0 1) a b → Φ (cls F T f) = a - b) ∧
      ∀ f : Z1 F T, Values (f.1 0 1) 0 1 → Φ (cls F T f) = -1 := by
  refine ⟨cover, ⟨inter_eq, disjoint_pieces⟩, ⟨exists_angle (by norm_num),
    exists_angle (by norm_num)⟩, fun g₀ g₁ h₀ h₁ i₀ i₁ z => differences h₀ h₁ i₀ i₁ z,
    fun s => ⟨(_, _), values_self s, fun p hp => ?_⟩,
    fun a b => ⟨pair a b, values_pair a b, fun f hf => Z1_ext (hf.ext (values_pair a b))⟩,
    fun s a b h => difference_iff h, iso, fun f a b h => (iso_cls f).trans (number_eq h),
    fun f h => (iso_cls f).trans (number_eq h)⟩
  obtain ⟨h1, h2⟩ := hp.unique (values_self s)
  exact Prod.ext h1 h2

end Arche.Developments.AroundTheLamp.Claim5

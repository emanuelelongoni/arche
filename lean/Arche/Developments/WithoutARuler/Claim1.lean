import Arche.Lessons.First.G1Affine.Thales

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.geo.affine.thales.without-a-ruler`, stated in the opening and
in the section "Pull the picture upwards".

The real plane is `ℝ × ℝ`, the ground is the set of the points `(x, 0)`, and an invertible affine map
is Mathlib's `≃ᵃ[ℝ]`, with the linear part `f.linear`.
-/

namespace Arche.Developments.WithoutARuler.Claim1

open Lessons.First.G1Affine.Thales (IsLine IsRatio)

/-- A stick from `(0, 0)` to `(0, h)` and a tree from `(a, 0)` to `(a, k)`. The rays have the direction
`r`, which is not that of the ground. The ray through the top of the stick meets the ground in
`(2, 0)`, and the ray through the top of the tree meets it in `(a + 9, 0)`: the shadows are 2 and 9. -/
def Scene (h a k : ℝ) (r : ℝ × ℝ) : Prop :=
  r.2 ≠ 0 ∧ (∃ c : ℝ, (0, h) + c • r = (2, 0)) ∧ ∃ c : ℝ, (a, k) + c • r = (a + 9, 0)

/-- The map `(x, y) ↦ (x, 2y)`, which is linear with an inverse. -/
noncomputable def stretch : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) two_ne_zero)).toAffineEquiv

theorem stretch_apply (x y : ℝ) : stretch (x, y) = (x, 2 * y) := rfl

theorem stretch_linear (x y : ℝ) : stretch.linear (x, y) = (x, 2 * y) := rfl

/-- The heights are as 9 to 2 in every scene. -/
theorem Scene.height {h a k : ℝ} {r : ℝ × ℝ} (H : Scene h a k r) : k = 9 / 2 * h := by
  obtain ⟨-, ⟨c, hc⟩, ⟨d, hd⟩⟩ := H
  obtain ⟨x, y⟩ := r
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at hc hd
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨h3, h4⟩ := hd
  -- `c x = 2`, `c y = -h`, `d x = 9`, `d y = -k`
  have hx : x ≠ 0 := by
    rintro rfl
    norm_num at h1
  have h5 : 2 * d = 9 * c := mul_right_cancel₀ hx (by linarith)
  linear_combination h4 - 9 / 2 * h2 - y / 2 * h5

theorem Scene.stretched {h a k : ℝ} {r : ℝ × ℝ} (H : Scene h a k r) :
    Scene (2 * h) a (2 * k) (stretch.linear r) := by
  obtain ⟨h0, ⟨c, hc⟩, ⟨d, hd⟩⟩ := H
  obtain ⟨x, y⟩ := r
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at hc hd
  rw [stretch_linear]
  refine ⟨mul_ne_zero two_ne_zero h0, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨hc.1, by linear_combination 2 * hc.2⟩
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    exact ⟨hd.1, by linear_combination 2 * hd.2⟩

theorem scene (h a : ℝ) (hh : 0 < h) : Scene h a (9 / 2 * h) (2, -h) := by
  refine ⟨neg_ne_zero.2 hh.ne', ⟨1, ?_⟩, ⟨9 / 2, ?_⟩⟩
  · simp
  · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    constructor <;> ring

section
variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]

/-- If `u` is not a multiple of `g`, some linear bijection fixes `g` and sends `u` to `2u`. -/
theorem exists_double {g u : V} (hu : u ∉ Submodule.span ℝ {g}) :
    ∃ e : V ≃ₗ[ℝ] V, e g = g ∧ e u = (2 : ℝ) • u := by
  obtain ⟨f, hf, h1⟩ := LinearMap.exists_extend_of_notMem (0 : Submodule.span ℝ {g} →ₗ[ℝ] ℝ) hu 1
  have hg : f g = 0 := congrArg (fun q => q ⟨g, Submodule.mem_span_singleton_self g⟩) hf
  -- `v ↦ v + f(v) u`, with the inverse `v ↦ v - f(v)/2 u`
  let a : V →ₗ[ℝ] V := LinearMap.id + f.smulRight u
  let b : V →ₗ[ℝ] V := LinearMap.id - ((1 / 2 : ℝ) • f).smulRight u
  have ha : ∀ v, a v = v + f v • u := fun _ => rfl
  have hb : ∀ v, b v = v - ((1 / 2 : ℝ) * f v) • u := fun _ => rfl
  refine ⟨LinearEquiv.ofLinearMap a b ?_ ?_, ?_, ?_⟩
  · ext v
    rw [LinearMap.comp_apply, LinearMap.id_apply, ha, hb, map_sub, map_smul, h1, smul_eq_mul]
    module
  · ext v
    rw [LinearMap.comp_apply, LinearMap.id_apply, ha, hb, map_add, map_smul, h1, smul_eq_mul]
    module
  · change a g = g
    rw [ha, hg, zero_smul, add_zero]
  · change a u = _
    rw [ha, h1]
    module

/-- A bijective linear map is the linear part of an invertible affine map. -/
theorem exists_affine (e : V ≃ₗ[ℝ] V) : ∃ f : X ≃ᵃ[ℝ] X, f.linear = e := by
  obtain ⟨P⟩ : Nonempty X := inferInstance
  refine ⟨((AffineEquiv.vaddConst ℝ P).symm.trans e.toAffineEquiv).trans
    (AffineEquiv.vaddConst ℝ P), ?_⟩
  ext v
  rfl

variable (X) in
theorem no_length (g : V) (φ : V → ℝ)
    (hφ : ∀ (t : ℝ) (u : V), t ≠ 0 → u ≠ 0 → φ (t • u) = |t| * φ u)
    (hk : ∀ f : X ≃ᵃ[ℝ] X, f.linear g = g → ∀ u : V, u ≠ 0 → φ (f.linear u) = φ u) (u : V)
    (hu : u ∉ Submodule.span ℝ {g}) : φ u = 0 := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu (Submodule.zero_mem _)
  obtain ⟨e, h1, h2⟩ := exists_double hu
  obtain ⟨f, rfl⟩ := exists_affine (X := X) e
  -- the same number for `u` and for `2u`
  have h3 := hk f h1 u hu0
  rw [h2, hφ 2 u two_ne_zero hu0, abs_two] at h3
  linarith

end

/-- The claim `m1`. -/
theorem certificate :
    -- the map `(x, y) ↦ (x, 2y)`; it keeps the ground and sends upright shifts `u` to `2u`
    (∀ x y : ℝ, stretch (x, y) = (x, 2 * y)) ∧
    (∀ x : ℝ, stretch (x, 0) = (x, 0)) ∧
    (∀ x : ℝ, stretch.linear (x, 0) = (x, 0)) ∧
    (∀ y : ℝ, stretch.linear (0, y) = (2 : ℝ) • (0, y)) ∧
    -- it sends parallel lines to parallel lines
    (∀ l l' : AffineSubspace ℝ (ℝ × ℝ), IsLine l → IsLine l' → l.direction = l'.direction →
      IsLine (l.map stretch.toAffineMap) ∧ IsLine (l'.map stretch.toAffineMap) ∧
      (l.map stretch.toAffineMap).direction = (l'.map stretch.toAffineMap).direction) ∧
    -- and keeps ratios
    (∀ (v w : ℝ × ℝ) (t : ℝ), IsRatio w v t → IsRatio (stretch.linear w) (stretch.linear v) t) ∧
    -- for every height `h` of the stick there is a scene with the shadows 2 and 9
    (∀ h a : ℝ, 0 < h → Scene h a (9 / 2 * h) (2, -h)) ∧
    -- in every scene `k = 9/2 h`, and the stretched picture is a scene with another height
    (∀ (h a k : ℝ) (r : ℝ × ℝ), 0 < h → Scene h a k r →
      k = 9 / 2 * h ∧ Scene (2 * h) a (2 * k) (stretch.linear r) ∧ 2 * k = 9 / 2 * (2 * h) ∧
      2 * k ≠ k) ∧
    -- no number for the length relative to `g` is kept by the affine maps that fix `g`
    (∀ (V X : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (g : V) (φ : V → ℝ),
      (∀ (t : ℝ) (u : V), t ≠ 0 → u ≠ 0 → φ (t • u) = |t| * φ u) →
      (∀ f : X ≃ᵃ[ℝ] X, f.linear g = g → ∀ u : V, u ≠ 0 → φ (f.linear u) = φ u) →
      ∀ u : V, u ∉ Submodule.span ℝ {g} → φ u = 0) := by
  have hl : ∀ l : AffineSubspace ℝ (ℝ × ℝ), IsLine l → IsLine (l.map stretch.toAffineMap) := by
    intro l h
    refine ⟨h.1.image _, ?_⟩
    rw [AffineSubspace.map_direction]
    exact (LinearEquiv.finrank_map_eq stretch.linear l.direction).trans h.2
  refine ⟨stretch_apply, fun x => ?_, fun x => ?_, fun y => ?_, fun l l' h h' e => ⟨hl l h, hl l' h', ?_⟩,
    fun v w t h => ⟨?_, ?_⟩, scene, fun h a k r hh H => ⟨H.height, H.stretched, ?_, ?_⟩,
    fun V X _ _ _ g φ h1 h2 => no_length X g φ h1 h2⟩
  · rw [stretch_apply, mul_zero]
  · rw [stretch_linear, mul_zero]
  · rw [stretch_linear, Prod.smul_mk, smul_zero, smul_eq_mul]
  · rw [AffineSubspace.map_direction, AffineSubspace.map_direction, e]
  · exact fun h0 => h.1 (stretch.linear.map_eq_zero_iff.1 h0)
  · rw [h.2, map_smul]
  · rw [H.height]
    ring
  · have := H.height
    intro h0
    linarith

end Arche.Developments.WithoutARuler.Claim1

import Mathlib

set_option autoImplicit false

namespace Arche.Drills.Items.AffineMapPage

/-!
Certificates for the drills of `library/drills/geo.affine.map.yaml`.

The real plane is `ℝ × ℝ`, or `Fin 2 → ℝ` where a drill speaks of matrices. Points and shifts are both
given by their coordinates.
-/

open Matrix

/-! ### Definitions -/

/-- `L` is a linear part of `f`: the shift `v` becomes `L v`, wherever it begins. -/
def HasLinearPart {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V → W) (L : V →ₗ[ℝ] W) : Prop := ∀ P v, f (P + v) = f P + L v

/-- `f` is affine, in the words of the drills. -/
def IsAffine {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V → W) : Prop := ∃ L : V →ₗ[ℝ] W, HasLinearPart f L

/-- `s` is a straight line: all points `p + t d`, for a point `p` and a shift `d` other than `0`. -/
def IsLine {V : Type*} [AddCommGroup V] [Module ℝ V] (s : Set V) : Prop :=
  ∃ p d : V, d ≠ 0 ∧ s = {q | ∃ t : ℝ, q = p + t • d}

/-! ### What happens to a shift -/

/-- Drill `geo.affine.map/which-are-affine`. The first and the third map are affine, the second and the
fourth are not. The first is a linear map followed by the shift `(-1, 3)`, the third is linear. In the
second the shift `(1, 0)` becomes `(y, 0)`. In the fourth it becomes `(1, 0)` if it begins at `x ≥ 0`, and
`(-1, 0)` if it begins at `x ≤ -1`. -/
theorem which_are_affine :
    (IsAffine (fun p : ℝ × ℝ => (p.1 + 2 * p.2 - 1, (3 : ℝ))) ∧
      ¬ IsAffine (fun p : ℝ × ℝ => (p.1 * p.2, p.2)) ∧
      IsAffine (fun p : ℝ × ℝ => (p.1, p.1)) ∧
      ¬ IsAffine (fun p : ℝ × ℝ => (|p.1|, p.2))) ∧
    (∃ L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, ∀ x y : ℝ, (x + 2 * y - 1, (3 : ℝ)) = L (x, y) + (-1, 3)) ∧
    (∃ L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, ∀ x y : ℝ, (x, x) = L (x, y)) ∧
    (∀ x y : ℝ, (((x + 1) * y, y) : ℝ × ℝ) - (x * y, y) = (y, 0)) ∧
    (∀ x y : ℝ, 0 ≤ x → ((|x + 1|, y) : ℝ × ℝ) - (|x|, y) = (1, 0)) ∧
    (∀ x y : ℝ, x ≤ -1 → ((|x + 1|, y) : ℝ × ℝ) - (|x|, y) = (-1, 0)) := by
  let L₁ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • LinearMap.snd ℝ ℝ ℝ).prod 0
  let L₃ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)
  refine ⟨⟨⟨L₁, fun P v => ?_⟩, ?_, ⟨L₃, fun P v => ?_⟩, ?_⟩, ⟨L₁, fun x y => ?_⟩,
    ⟨L₃, fun x y => ?_⟩, fun x y => ?_, fun x y hx => ?_, fun x y hx => ?_⟩
  · ext <;> simp [L₁]
    ring
  · rintro ⟨L, hL⟩
    have h0 := congrArg Prod.fst (hL (0, 0) (1, 0))
    have h1 := congrArg Prod.fst (hL (0, 1) (1, 0))
    simp at h0 h1
    linarith
  · simp [L₃]
  · rintro ⟨L, hL⟩
    have h0 := congrArg Prod.fst (hL (0, 0) (1, 0))
    have h1 := congrArg Prod.fst (hL (-1, 0) (1, 0))
    simp at h0 h1
    linarith
  · ext <;> simp [L₁]
    ring
  · simp [L₃]
  · ext <;> simp
    ring
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith)]
    ext <;> simp
  · rw [abs_of_nonpos (by linarith : x ≤ 0), abs_of_nonpos (by linarith)]
    ext <;> simp

/-- Drill `geo.affine.map/from-three-images`. Every affine map with the three given values sends `(3, 3)` to
`(6, 12)`. Its linear part sends `(1, 0)` to `(2, 1)` and `(0, 1)` to `(-1, 5)`. There is such a map. -/
theorem from_three_images :
    (∀ f : ℝ × ℝ → ℝ × ℝ, IsAffine f → f (1, 1) = (4, 0) → f (2, 1) = (6, 1) → f (1, 2) = (3, 5) →
      f (3, 3) = (6, 12)) ∧
    (∀ (f : ℝ × ℝ → ℝ × ℝ) (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ), HasLinearPart f L →
      f (1, 1) = (4, 0) → f (2, 1) = (6, 1) → f (1, 2) = (3, 5) →
      L (1, 0) = (2, 1) ∧ L (0, 1) = (-1, 5)) ∧
    ∃ f : ℝ × ℝ → ℝ × ℝ, IsAffine f ∧ f (1, 1) = (4, 0) ∧ f (2, 1) = (6, 1) ∧ f (1, 2) = (3, 5) := by
  have key : ∀ (f : ℝ × ℝ → ℝ × ℝ) (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ), HasLinearPart f L →
      f (1, 1) = (4, 0) → f (2, 1) = (6, 1) → f (1, 2) = (3, 5) →
      L (1, 0) = (2, 1) ∧ L (0, 1) = (-1, 5) := by
    intro f L hL h1 h2 h3
    have a := hL (1, 1) (1, 0)
    have b := hL (1, 1) (0, 1)
    rw [show ((1, 1) : ℝ × ℝ) + (1, 0) = (2, 1) by ext <;> norm_num, h1, h2] at a
    rw [show ((1, 1) : ℝ × ℝ) + (0, 1) = (1, 2) by ext <;> norm_num, h1, h3] at b
    constructor
    · rw [← sub_eq_iff_eq_add'.2 a]; ext <;> norm_num
    · rw [← sub_eq_iff_eq_add'.2 b]; ext <;> norm_num
  refine ⟨?_, key, ?_⟩
  · rintro f ⟨L, hL⟩ h1 h2 h3
    obtain ⟨a, b⟩ := key f L hL h1 h2 h3
    have h := hL (1, 1) ((2 : ℝ) • (1, 0) + (2 : ℝ) • (0, 1))
    rw [map_add, map_smul, map_smul, a, b, h1,
      show ((1, 1) : ℝ × ℝ) + ((2 : ℝ) • (1, 0) + (2 : ℝ) • (0, 1)) = (3, 3) by
        ext <;> norm_num] at h
    rw [h]
    ext <;> norm_num
  · let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
      ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).prod
        (LinearMap.fst ℝ ℝ ℝ + (5 : ℝ) • LinearMap.snd ℝ ℝ ℝ)
    refine ⟨fun p => (3, -6) + L p, ⟨L, fun P v => ?_⟩, ?_, ?_, ?_⟩
    · simp only [map_add, add_assoc]
    all_goals ext <;> norm_num [L]

/-- The function `f` whose graph is a straight line has the form `x ↦ m x + c`. -/
theorem eq_of_isLine_graph {f : ℝ → ℝ} (h : IsLine {q : ℝ × ℝ | q.2 = f q.1}) :
    ∃ m c : ℝ, ∀ x, f x = m * x + c := by
  obtain ⟨p, d, hd, hs⟩ := h
  have mem (x : ℝ) : ∃ t : ℝ, (x, f x) = p + t • d := by
    have : (x, f x) ∈ {q : ℝ × ℝ | q.2 = f q.1} := rfl
    rwa [hs] at this
  have hd1 : d.1 ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := mem (p.1 + 1)
    have := congrArg Prod.fst ht
    simp [h0] at this
  refine ⟨d.2 / d.1, p.2 - d.2 / d.1 * p.1, fun x => ?_⟩
  obtain ⟨t, ht⟩ := mem x
  have h1 := congrArg Prod.fst ht
  have h2 := congrArg Prod.snd ht
  simp at h1 h2
  rw [h2, h1]
  field_simp
  ring

/-- Drill `geo.affine.map/straight-graph`. No: the graph of `3x + 2` is a straight line, and
`f (0 + 0) = 2`, `f 0 + f 0 = 4`; if `x` grows by `v`, its value grows by `3v`. If the graph of `f` is a
straight line, then `f` is affine, and it respects sums exactly when the line goes through `(0, 0)`. -/
theorem straight_graph :
    (¬ ∀ f : ℝ → ℝ, IsLine {q : ℝ × ℝ | q.2 = f q.1} → ∀ x y, f (x + y) = f x + f y) ∧
    (∃ f : ℝ → ℝ, (∀ x, f x = 3 * x + 2) ∧ IsLine {q : ℝ × ℝ | q.2 = f q.1} ∧
      f (0 + 0) = 2 ∧ f 0 + f 0 = 4 ∧ ∀ x v, f (x + v) = f x + 3 * v) ∧
    ∀ f : ℝ → ℝ, IsLine {q : ℝ × ℝ | q.2 = f q.1} →
      IsAffine f ∧
      ((∀ x y, f (x + y) = f x + f y) ↔ ((0, 0) : ℝ × ℝ) ∈ {q : ℝ × ℝ | q.2 = f q.1}) := by
  have ex : IsLine {q : ℝ × ℝ | q.2 = (fun x : ℝ => 3 * x + 2) q.1} := by
    refine ⟨(0, 2), (1, 3), by simp, ?_⟩
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨x, by ext <;> simp; ring⟩
    · rintro ⟨t, ht⟩
      simp at ht
      rw [ht.1, ht.2]
      ring
  refine ⟨fun h => ?_, ⟨_, fun _ => rfl, ex, by norm_num, by norm_num,
    fun x v => by ring⟩, fun f hf => ?_⟩
  · have := h (fun x => 3 * x + 2) ex 0 0
    norm_num at this
  obtain ⟨m, c, hm⟩ := eq_of_isLine_graph hf
  refine ⟨⟨m • LinearMap.id, fun P v => ?_⟩, ?_⟩
  · simp [hm]
    ring
  · simp only [Set.mem_ofPred_eq, hm]
    constructor
    · intro h
      have := h 0 0
      simp at this
      simp [this]
    · intro h x y
      simp at h
      rw [← h]
      ring

/-! ### First the linear part -/

/-- The half turn about `C`. -/
def halfTurn (C P : ℝ × ℝ) : ℝ × ℝ := C - (P - C)

/-- Drill `geo.affine.map/two-half-turns`. The half turn about `(1, 0)` and then the one about `(4, 2)` are
together the shift by `(6, 4)` and by no other vector. The point `(1, 0)` stays in the first and goes to
`(7, 4)` in the second. For any centres `C` and `D` the shift is `2 (D - C)`. -/
theorem two_half_turns :
    (∀ w : ℝ × ℝ, (∀ P, halfTurn (4, 2) (halfTurn (1, 0) P) = P + w) ↔ w = (6, 4)) ∧
    halfTurn (1, 0) (1, 0) = (1, 0) ∧ halfTurn (4, 2) (1, 0) = (7, 4) ∧
    ∀ C D P : ℝ × ℝ, halfTurn D (halfTurn C P) = P + (2 : ℝ) • (D - C) := by
  have gen : ∀ C D P : ℝ × ℝ, halfTurn D (halfTurn C P) = P + (2 : ℝ) • (D - C) := by
    intro C D P
    simp only [halfTurn, two_smul]
    abel
  refine ⟨fun w => ?_, ?_, ?_, gen⟩
  · have e : (2 : ℝ) • (((4, 2) : ℝ × ℝ) - (1, 0)) = (6, 4) := by ext <;> norm_num
    simp only [gen, e, add_right_inj]
    exact ⟨fun h => (h 0).symm, fun h _ => h.symm⟩
  all_goals ext <;> norm_num [halfTurn]

/-- Every affine map of the plane with the linear part `L` leaves exactly one point where it is. -/
def SurelyOne (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) : Prop :=
  ∀ f : ℝ × ℝ → ℝ × ℝ, HasLinearPart f L → ∃! P, f P = P

/-- The quarter turn `(x, y) ↦ (-y, x)`. -/
def quarterTurn : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (-LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)

/-- The map `(x, y) ↦ (2x, 3y)`. -/
def twoThree : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ).prod ((3 : ℝ) • LinearMap.snd ℝ ℝ ℝ)

/-- The map `(x, y) ↦ (2x, y)`. -/
def twoOne : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := ((2 : ℝ) • LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)

/-- The map `(x, y) ↦ (x + y, y)`. -/
def shear : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)

/-- The point `O + v` stays exactly when `v - L v = f O - O`. -/
theorem stays_iff {f : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ} (hf : HasLinearPart f L)
    (O v : ℝ × ℝ) : f (O + v) = O + v ↔ v - L v = f O - O := by
  rw [hf O v, sub_eq_sub_iff_add_eq_add, add_comm v O, eq_comm]

/-- If `v ↦ v - L v` can be inverted, exactly one point stays. -/
theorem surelyOne_of_bijective {L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ}
    (h : Function.Bijective fun v => v - L v) : SurelyOne L := by
  intro f hf
  obtain ⟨v, hv, hu⟩ := h.existsUnique (f 0 - 0)
  refine ⟨v, ?_, fun P hP => hu P ?_⟩
  · simpa using (stays_iff hf 0 v).2 hv
  · exact (stays_iff hf 0 P).1 (by simpa using hP)

/-- Drill `geo.affine.map/who-has-a-fixed-point`. One can be sure of exactly one fixed point for the
quarter turn and for `(2x, 3y)`, and not for `(2x, y)` and `(x + y, y)`. The point `O + v` stays exactly
when `v - L v = f O - O`, and this has exactly one solution `v`, whatever the right side is, if
`v ↦ v - L v` can be inverted; then exactly one point stays. In the first two cases `v - L v` is
`(x + y, y - x)` and `(-x, -2y)`, and both can be inverted. The last two leave the shifts `(0, 1)` and
`(1, 0)` unchanged, and an `L` that leaves a shift other than `0` unchanged never allows exactly one
fixed point. The third followed by a shift `c ≠ 0` along the `y`-axis, and `(x + y, y + 1)`, leave no
point where it is. -/
theorem who_has_a_fixed_point :
    (SurelyOne quarterTurn ∧ SurelyOne twoThree ∧ ¬ SurelyOne twoOne ∧ ¬ SurelyOne shear) ∧
    (∀ x y : ℝ, quarterTurn (x, y) = (-y, x) ∧ twoThree (x, y) = (2 * x, 3 * y) ∧
      twoOne (x, y) = (2 * x, y) ∧ shear (x, y) = (x + y, y)) ∧
    (∀ (f : ℝ × ℝ → ℝ × ℝ) (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ), HasLinearPart f L →
      ∀ O v, f (O + v) = O + v ↔ v - L v = f O - O) ∧
    (∀ L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, (Function.Bijective fun v => v - L v) →
      (∀ w, ∃! v, v - L v = w) ∧ SurelyOne L) ∧
    (∀ x y : ℝ, (x, y) - quarterTurn (x, y) = (x + y, y - x) ∧
      (x, y) - twoThree (x, y) = (-x, -2 * y)) ∧
    ((Function.Bijective fun v => v - quarterTurn v) ∧
      Function.Bijective fun v => v - twoThree v) ∧
    (twoOne (0, 1) = (0, 1) ∧ shear (1, 0) = (1, 0)) ∧
    (∀ (f : ℝ × ℝ → ℝ × ℝ) (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ), HasLinearPart f L →
      (∃ u, u ≠ 0 ∧ L u = u) → ¬ ∃! P, f P = P) ∧
    (∀ c : ℝ, c ≠ 0 → HasLinearPart (fun P => twoOne P + (0, c)) twoOne ∧
      ∀ P, twoOne P + (0, c) ≠ P) ∧
    HasLinearPart (fun p : ℝ × ℝ => (p.1 + p.2, p.2 + 1)) shear ∧
      ∀ p : ℝ × ℝ, (p.1 + p.2, p.2 + 1) ≠ p := by
  have q (x y : ℝ) : (x, y) - quarterTurn (x, y) = (x + y, y - x) := by
    ext <;> simp [quarterTurn]
  have t (x y : ℝ) : (x, y) - twoThree (x, y) = (-x, -2 * y) := by
    ext <;> simp [twoThree] <;> ring
  have bq : Function.Bijective fun v => v - quarterTurn v := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun w => ((w.1 - w.2) / 2, (w.1 + w.2) / 2), ?_, ?_⟩
    · rintro ⟨x, y⟩
      simp only [q]
      ext <;> simp only <;> ring
    · rintro ⟨x, y⟩
      simp only [q]
      ext <;> simp only <;> ring
  have bt : Function.Bijective fun v => v - twoThree v := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun w => (-w.1, -w.2 / 2), ?_, ?_⟩
    · rintro ⟨x, y⟩
      simp only [t]
      ext <;> simp only <;> ring
    · rintro ⟨x, y⟩
      simp only [t]
      ext <;> simp only <;> ring
  have never : ∀ (f : ℝ × ℝ → ℝ × ℝ) (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ), HasLinearPart f L →
      (∃ u, u ≠ 0 ∧ L u = u) → ¬ ∃! P, f P = P := by
    rintro f L hf ⟨u, hu, hLu⟩ ⟨P, hP, huniq⟩
    have := huniq (P + u) (by simp only at hP ⊢; rw [hf, hP, hLu])
    exact hu (by simpa using this)
  have h3 : twoOne (0, 1) = (0, 1) := by simp [twoOne]
  have h4 : shear (1, 0) = (1, 0) := by simp [shear]
  refine ⟨⟨surelyOne_of_bijective bq, surelyOne_of_bijective bt,
    fun h => never _ _ (fun P v => map_add twoOne P v) ⟨_, by simp, h3⟩
      (h _ fun P v => map_add twoOne P v),
    fun h => never _ _ (fun P v => map_add shear P v) ⟨_, by simp, h4⟩
      (h _ fun P v => map_add shear P v)⟩,
    fun x y => ⟨rfl, rfl, rfl, rfl⟩, fun f L hf => stays_iff hf,
    fun L h => ⟨h.existsUnique, surelyOne_of_bijective h⟩, fun x y => ⟨q x y, t x y⟩, ⟨bq, bt⟩,
    ⟨h3, h4⟩, never, fun c hc => ⟨fun P v => ?_, fun P h => ?_⟩, fun P v => ?_, fun P h => ?_⟩
  · simp only [map_add]
    abel
  · have := congrArg Prod.snd h
    simp [twoOne] at this
    exact hc this
  · ext <;> simp [shear] <;> ring
  · have := congrArg Prod.snd h
    simp at this

/-- One round of the frog: from `x` halfway to `0`, and from there halfway to `9`. -/
noncomputable def round (x : ℝ) : ℝ := midpoint ℝ (midpoint ℝ x 0) 9

/-- One round is `x ↦ x / 4 + 9 / 2`. -/
theorem round_eq (x : ℝ) : round x = 1 / 4 * x + 9 / 2 := by
  simp only [round, midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
  ring

/-- Drill `geo.affine.map/zigzag`. One round leads back to the same number exactly from `6`. Two frogs at
the distance `8` are `2` apart after one round. One round is `x ↦ (x / 2 + 9) / 2 = x / 4 + 9 / 2`, all
differences become a quarter, and from every start the numbers after `n` rounds tend to `6`. -/
theorem zigzag :
    (∀ x, round x = x ↔ x = 6) ∧ (∀ x y, |x - y| = 8 → |round x - round y| = 2) ∧
    (∀ x, round x = 1 / 2 * (1 / 2 * x + 9) ∧ round x = 1 / 4 * x + 9 / 2) ∧
    (∀ x y, round x - round y = 1 / 4 * (x - y)) ∧
    ∀ x, Filter.Tendsto (fun n : ℕ => round^[n] x) Filter.atTop (nhds 6) := by
  have diff (x y : ℝ) : round x - round y = 1 / 4 * (x - y) := by
    rw [round_eq, round_eq]
    ring
  refine ⟨fun x => ?_, fun x y h => ?_, fun x => ⟨?_, round_eq x⟩, diff, fun x => ?_⟩
  · rw [round_eq]
    constructor <;> intro h <;> linarith
  · rw [diff, abs_mul, h]
    norm_num
  · rw [round_eq]
    ring
  · have it (n : ℕ) : round^[n] x = (1 / 4 : ℝ) ^ n * (x - 6) + 6 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, round_eq]
        ring
    simp only [it]
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    simpa using (this.mul_const (x - 6)).add_const 6

/-! ### How much is enough -/

/-- The map of the drill `twice-the-same`. -/
def double (p : ℝ × ℝ) : ℝ × ℝ := (2 * p.1 + 3, 2 * p.2 + 1)

/-- The matrix that belongs to it. -/
def M : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 3; 0, 2, 1; 0, 0, 1]

/-- Drill `geo.affine.map/twice-the-same`. The map twice is `(a x + b, a y + c)` for `a = 4`, `b = 9`, `c = 3`
and for no other numbers. The matrix `M` sends the column `(x, y, 1)` to `(2x + 3, 2y + 1, 1)`, and `M²` has
the rows `4, 0, 9` and `0, 4, 3` and `0, 0, 1`. -/
theorem twice_the_same :
    (∀ a b c : ℝ, (∀ x y, double (double (x, y)) = (a * x + b, a * y + c)) ↔
      a = 4 ∧ b = 9 ∧ c = 3) ∧
    (∀ x y : ℝ, M *ᵥ ![x, y, 1] = ![2 * x + 3, 2 * y + 1, 1]) ∧
    M ^ 2 = !![4, 0, 9; 0, 4, 3; 0, 0, 1] := by
  refine ⟨fun a b c => ⟨fun h => ?_, ?_⟩, fun x y => ?_, ?_⟩
  · have h0 := h 0 0
    have h1 := h 1 0
    simp only [double, Prod.mk.injEq] at h0 h1
    refine ⟨?_, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1]
  · rintro ⟨rfl, rfl, rfl⟩ x y
    ext <;> simp only [double] <;> ring
  · ext i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, pow_two, Matrix.mul_apply, Fin.sum_univ_three]

/-- The only straight line in the real line is the whole of it. -/
theorem isLine_real_iff (s : Set ℝ) : IsLine s ↔ s = Set.univ := by
  constructor
  · rintro ⟨p, d, hd, rfl⟩
    refine Set.eq_univ_of_forall fun q => ⟨(q - p) / d, ?_⟩
    simp only [smul_eq_mul]
    field_simp
    ring
  · rintro rfl
    exact ⟨0, 1, one_ne_zero, (Set.eq_univ_of_forall fun q => by exact ⟨q, by simp⟩).symm⟩

/-- Drill `geo.affine.map/lines-on-a-line`. No: `x ↦ x³` is a bijection of the real line that carries every
line to a line, and it is not affine. The only line in the real line is the whole of it. The shift `1` from
`0` becomes `1`, and from `1` it becomes `7`. -/
theorem lines_on_a_line :
    (¬ ∀ f : ℝ → ℝ, Function.Bijective f → (∀ s, IsLine s → IsLine (f '' s)) → IsAffine f) ∧
    (Function.Bijective (fun x : ℝ => x ^ 3) ∧
      (∀ s, IsLine s → IsLine ((fun x : ℝ => x ^ 3) '' s)) ∧ ¬ IsAffine (fun x : ℝ => x ^ 3)) ∧
    (∀ s : Set ℝ, IsLine s ↔ s = Set.univ) ∧
    ((0 : ℝ) + 1) ^ 3 - 0 ^ 3 = 1 ∧ ((1 : ℝ) + 1) ^ 3 - 1 ^ 3 = 7 := by
  have bij : Function.Bijective (fun x : ℝ => x ^ 3) := by
    have hodd : Odd 3 := by decide
    have hbot : Filter.Tendsto (fun x : ℝ => x ^ 3) Filter.atBot Filter.atBot :=
      Filter.tendsto_atBot.2 fun c => by
        filter_upwards [Filter.eventually_le_atBot (min c (-1))] with x hx
        have h1 : x ≤ c := hx.trans (min_le_left _ _)
        have h2 : x ≤ -1 := hx.trans (min_le_right _ _)
        nlinarith [mul_nonneg (by linarith : 0 ≤ -x - 1) (by linarith : 0 ≤ -x),
          mul_nonneg (mul_nonneg (by linarith : 0 ≤ -x - 1) (by linarith : 0 ≤ -x + 1))
            (by linarith : 0 ≤ -x)]
    exact ⟨hodd.strictMono_pow.injective, (continuous_pow 3).surjective
      (Filter.tendsto_pow_atTop (by norm_num)) hbot⟩
  have lines : ∀ s, IsLine s → IsLine ((fun x : ℝ => x ^ 3) '' s) := by
    intro s hs
    rw [isLine_real_iff] at hs ⊢
    rw [hs, Set.image_univ, bij.surjective.range_eq]
  have naff : ¬ IsAffine (fun x : ℝ => x ^ 3) := by
    rintro ⟨L, hL⟩
    have h0 := hL 0 1
    have h1 := hL 1 1
    norm_num at h0 h1
    linarith
  exact ⟨fun h => naff (h _ bij lines), ⟨bij, lines, naff⟩, isLine_real_iff, by norm_num, by norm_num⟩

/-- The points at which `x ↦ A x + b` and `x ↦ A' x + b'` agree. -/
def agree (A A' : Matrix (Fin 2) (Fin 2) ℝ) (b b' : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {P | A *ᵥ P + b = A' *ᵥ P + b'}

/-- `s` is the set of the points at which two different maps `x ↦ A x + b` of the plane agree. -/
def CanBe (s : Set (Fin 2 → ℝ)) : Prop :=
  ∃ (A A' : Matrix (Fin 2) (Fin 2) ℝ) (b b' : Fin 2 → ℝ),
    (fun x => A *ᵥ x + b) ≠ (fun x => A' *ᵥ x + b') ∧ s = agree A A' b b'

/-- The points of agreement are the solutions of `(A - A') x = b' - b`. -/
theorem mem_agree_iff (A A' : Matrix (Fin 2) (Fin 2) ℝ) (b b' P : Fin 2 → ℝ) :
    P ∈ agree A A' b b' ↔ (A - A') *ᵥ P = b' - b := by
  rw [agree, Set.mem_ofPred_eq, sub_mulVec, sub_eq_sub_iff_add_eq_add, add_comm b']

/-- If two points agree, so does every point of the line through them. -/
theorem line_agrees {A A' : Matrix (Fin 2) (Fin 2) ℝ} {b b' P Q : Fin 2 → ℝ}
    (hP : P ∈ agree A A' b b') (hQ : Q ∈ agree A A' b b') (t : ℝ) :
    P + t • (Q - P) ∈ agree A A' b b' := by
  rw [mem_agree_iff] at *
  rw [mulVec_add, mulVec_smul, mulVec_sub, hP, hQ, sub_self, smul_zero, add_zero]

/-- If three points agree that are not on one line, the maps are equal. -/
theorem eq_of_three {A A' : Matrix (Fin 2) (Fin 2) ℝ} {b b' P Q R : Fin 2 → ℝ}
    (hP : P ∈ agree A A' b b') (hQ : Q ∈ agree A A' b b') (hR : R ∈ agree A A' b b')
    (h : ¬ ∃ s, IsLine s ∧ P ∈ s ∧ Q ∈ s ∧ R ∈ s) :
    (fun x => A *ᵥ x + b) = (fun x => A' *ᵥ x + b') := by
  have hPQ : Q - P ≠ 0 := by
    intro h0
    have hQP : Q = P := sub_eq_zero.1 h0
    apply h
    by_cases hRP : R - P = 0
    · exact ⟨_, ⟨P, ![1, 0], fun h => by simpa using congrFun h 0, rfl⟩, ⟨0, by simp⟩,
        ⟨0, by simp [hQP]⟩, ⟨0, by simp [sub_eq_zero.1 hRP]⟩⟩
    · exact ⟨_, ⟨P, R - P, hRP, rfl⟩, ⟨0, by simp⟩, ⟨0, by simp [hQP]⟩, ⟨1, by simp⟩⟩
  -- the determinant of the two shifts is not zero
  have hdet : (Q - P) 0 * (R - P) 1 - (Q - P) 1 * (R - P) 0 ≠ 0 := by
    intro h0
    apply h
    refine ⟨_, ⟨P, Q - P, hPQ, rfl⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, ?_⟩
    by_cases hx : (Q - P) 0 = 0
    · have hy : (Q - P) 1 ≠ 0 := fun hy => hPQ (by ext i; fin_cases i <;> simpa)
      have hR0 : (R - P) 0 = 0 := by
        rw [hx, zero_mul, zero_sub, neg_eq_zero] at h0
        exact (mul_eq_zero.1 h0).resolve_left hy
      refine ⟨(R - P) 1 / (Q - P) 1, ?_⟩
      rw [← sub_eq_iff_eq_add']
      ext i
      fin_cases i
      · change (R - P) 0 = (R - P) 1 / (Q - P) 1 * (Q - P) 0
        rw [hR0, hx, mul_zero]
      · change (R - P) 1 = (R - P) 1 / (Q - P) 1 * (Q - P) 1
        field_simp
    · refine ⟨(R - P) 0 / (Q - P) 0, ?_⟩
      rw [← sub_eq_iff_eq_add']
      ext i
      fin_cases i
      · change (R - P) 0 = (R - P) 0 / (Q - P) 0 * (Q - P) 0
        field_simp
      · change (R - P) 1 = (R - P) 0 / (Q - P) 0 * (Q - P) 1
        field_simp
        linarith
  rw [mem_agree_iff] at hP hQ hR
  have kQ : (A - A') *ᵥ (Q - P) = 0 := by rw [mulVec_sub, hP, hQ, sub_self]
  have kR : (A - A') *ᵥ (R - P) = 0 := by rw [mulVec_sub, hP, hR, sub_self]
  have hA : A - A' = 0 := by
    ext i j
    have q := congrFun kQ i
    have r := congrFun kR i
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at q r
    refine (mul_eq_zero.1 (?_ : (A - A') i j *
      ((Q - P) 0 * (R - P) 1 - (Q - P) 1 * (R - P) 0) = 0)).resolve_right hdet
    fin_cases j
    · change (A - A') i 0 * _ = 0
      linear_combination (R - P) 1 * q - (Q - P) 1 * r
    · change (A - A') i 1 * _ = 0
      linear_combination (Q - P) 0 * r - (R - P) 0 * q
  have hb : b' = b := by
    rw [hA, zero_mulVec] at hP
    exact sub_eq_zero.1 hP.symm
  rw [sub_eq_zero.1 hA, hb]

/-- Drill `geo.affine.map/where-they-agree`. The set can be empty, one point or a line, and it can not be
exactly two points. It is always one of the first three. The points are the solutions of
`(A - A') x = b' - b`. If two points agree, so does the midpoint and every point of the line through them. If
three points agree that are not on one line, the maps are equal. The map `(x + 1, y)` agrees with `(x, y)`
nowhere, `(2x, 2y)` only at `(0, 0)`, and `(x, 2y)` on the line `y = 0`. -/
theorem where_they_agree :
    (CanBe ∅ ∧ (∃ P, CanBe {P}) ∧ (¬ ∃ P Q, P ≠ Q ∧ CanBe {P, Q}) ∧ ∃ s, IsLine s ∧ CanBe s) ∧
    (∀ s, CanBe s → s = ∅ ∨ (∃ P, s = {P}) ∨ IsLine s) ∧
    (∀ (A A' : Matrix (Fin 2) (Fin 2) ℝ) (b b' : Fin 2 → ℝ),
      agree A A' b b' = {x | (A - A') *ᵥ x = b' - b} ∧
      (∀ P ∈ agree A A' b b', ∀ Q ∈ agree A A' b b',
        midpoint ℝ P Q ∈ agree A A' b b' ∧ ∀ t : ℝ, P + t • (Q - P) ∈ agree A A' b b') ∧
      ∀ P ∈ agree A A' b b', ∀ Q ∈ agree A A' b b', ∀ R ∈ agree A A' b b',
        (¬ ∃ s, IsLine s ∧ P ∈ s ∧ Q ∈ s ∧ R ∈ s) →
          (fun x => A *ᵥ x + b) = (fun x => A' *ᵥ x + b')) ∧
    (∀ x y : ℝ, (!![1, 0; 0, 1] *ᵥ ![x, y] + ![1, 0] = ![x + 1, y]) ∧
      (!![2, 0; 0, 2] *ᵥ ![x, y] + 0 = ![2 * x, 2 * y]) ∧
      (!![1, 0; 0, 2] *ᵥ ![x, y] + 0 = ![x, 2 * y]) ∧ 1 *ᵥ ![x, y] + 0 = ![x, y]) ∧
    agree !![1, 0; 0, 1] 1 ![1, 0] 0 = ∅ ∧ agree !![2, 0; 0, 2] 1 0 0 = {0} ∧
    agree !![1, 0; 0, 2] 1 0 0 = {P | P 1 = 0} ∧ IsLine {P : Fin 2 → ℝ | P 1 = 0} := by
  have mid {A A' : Matrix (Fin 2) (Fin 2) ℝ} {b b' P Q : Fin 2 → ℝ}
      (hP : P ∈ agree A A' b b') (hQ : Q ∈ agree A A' b b') : midpoint ℝ P Q ∈ agree A A' b b' := by
    have := line_agrees hP hQ (1 / 2)
    convert this using 1
    ext i
    simp [midpoint_eq_smul_add]
    ring
  have cls : ∀ s, CanBe s → s = ∅ ∨ (∃ P, s = {P}) ∨ IsLine s := by
    rintro s ⟨A, A', b, b', hne, rfl⟩
    rcases Set.eq_empty_or_nonempty (agree A A' b b') with h | ⟨P, hP⟩
    · exact Or.inl h
    refine Or.inr ?_
    by_cases h : ∃ Q ∈ agree A A' b b', Q ≠ P
    · obtain ⟨Q, hQ, hQP⟩ := h
      refine Or.inr ⟨P, Q - P, sub_ne_zero.2 hQP, ?_⟩
      ext R
      constructor
      · intro hR
        by_contra hoff
        refine hne (eq_of_three hP hQ hR ?_)
        rintro ⟨_, ⟨p, d, hd, rfl⟩, ⟨a, ha⟩, ⟨c, hc⟩, ⟨e, he⟩⟩
        have hca : c - a ≠ 0 := by
          intro h0
          exact hQP (by rw [ha, hc, sub_eq_zero.1 h0])
        refine hoff ⟨(e - a) / (c - a), ?_⟩
        rw [ha, hc, he]
        ext i
        simp
        field_simp
        ring
      · rintro ⟨t, rfl⟩
        exact line_agrees hP hQ t
    · push Not at h
      exact Or.inl ⟨P, Set.eq_singleton_iff_unique_mem.2 ⟨hP, h⟩⟩
  refine ⟨⟨?_, ⟨0, ?_⟩, ?_, {q | ∃ t : ℝ, q = 0 + t • ![0, 1]}, ⟨0, ![0, 1], ?_, rfl⟩, ?_⟩, cls,
    fun A A' b b' => ⟨Set.ext (mem_agree_iff A A' b b'), fun P hP Q hQ => ⟨mid hP hQ,
      line_agrees hP hQ⟩, fun P hP Q hQ R hR => eq_of_three hP hQ hR⟩, fun x y => ?_, ?_, ?_, ?_,
    ![0, 0], ![1, 0], fun h => by simpa using congrFun h 0, ?_⟩
  · refine ⟨0, 0, 0, ![1, 0], fun h => ?_, ?_⟩
    · simpa using congrFun (congrFun h 0) 0
    · refine (Set.eq_empty_of_forall_notMem fun P hP => ?_).symm
      simpa using congrFun ((mem_agree_iff _ _ _ _ _).1 hP) 0
  · refine ⟨1, 0, 0, 0, fun h => ?_, ?_⟩
    · simpa using congrFun (congrFun h ![1, 0]) 0
    · ext P
      rw [mem_agree_iff]
      simp
  · rintro ⟨P, Q, hPQ, A, A', b, b', -, hs⟩
    have hP : P ∈ agree A A' b b' := hs ▸ Set.mem_insert P {Q}
    have hQ : Q ∈ agree A A' b b' := hs ▸ Set.mem_insert_of_mem P rfl
    have hm := mid hP hQ
    rw [← hs] at hm
    rcases hm with h | h
    · exact hPQ ((midpoint_eq_left_iff ℝ).1 h)
    · exact hPQ ((midpoint_eq_right_iff ℝ).1 h)
  · exact fun h => by simpa using congrFun h 1
  · refine ⟨!![1, 0; 0, 0], 0, 0, 0, fun h => ?_, ?_⟩
    · simpa [Matrix.mulVec, dotProduct] using congrFun (congrFun h ![1, 0]) 0
    · ext P
      rw [mem_agree_iff]
      constructor
      · rintro ⟨t, rfl⟩
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct]
      · intro h
        have h0 := congrFun h 0
        simp [Matrix.mulVec, dotProduct] at h0
        refine ⟨P 1, ?_⟩
        ext i
        fin_cases i <;> simp [h0]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [mul_comm]
  · refine Set.eq_empty_of_forall_notMem fun P hP => ?_
    have := congrFun hP 0
    simp [dotProduct, Fin.sum_univ_two] at this
  · ext P
    simp only [agree, Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two]
    simp [dotProduct, Fin.sum_univ_two]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  · ext P
    simp only [agree, Set.mem_ofPred_eq, funext_iff, Fin.forall_fin_two]
    simp [dotProduct, Fin.sum_univ_two]
    constructor <;> intro h <;> linarith
  · ext P
    constructor
    · intro h
      have h' : P 1 = 0 := h
      refine ⟨P 0, ?_⟩
      ext i
      fin_cases i <;> simp [h']
    · rintro ⟨t, rfl⟩
      simp

end Arche.Drills.Items.AffineMapPage

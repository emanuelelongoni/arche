import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.Convex.Segment
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

set_option autoImplicit false

namespace Arche.Developments.TwoSquares.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.det.sign.two-squares`, stated in the section
"One area up to a factor".
-/

/-- The rules of stretching and sliding for a map `D` that gives a number to two vectors. Nothing
else is assumed; in particular `D` is not assumed to be linear. -/
structure Rules {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : V → V → K) :
    Prop where
  /-- Stretching the first vector. -/
  stretch_left : ∀ (c : K) (v w : V), D (c • v) w = c * D v w
  /-- Stretching the second vector. -/
  stretch_right : ∀ (c : K) (v w : V), D v (c • w) = c * D v w
  /-- Sliding the second vector along the first. -/
  slide_right : ∀ (c : K) (v w : V), D v (w + c • v) = D v w
  /-- Sliding the first vector along the second. -/
  slide_left : ∀ (c : K) (v w : V), D (v + c • w) w = D v w

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {D : V → V → K}

/-- An exchange of the two vectors costs a sign. -/
theorem Rules.swap (h : Rules D) (v w : V) : D w v = -D v w := by
  have h1 := h.slide_right 1 w v
  have h2 := h.slide_left (-1) w (v + (1 : K) • w)
  have h3 := h.slide_right 1 ((-1 : K) • v) (v + (1 : K) • w)
  have h4 := h.stretch_left (-1) v w
  rw [show w + (-1 : K) • (v + (1 : K) • w) = (-1 : K) • v by module] at h2
  rw [show v + (1 : K) • w + (1 : K) • (-1 : K) • v = w by module] at h3
  rw [← h1, ← h2, ← h3, h4]
  ring

/-- The formula `ad - bc`. -/
theorem Rules.formula (h : Rules D) (e f : V) (a b c d : K) :
    D (a • e + b • f) (c • e + d • f) = (a * d - b * c) * D e f := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_smul, zero_add, h.stretch_left, h.slide_right, h.stretch_right, h.swap]
    ring
  · have h1 := h.slide_right (-(c / a)) (a • e + b • f) (c • e + d • f)
    rw [show c • e + d • f + (-(c / a)) • (a • e + b • f) = (d - b * c / a) • f by
      match_scalars <;> field_simp <;> ring] at h1
    rw [← h1, h.stretch_right, h.slide_left, h.stretch_left]
    field_simp

/-- The formula in the coordinates of a basis. -/
theorem Rules.eq (h : Rules D) (e : Module.Basis (Fin 2) K V) (v w : V) :
    D v w = (e.repr v 0 * e.repr w 1 - e.repr v 1 * e.repr w 0) * D (e 0) (e 1) := by
  have hv := e.sum_repr v
  have hw := e.sum_repr w
  rw [Fin.sum_univ_two] at hv hw
  rw [← h.formula, hv, hw]

/-- If `D` is not 0, then its value at the basis is not 0. -/
theorem Rules.unit_ne (h : Rules D) (e : Module.Basis (Fin 2) K V) (h0 : D ≠ 0) :
    D (e 0) (e 1) ≠ 0 := by
  intro h1
  refine h0 (funext fun v => funext fun w => ?_)
  rw [h.eq e, h1, mul_zero]
  rfl

/-- The value is 0 exactly for dependent vectors. -/
theorem Rules.eq_zero_iff (h : Rules D) (e : Module.Basis (Fin 2) K V) (h0 : D ≠ 0) (v w : V) :
    D v w = 0 ↔ ¬ LinearIndependent K ![v, w] := by
  constructor
  · intro hD hli
    rw [LinearIndependent.pair_iff] at hli
    rw [h.eq e, mul_eq_zero, or_iff_left (h.unit_ne e h0)] at hD
    have hv := e.sum_repr v
    have hw := e.sum_repr w
    rw [Fin.sum_univ_two] at hv hw
    generalize e.repr v 0 = a at *
    generalize e.repr v 1 = b at *
    generalize e.repr w 0 = c at *
    generalize e.repr w 1 = d at *
    have h1 := hli c (-a) (by
      rw [← hv, ← hw]
      linear_combination (norm := module) (-hD) • e 1)
    have h2 := hli d (-b) (by
      rw [← hv, ← hw]
      linear_combination (norm := module) hD • e 0)
    have h3 := hli 1 0 (by
      rw [← hv, neg_eq_zero.1 h1.2, neg_eq_zero.1 h2.2]
      simp)
    exact one_ne_zero h3.1
  · intro hli
    by_contra hD
    refine hli (LinearIndependent.pair_iff.2 fun s t hst => ?_)
    have h1 : s * D v w = 0 := by
      rw [← h.stretch_left, ← h.slide_left t, hst]
      simpa using h.stretch_left 0 0 w
    have h2 : t * D v w = 0 := by
      rw [← h.stretch_right, ← h.slide_right s, add_comm, hst]
      simpa using h.stretch_right 0 v 0
    exact ⟨(mul_eq_zero.1 h1).resolve_right hD, (mul_eq_zero.1 h2).resolve_right hD⟩

/-- For `v` other than 0 the value is 0 exactly on the line of `v`. -/
theorem Rules.eq_zero_iff_mem (h : Rules D) (e : Module.Basis (Fin 2) K V) (h0 : D ≠ 0)
    {v : V} (hv : v ≠ 0) (w : V) : D v w = 0 ↔ w ∈ Submodule.span K {v} := by
  rw [h.eq_zero_iff e h0, LinearIndependent.pair_iff' hv, Submodule.mem_span_singleton]
  push Not
  rfl

/-- The map `w ↦ D v w`, as a linear functional. -/
def Rules.functional (h : Rules D) (e : Module.Basis (Fin 2) K V) (v : V) : V →ₗ[K] K where
  toFun := D v
  map_add' x y := by
    rw [h.eq e v (x + y), h.eq e v x, h.eq e v y]
    simp only [map_add, add_apply]
    ring
  map_smul' c x := h.stretch_right c v x

end

/-- The claim `m2`. -/
theorem certificate :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (_ : Module.Basis (Fin 2) K V)
      (D D' : V → V → K), Rules D → Rules D' → D ≠ 0 → D' ≠ 0 →
      -- the two maps differ by a factor other than 0
      (∃ c : K, c ≠ 0 ∧ ∀ v w, D' v w = c * D v w) ∧
      -- the quotient of two values is the same for both
      (∀ v w v' w', D v' w' ≠ 0 →
        D' v' w' ≠ 0 ∧ D v w / D v' w' = D' v w / D' v' w') ∧
      -- the value is 0 exactly for dependent vectors
      (∀ v w, D v w = 0 ↔ ¬ LinearIndependent K ![v, w]) ∧
      -- for `v` other than 0: a linear functional whose kernel is the line of `v`
      (∀ v, v ≠ 0 → ∃ φ : V →ₗ[K] K, (∀ w, φ w = D v w) ∧
        LinearMap.ker φ = Submodule.span K {v})) ∧
    -- over the real numbers: the sign tells the two sides of the line of `v`
    (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (_ : Module.Basis (Fin 2) ℝ V)
      (D : V → V → ℝ), Rules D → D ≠ 0 → ∀ v, v ≠ 0 → ∀ w w',
      (0 < D v w → 0 < D v w' → ∀ u ∈ segment ℝ w w', 0 < D v u) ∧
      (0 < D v w → D v w' < 0 → ∃ u ∈ segment ℝ w w', u ∈ Submodule.span ℝ {v})) := by
  refine ⟨?_, ?_⟩
  · intro K V _ _ _ e D D' h h' h0 h0'
    have hu := h.unit_ne e h0
    have hu' := h'.unit_ne e h0'
    have key : ∀ v w, D' v w = D' (e 0) (e 1) / D (e 0) (e 1) * D v w := by
      intro v w
      rw [h.eq e v w, h'.eq e v w]
      field_simp
    have hc := div_ne_zero hu' hu
    refine ⟨⟨_, hc, key⟩, fun v w v' w' hD => ?_, h.eq_zero_iff e h0, fun v hv => ?_⟩
    · rw [key v w, key v' w']
      exact ⟨mul_ne_zero hc hD, (mul_div_mul_left _ _ hc).symm⟩
    · refine ⟨h.functional e v, fun _ => rfl, ?_⟩
      ext w
      rw [LinearMap.mem_ker, ← h.eq_zero_iff_mem e h0 hv]
      rfl
  · intro V _ _ e D h h0 v hv w w'
    have hlin (a b : ℝ) : D v (a • w + b • w') = a * D v w + b * D v w' := by
      rw [← h.stretch_right, ← h.stretch_right]
      exact (h.functional e v).map_add (a • w) (b • w')
    refine ⟨?_, fun hw hw' => ?_⟩
    · rintro hw hw' u ⟨a, b, ha, hb, hab, rfl⟩
      rw [hlin]
      rcases ha.eq_or_lt with rfl | ha
      · have : b = 1 := by linarith
        subst this
        linarith
      · have := mul_pos ha hw
        have := mul_nonneg hb hw'.le
        linarith
    · have hpos : 0 < D v w - D v w' := by linarith
      refine ⟨_, ⟨-D v w' / (D v w - D v w'), D v w / (D v w - D v w'),
        div_nonneg (by linarith) hpos.le, div_nonneg hw.le hpos.le, ?_, rfl⟩, ?_⟩
      · field_simp
        ring
      · rw [← h.eq_zero_iff_mem e h0 hv, hlin]
        field_simp
        ring

end Arche.Developments.TwoSquares.Claim2

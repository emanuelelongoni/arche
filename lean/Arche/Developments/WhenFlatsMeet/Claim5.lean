import Arche.Lessons.First.G1Affine.Meet
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Arche.Developments.WhenFlatsMeet.Claim5

/-!
Certificate for the claim `m5` of `dev.geo.affine.meet.when-flats-meet`, stated in the section "Two
tracks that cross". The space `ℝ³` is `ℝ × ℝ × ℝ`. `flat P W` is the flat `P + W`, defined in the
certificate of `geo.affine.meet`, and `Parallel U W` says that one of `U`, `W` contains the other.
-/

open Module Arche.Lessons.First.G1Affine.Meet

section Ships

/-- The first voyage as a line of `ℝ³`: a point and a direction. -/
theorem first_line : {p : ℝ × ℝ × ℝ | ∃ t : ℝ, p = (t, t, t)} =
    flat (0, 0, 0) (ℝ ∙ ((1, 1, 1) : ℝ × ℝ × ℝ)) := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _), by simp⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨t, by simp⟩

/-- The second voyage as a line of `ℝ³`: a point and a direction. -/
theorem second_line : {p : ℝ × ℝ × ℝ | ∃ t : ℝ, p = (6 - t, 2 * t, t)} =
    flat (6, 0, 0) (ℝ ∙ ((-1, 2, 1) : ℝ × ℝ × ℝ)) := by
  have e : ∀ t : ℝ, ((6 - t, 2 * t, t) : ℝ × ℝ × ℝ) =
      (t • ((-1, 2, 1) : ℝ × ℝ × ℝ)) +ᵥ ((6, 0, 0) : ℝ × ℝ × ℝ) := fun t => by
    simp only [Prod.smul_mk, smul_eq_mul, vadd_eq_add, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _), e t⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨t, (e t).symm⟩

/-- The three entries of `(6, 0, 0) = a (1, 1, 1) + b (-1, 2, 1)` contradict each other. -/
theorem no_solution (a b : ℝ) :
    ((6, 0, 0) : ℝ × ℝ × ℝ) ≠ a • (1, 1, 1) + b • (-1, 2, 1) := by
  intro h
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  linarith

theorem not_parallel :
    ¬ Parallel (ℝ ∙ ((1, 1, 1) : ℝ × ℝ × ℝ)) (ℝ ∙ ((-1, 2, 1) : ℝ × ℝ × ℝ)) := by
  rintro (h | h)
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h (Submodule.mem_span_singleton_self _))
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hc
    linarith [hc.1, hc.2.2]
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h (Submodule.mem_span_singleton_self _))
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hc
    linarith [hc.1, hc.2.2]

end Ships

section Room
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If `W` lacks one dimension and `U` is not contained in `W`, then `U + W` is everything. -/
theorem sup_eq_top [FiniteDimensional K V] {U W : Submodule K V}
    (hW : finrank K W + 1 = finrank K V) (h : ¬ U ≤ W) : U ⊔ W = ⊤ := by
  have h1 := Submodule.finrank_lt_finrank_of_lt (right_lt_sup.2 h)
  have h2 := Submodule.finrank_le (U ⊔ W)
  exact Submodule.eq_top_of_finrank_eq (by omega)

end Room

/-- If every flat with the direction `U` meets every flat with the direction `W`, then `U + W` is
everything: a shift `v` leads from `P` to `P + v`, and the flats through these points meet. -/
theorem sup_eq_top_of_meet {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    {U W : Submodule K V} (h : ∀ P Q : X, (flat P U ∩ flat Q W).Nonempty) : U ⊔ W = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨P⟩ : Nonempty X := inferInstance
  obtain ⟨R, ⟨u, hu, e⟩, w, hw, e'⟩ := h P (v +ᵥ P)
  rw [e, vadd_vadd] at e'
  have hv : v = u + -w := by rw [vadd_right_cancel P e']; abel
  exact hv ▸ Submodule.add_mem_sup hu (W.neg_mem hw)

/-- The claim `m5`. -/
theorem certificate :
    -- the tracks `(t, t)` and `(6 - t, 2t)` cross in the single point `(4, 4)`
    ({p : ℝ × ℝ | ∃ t : ℝ, p = (t, t)} ∩ {p | ∃ t : ℝ, p = (6 - t, 2 * t)} = {(4, 4)} ∧
      -- the first ship is there at `t = 4` only, the second at `t = 2` only
      (∀ t : ℝ, (t, t) = ((4, 4) : ℝ × ℝ) ↔ t = 4) ∧
      (∀ t : ℝ, (6 - t, 2 * t) = ((4, 4) : ℝ × ℝ) ↔ t = 2)) ∧
    -- with the time as height, the voyages are lines through `(0, 0, 0)` and `(6, 0, 0)`
    ({p : ℝ × ℝ × ℝ | ∃ t : ℝ, p = (t, t, t)} =
        flat (0, 0, 0) (ℝ ∙ ((1, 1, 1) : ℝ × ℝ × ℝ)) ∧
      {p : ℝ × ℝ × ℝ | ∃ t : ℝ, p = (6 - t, 2 * t, t)} =
        flat (6, 0, 0) (ℝ ∙ ((-1, 2, 1) : ℝ × ℝ × ℝ)) ∧
      -- without a common point
      {p : ℝ × ℝ × ℝ | ∃ t : ℝ, p = (t, t, t)} ∩ {p | ∃ t : ℝ, p = (6 - t, 2 * t, t)} = ∅ ∧
      -- and not parallel: neither direction contains the other
      ¬ (ℝ ∙ ((1, 1, 1) : ℝ × ℝ × ℝ)) ≤ ℝ ∙ ((-1, 2, 1) : ℝ × ℝ × ℝ) ∧
      ¬ (ℝ ∙ ((-1, 2, 1) : ℝ × ℝ × ℝ)) ≤ ℝ ∙ ((1, 1, 1) : ℝ × ℝ × ℝ) ∧
      ∀ a b : ℝ, ((6, 0, 0) : ℝ × ℝ × ℝ) ≠ a • (1, 1, 1) + b • (-1, 2, 1)) ∧
    ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V),
      -- if `U + W = V`, any two flats with the directions `U` and `W` meet
      (U ⊔ W = ⊤ → ∀ (X : Type*) [AddTorsor V X] (P Q : X),
        (flat P U ∩ flat Q W).Nonempty) ∧
      -- and this is the exact condition: `U + W = V` if and only if every flat with the direction
      -- `U` meets every flat with the direction `W`
      (∀ (X : Type*) [AddTorsor V X],
        U ⊔ W = ⊤ ↔ ∀ P Q : X, (flat P U ∩ flat Q W).Nonempty) ∧
      -- dimension 2: two lines with different directions
      (finrank K V = 2 → finrank K U = 1 → finrank K W = 1 → U ≠ W → U ⊔ W = ⊤) ∧
      -- dimension 3: a plane and a line whose direction is not contained in that of the plane
      (finrank K V = 3 → finrank K U = 2 → finrank K W = 1 → ¬ W ≤ U → U ⊔ W = ⊤) ∧
      -- dimension 3: two planes with different directions
      (finrank K V = 3 → finrank K U = 2 → finrank K W = 2 → U ≠ W → U ⊔ W = ⊤) ∧
      -- dimension 3: never two subspaces of dimension 1
      (finrank K V = 3 → finrank K U = 1 → finrank K W = 1 → U ⊔ W ≠ ⊤) := by
  refine ⟨⟨?_, fun t => ?_, fun t => ?_⟩, ⟨first_line, second_line, ?_, fun h =>
    not_parallel (Or.inl h), fun h => not_parallel (Or.inr h), no_solution⟩, ?_⟩
  · ext p
    constructor
    · rintro ⟨⟨t, rfl⟩, s, h⟩
      simp only [Prod.mk.injEq] at h
      have : t = 4 := by linarith [h.1, h.2]
      rw [this]; rfl
    · rintro rfl
      exact ⟨⟨4, rfl⟩, 2, by norm_num⟩
  · simp
  · simp only [Prod.mk.injEq]
    exact ⟨fun h => by linarith [h.1], by rintro rfl; norm_num⟩
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨a, rfl⟩, b, h⟩
    simp only [Prod.mk.injEq] at h
    linarith [h.1, h.2.1, h.2.2]
  · intro K V _ _ _ U W
    refine ⟨fun h X _ P Q => meet_of_sup_eq_top P Q h,
      fun X _ => ⟨fun h P Q => meet_of_sup_eq_top P Q h, sup_eq_top_of_meet⟩, fun hV hU hW hne => ?_,
      fun hV hU hW h => ?_, fun hV hU hW hne => ?_, fun hV hU hW h => ?_⟩
    all_goals have : FiniteDimensional K V := .of_finrank_pos (by omega)
    · exact sup_eq_top (by omega) fun h => hne (Submodule.eq_of_le_of_finrank_eq h (by omega))
    · rw [sup_comm]
      exact sup_eq_top (by omega) h
    · exact sup_eq_top (by omega) fun h => hne (Submodule.eq_of_le_of_finrank_eq h (by omega))
    · have h1 := finrank_sum U W
      rw [h, finrank_top] at h1
      omega

end Arche.Developments.WhenFlatsMeet.Claim5

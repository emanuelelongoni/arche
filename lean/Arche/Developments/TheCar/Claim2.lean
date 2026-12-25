import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TheCar.Claim2

/-!
Certificate for the claim `m2` of `dev.geo.infinity.cross-ratio.the-car`, stated in the sections "What
the photograph does not keep" and "When are ratios kept?".

The road consists of the points `P₀ + s v` with `P₀ = α Q₀` and `v = γ Q₀ + δ w`, the picture of the
points `Q₀ + x w`, and `x = δ s / (α + γ s)`. The road is real. The proof works for every field that has
three different numbers besides `0`. In a field with 2 or 3 elements the formula has at most one value
`s ≠ 0` with a denominator different from `0` if `γ ≠ 0`, and then `x` is always a multiple of `s`.
-/

/-- `x = δ s / (α + γ s)` is the same multiple of `s` for all `s` for which it is defined. -/
def IsMultiple {K : Type*} [Field K] (α γ δ : K) : Prop :=
  ∃ c : K, ∀ s : K, α + γ * s ≠ 0 → δ * s / (α + γ * s) = c * s

theorem isMultiple_iff {K : Type*} [Field K]
    (hK : ∃ p q r : K, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r)
    {α γ δ : K} (hδ : δ ≠ 0) : IsMultiple α γ δ ↔ γ = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    by_contra hγ
    -- the denominator has only one zero, so it is not `0` for two different numbers `s ≠ 0`
    have two : ∃ s t : K, s ≠ 0 ∧ t ≠ 0 ∧ s ≠ t ∧ α + γ * s ≠ 0 ∧ α + γ * t ≠ 0 := by
      obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := hK
      have one : ∀ s t : K, s ≠ t → α + γ * s = 0 → α + γ * t ≠ 0 := fun s t hst h h' =>
        hst (mul_left_cancel₀ hγ (by linear_combination h - h'))
      by_cases h1 : α + γ * p = 0
      · exact ⟨q, r, hq, hr, hqr, one p q hpq h1, one p r hpr h1⟩
      · by_cases h2 : α + γ * q = 0
        · exact ⟨p, r, hp, hr, hpr, h1, one q r hqr h2⟩
        · exact ⟨p, q, hp, hq, hpq, h1, h2⟩
    obtain ⟨s, t, hs, ht, hst, h1, h2⟩ := two
    have key : ∀ s : K, s ≠ 0 → α + γ * s ≠ 0 → δ = c * (α + γ * s) := by
      intro s hs h
      have := hc s h
      rw [div_eq_iff h] at this
      exact mul_right_cancel₀ hs (by linear_combination this)
    have e1 := key s hs h1
    have e2 := key t ht h2
    have h3 : c * (γ * (s - t)) = 0 := by linear_combination e2 - e1
    rcases mul_eq_zero.1 h3 with h | h
    · exact hδ (by rw [e1, h, zero_mul])
    · exact (mul_ne_zero hγ (sub_ne_zero.2 hst)) h
  · rintro rfl
    refine ⟨δ / α, fun s _ => ?_⟩
    rw [zero_mul, add_zero]
    ring

section
variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- `v = γ Q₀ + δ w` is a multiple of `w` exactly if `γ = 0`. -/
theorem multiple_iff {Q₀ w : L} (hQw : LinearIndependent K ![Q₀, w]) {γ δ : K} :
    (∃ c : K, γ • Q₀ + δ • w = c • w) ↔ γ = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    exact (LinearIndependent.pair_iff.1 hQw γ (δ - c) (by
      linear_combination (norm := module) hc)).1
  · rintro rfl
    exact ⟨δ, by simp⟩

/-- Two lines are parallel exactly if the direction of one is a multiple of that of the other. -/
theorem parallel_iff {P Q v w : L} (hv : v ≠ 0) :
    (AffineSubspace.mk' P (Submodule.span K {v})).Parallel
      (AffineSubspace.mk' Q (Submodule.span K {w})) ↔ ∃ c : K, v = c • w := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  have h1 : AffineSubspace.mk' P (Submodule.span K {v}) ≠ ⊥ := fun h =>
    AffineSubspace.notMem_bot K L P (h ▸ AffineSubspace.self_mem_mk' P (Submodule.span K {v}))
  have h2 : AffineSubspace.mk' Q (Submodule.span K {w}) ≠ ⊥ := fun h =>
    AffineSubspace.notMem_bot K L Q (h ▸ AffineSubspace.self_mem_mk' Q (Submodule.span K {w}))
  simp only [AffineSubspace.direction_mk', h1, h2, and_true]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_span_singleton_self v)
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    exact Submodule.span_singleton_smul_eq (Ne.isUnit fun h => hv (by rw [h, zero_smul])) w

end

/-- The claim `m2`. -/
theorem certificate :
    (∀ (K : Type*) [Field K],
      (∃ p q r : K, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r) →
      ∀ α γ δ : K, α ≠ 0 → δ ≠ 0 →
      -- `x` is a multiple of `s` exactly if `γ = 0`
      (IsMultiple α γ δ ↔ γ = 0) ∧
      -- for the road and the picture in a vector space, with `Q₀` and `w` linearly independent
      ∀ (L : Type*) [AddCommGroup L] [Module K L] (P₀ v Q₀ w : L), LinearIndependent K ![Q₀, w] →
        P₀ = α • Q₀ → v = γ • Q₀ + δ • w →
        -- exactly if `v` is a multiple of `w`
        (IsMultiple α γ δ ↔ ∃ c : K, v = c • w) ∧
        -- and exactly if the two lines are parallel
        (IsMultiple α γ δ ↔ (AffineSubspace.mk' P₀ (Submodule.span K {v})).Parallel
          (AffineSubspace.mk' Q₀ (Submodule.span K {w})))) ∧
    -- the real numbers are such a field
    (∃ p q r : ℝ, p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r) ∧
    -- the post 1 is the midpoint of the posts 0 and 2, but the midpoint of 0 and 24 is 12, not 15
    midpoint ℝ (0 : ℝ) 2 = 1 ∧ midpoint ℝ (0 : ℝ) 24 = 12 ∧ midpoint ℝ (0 : ℝ) 24 ≠ 15 := by
  refine ⟨?_, ⟨1, 2, 3, by norm_num⟩, ?_, ?_, ?_⟩
  · intro K _ hK α γ δ _ hδ
    refine ⟨isMultiple_iff hK hδ, ?_⟩
    rintro L _ _ P₀ v Q₀ w hQw rfl rfl
    have hv : γ • Q₀ + δ • w ≠ 0 := fun h => hδ (LinearIndependent.pair_iff.1 hQw γ δ h).2
    have h := (isMultiple_iff hK (α := α) (γ := γ) hδ).trans (multiple_iff hQw (δ := δ)).symm
    exact ⟨h, h.trans (parallel_iff hv).symm⟩
  all_goals norm_num [midpoint_eq_smul_add]

end Arche.Developments.TheCar.Claim2

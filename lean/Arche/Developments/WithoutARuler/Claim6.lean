import Arche.Lessons.First.G1Affine.Thales

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.geo.affine.thales.without-a-ruler`, stated in the section "Among
lengths, none is one".

`IsRatio w v r` says that `v ≠ 0` and `w = r v`, that is, `r = w / v`. The group of the nonzero elements
of `K` with multiplication is `Kˣ`.
-/

namespace Arche.Developments.WithoutARuler.Claim6

open Lessons.First.G1Affine.Thales (IsRatio)

section
variable {K D : Type*} [Field K] [AddCommGroup D] [Module K D]

/-- In dimension 1 every vector has a ratio to every nonzero one. -/
theorem exists_ratio (hD : Module.finrank K D = 1) {v : D} (hv : v ≠ 0) (w : D) :
    ∃ r : K, IsRatio w v r := by
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).1 hD w
  exact ⟨r, hv, hr.symm⟩

theorem ratio_ne_zero {v w : D} {r : K} (h : IsRatio w v r) (hw : w ≠ 0) : r ≠ 0 := by
  rintro rfl
  exact hw (by rw [h.2, zero_smul])

theorem ratio_mul {u v w : D} {r s : K} (h : IsRatio w v r) (h' : IsRatio v u s) :
    IsRatio w u (r * s) := ⟨h'.1, by rw [h.2, h'.2, smul_smul]⟩

end

/-- The claim `m6`. -/
theorem certificate (K D : Type*) [Field K] [AddCommGroup D] [Module K D]
    (hD : Module.finrank K D = 1) :
    -- the nonzero vectors are a torsor under the nonzero numbers: a non-empty set on which the group
    -- acts by `r • v = rv`, with exactly one element of the group from any `v` to any `w`
    (Nonempty {v : D // v ≠ 0} ∧
      (∀ (r : Kˣ) (v : {v : D // v ≠ 0}), ((r • v : {v : D // v ≠ 0}) : D) = (r : K) • (v : D)) ∧
      (∀ v : {v : D // v ≠ 0}, (1 : Kˣ) • v = v) ∧
      (∀ (r s : Kˣ) (v : {v : D // v ≠ 0}), (r * s) • v = r • s • v) ∧
      ∀ v w : {v : D // v ≠ 0}, ∃! r : Kˣ, r • v = w) ∧
    -- the ratio exists, it is unique, and it is not 0
    (∀ v w : D, v ≠ 0 → w ≠ 0 → (∃! r : K, w = r • v) ∧ ∀ r : K, w = r • v → r ≠ 0) ∧
    -- `(w/v) (v/u) = w/u`
    (∀ (u v w : D) (r s q : K), IsRatio w v r → IsRatio v u s → IsRatio w u q → r * s = q) ∧
    -- two units: every vector has a name in each of them, and `v/e' = (e/e') (v/e)`
    (∀ e e' : D, e ≠ 0 → e' ≠ 0 → ∃ c : K, c ≠ 0 ∧ IsRatio e e' c ∧
      (∀ v : D, ∃ a : K, IsRatio v e a ∧ IsRatio v e' (c * a)) ∧
      -- the ratio of two names is `w/v` in both units
      ∀ (v w : D) (a b a' b' : K), v ≠ 0 → IsRatio v e a → IsRatio w e b → IsRatio v e' a' →
        IsRatio w e' b' → a' = c * a ∧ b' = c * b ∧ b / a = b' / a' ∧ IsRatio w v (b / a)) := by
  refine ⟨⟨?_, fun _ _ => rfl, one_smul _, fun r s v => mul_smul r s v, ?_⟩, ?_, ?_, ?_⟩
  · have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := K) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : D)
    exact ⟨⟨v, hv⟩⟩
  · rintro ⟨v, hv⟩ ⟨w, hw⟩
    obtain ⟨r, hr⟩ := exists_ratio hD hv w
    refine ⟨Units.mk0 r (ratio_ne_zero hr hw), Subtype.ext hr.2.symm, fun s hs => Units.ext ?_⟩
    exact IsRatio.unique ⟨hv, (congrArg Subtype.val hs).symm⟩ hr
  · intro v w hv hw
    obtain ⟨r, hr⟩ := exists_ratio hD hv w
    exact ⟨⟨r, hr.2, fun s hs => IsRatio.unique ⟨hv, hs⟩ hr⟩,
      fun s hs => ratio_ne_zero ⟨hv, hs⟩ hw⟩
  · intro u v w r s q h h' h''
    exact (ratio_mul h h').unique h''
  · intro e e' he he'
    obtain ⟨c, hc⟩ := exists_ratio hD he' e
    have hc0 := ratio_ne_zero hc he
    have key : ∀ {v : D} {a : K}, IsRatio v e a → IsRatio v e' (c * a) := fun h => by
      rw [mul_comm]
      exact ratio_mul h hc
    refine ⟨c, hc0, hc, fun v => ?_, fun v w a b a' b' hv h1 h2 h3 h4 => ?_⟩
    · obtain ⟨a, ha⟩ := exists_ratio hD he v
      exact ⟨a, ha, key ha⟩
    · have ha := ratio_ne_zero h1 hv
      have e1 := h3.unique (key h1)
      have e2 := h4.unique (key h2)
      refine ⟨e1, e2, ?_, hv, ?_⟩
      · rw [e1, e2, mul_div_mul_left _ _ hc0]
      · rw [h1.2, smul_smul, div_mul_cancel₀ _ ha, h2.2]

end Arche.Developments.WithoutARuler.Claim6

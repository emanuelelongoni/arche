import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Flat

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Horizontal

open Complex Arche.Lessons.VectorFields.Surfaces Flat
open scoped ComplexConjugate

noncomputable section

/-- The two counterclockwise boundary vectors of each pair are opposite. -/
private lemma opposite (b : Bool) (s : Bool × Fin 3) :
    (flat b).lst s - (flat b).fst s =
    (flat b).fst ((flat b).pair s) - (flat b).lst ((flat b).pair s) := by
  obtain ⟨i,k⟩ := s
  cases i <;> fin_cases k <;> simp [Surface.lst, Surface.fst, flat, pair, corner]

/-- A same-direction gluing is possible only along the vertical sides. -/
private lemma reflected (b : Bool) (s : Bool × Fin 3) (h : ¬(flat b).Flip s) :
    conj ((flat b).lst s - (flat b).fst s) =
    (flat b).lst ((flat b).pair s) - (flat b).fst ((flat b).pair s) := by
  have h0 := (flat b).no_flip h 0 ⟨le_rfl, zero_le_one⟩
  replace h0 := congrArg Complex.re h0
  obtain ⟨i,k⟩ := s
  cases i <;> fin_cases k <;>
    simp [Surface.lst, Surface.fst, flat, pair, corner, glue] at h0 ⊢

/-- Every placement, including the one across a twisted edge, fixes horizontal vectors. -/
lemma fixes (b : Bool) (s : Bool × Fin 3) (φ : ℂ ≃ᵃⁱ[ℝ] ℂ) (h : (flat b).Places s φ) :
    φ.linearIsometryEquiv 1 = 1 := by
  obtain ⟨w, _, hf, hr⟩ := (flat b).placed h
  by_cases hf' : (flat b).Flip s
  · obtain ⟨act, eq⟩ := hf hf'
    rw [act, mul_one]
    apply mul_right_cancel₀ ((flat b).side_ne s)
    rw [eq, one_mul, opposite]
  · obtain ⟨act, eq⟩ := hr hf'
    rw [act, map_one, mul_one]
    apply mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr ((flat b).side_ne s))
    rw [eq, one_mul, reflected b s hf']

def field (b : Bool) : (flat b).Field where
  v _ _ := 1
  cont _ := continuousOn_const
  ne _ _ _ := one_ne_zero
  compat s φ h _ _ _ := (fixes b s φ h).symm

end
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Horizontal

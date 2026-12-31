import Arche.Lessons.Invariants.Klein

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids5.Forms

open MvPolynomial Arche.Lessons.Invariants.KleinGroup
open Arche.Lessons.Invariants.KleinCovariants Arche.Lessons.Invariants.Klein

theorem forms : Nat.card G = 120 ∧ Exceptional T 30 ∧ Exceptional H 20 ∧ Exceptional f 12 ∧
    (∃ a b c : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      (C a * T)^2 + (C b * H)^3 + (C c * f)^5 = 0) := by
  refine ⟨card_G, T_exceptional, H_exceptional, f_exceptional, 12^6, 12^4, -(12^3),
    by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [map_neg, map_pow, map_ofNat]
  linear_combination 12^12 * relation

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids5.Forms

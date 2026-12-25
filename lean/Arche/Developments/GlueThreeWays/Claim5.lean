import Arche.Lessons.Next.N1Shape.Cover

set_option autoImplicit false

namespace Arche.Developments.GlueThreeWays.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.spec.glue.three-ways`, the proof from memory. The proof is
the one that the reading gives.
-/

open Arche.Lessons.Next.N1Shape

/-- The claim `m5`. -/
theorem certificate (R : Type*) [CommRing R] (g b : Fin 3 → R)
    (h : ∀ i j, b i * g j = b j * g i) (hg : ¬ ∃ P : Ideal R, P.IsPrime ∧ ∀ i, g i ∈ P) :
    ∃! s : R, ∀ i, g i * s = b i := by
  have top : Ideal.span (Set.range g) = ⊤ := Cover.eq_top _ fun P hP hle =>
    hg ⟨P, hP, fun i => hle (Ideal.subset_span ⟨i, rfl⟩)⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 top)
  rw [Fin.sum_univ_three] at hc
  refine ⟨c 0 * b 0 + c 1 * b 1 + c 2 * b 2, fun j => ?_, fun s hs => ?_⟩
  · linear_combination c 0 * h 0 j + c 1 * h 1 j + c 2 * h 2 j + b j * hc
  · linear_combination c 0 * hs 0 + c 1 * hs 1 + c 2 * hs 2 - s * hc

end Arche.Developments.GlueThreeWays.Claim5

import Arche.Lessons.Complexity.NpFacts

namespace Arche.Lessons.Astra.LogicComplexityHardQuestions1.Shared
noncomputable section
open Function
open Arche.Lessons.Complexity
open TauCeti TauCeti.Computability TauCeti.BitString
open Loops (Word)


/-- Pull a verifier back along a reduction. Check the original length bound too,
    since a longer certificate need not be sound for the original verifier. -/
theorem pullback {L M : Language Bool} (hr : PolyTimeReducible L M) (hn : InNP M) :
    InNP L := by
  obtain ⟨f, hf, he⟩ := reducible_iff_poly.mp hr
  obtain ⟨q, hq⟩ := hf.size
  obtain ⟨d, hd, p, hm⟩ := inNP_iff_poly.mp hn
  let v (z : Word × Word) := decide (z.2.length ≤ (List.replicate (p.eval (f z.1).length) true).length)
    && d (f z.1, z.2)
  have hv : Poly v :=
    (Poly.lengthLE (Poly.clock p (hf.comp .fst)) .snd).and (hd.comp ((hf.comp .fst).prodMk .snd))
  refine inNP_iff_poly.mpr ⟨v, hv, p.comp q, fun x => ?_⟩
  have hh := hq x
  simp only [sz_word] at hh
  rw [he, hm]
  simp only [v, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq, Polynomial.eval_comp]
  exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw.trans (Polynomial.eval_monotone p hh), hw, h⟩,
    fun ⟨w, _, h⟩ => ⟨w,h⟩⟩
end
end Arche.Lessons.Astra.LogicComplexityHardQuestions1.Shared

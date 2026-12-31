import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials2.Recipes
open MeasureTheory Set Real Filter Topology
noncomputable section

open scoped Classical

def bySize {M : Type} (m : M) [Add M] := if Finite M then m + m else m
def byOrder {M : Type} [AddCommGroup M] (m : M) := if m+m = 0 then 0 else m

theorem certificate :
    (∀ {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (m : M),
      f (m+m+m) = f m + f m + f m ∧ f (-m) = -f m ∧
      ∀ k : ℤ, f (k • m) = k • f m) ∧
    (∃ f : ℤ →+ ZMod 3, f (bySize 1) ≠ bySize (f 1)) ∧
    (∃ f : ℤ →+ ZMod 2, f (byOrder 1) ≠ byOrder (f 1)) := by
  refine ⟨fun f m => ⟨by simp, map_neg f m, fun k => map_zsmul f k m⟩,
    ⟨(Int.castRingHom (ZMod 3)).toAddMonoidHom, ?_⟩,
    ⟨(Int.castRingHom (ZMod 2)).toAddMonoidHom, ?_⟩⟩
  · simp [bySize, show ¬ Finite ℤ from fun _ => _root_.not_finite ℤ, show Finite (ZMod 3) from inferInstance]
  · norm_num [byOrder, show (1:ZMod 2)+1 = 0 by decide]

end
end Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials2.Recipes

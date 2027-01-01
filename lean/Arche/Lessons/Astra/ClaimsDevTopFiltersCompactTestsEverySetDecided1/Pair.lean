import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopFiltersCompactTestsEverySetDecided1.Pair

open Filter

/-- Push a free ultrafilter forward along the progression with both prescribed
residues. Its injectivity ensures that the image ultrafilter is still free. -/
theorem pair (a : Fin 2) (b : Fin 3) :
    ∃ U : Ultrafilter ℕ+, (U : Filter ℕ+) ≤ cofinite ∧
      {n : ℕ+ | n.val % 2 = a.val} ∈ U ∧ {n : ℕ+ | n.val % 3 = b.val} ∈ U := by
  let f (k : ℕ) : ℕ+ := ⟨6 * (k + 1) + 3 * a.val + 4 * b.val, by omega⟩
  have inj : Function.Injective f := by
    intro k j e
    have eq := congrArg PNat.val e
    change 6 * (k + 1) + 3 * a.val + 4 * b.val = 6 * (j + 1) + 3 * a.val + 4 * b.val at eq
    omega
  refine ⟨(Ultrafilter.of cofinite).map f, ?_, ?_, ?_⟩
  · rw [Ultrafilter.coe_map]
    exact (map_mono (Ultrafilter.of_le cofinite)).trans inj.tendsto_cofinite
  · apply Ultrafilter.mem_map.mpr
    exact Eventually.of_forall fun k => by
      change (6 * (k + 1) + 3 * a.val + 4 * b.val) % 2 = a.val
      omega
  · apply Ultrafilter.mem_map.mpr
    exact Eventually.of_forall fun k => by
      change (6 * (k + 1) + 3 * a.val + 4 * b.val) % 3 = b.val
      omega

end Arche.Lessons.Astra.ClaimsDevTopFiltersCompactTestsEverySetDecided1.Pair

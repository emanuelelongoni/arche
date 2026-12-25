import Arche.Lessons.First.W7Embeddings.SplittingUnique

set_option autoImplicit false

namespace Arche.Developments.NoPreferredRoot.Claim4

/-!
Certificate for the claim `m4` of `dev.fld.embeddings.splitting-unique.no-preferred-root`, stated
in the section "All roots together". A field `T` with `K ⊆ T ⊆ L` is an `IntermediateField K L`,
and `⊤` is the field `L` itself.
-/

open Polynomial IntermediateField
open Arche.Lessons.First.W7Embeddings.SplittingUnique (IsSplittingFieldOf)

/-- The claim `m4`. `IsSplittingFieldOf f L` says, as the reading does, that `f` splits over `L`
and that `L` is generated over `K` by the roots of `f`. -/
theorem certificate (K L : Type*) [Field K] [Field L] [Algebra K L] (f : K[X])
    (hf : 0 < f.natDegree) (hL : IsSplittingFieldOf f L) (T : IntermediateField K L)
    (hT : (f.map (algebraMap K T)).Splits) : T = ⊤ := by
  have f0 : f ≠ 0 := by rintro rfl; simp at hf
  -- every root of `f` in `L` lies in `T`
  have roots : f.rootSet L ⊆ T := by
    intro a ha
    have root : aeval a (f.map (algebraMap K T)) = 0 := by
      rw [aeval_map_algebraMap]
      exact (mem_rootSet_of_ne f0).mp ha
    -- `f` is `c (X - t₁) ⋯ (X - tₙ)` over `T`, so one of the factors `a - tᵢ` is 0
    rw [hT.eq_prod_roots, map_mul, aeval_C, mul_eq_zero] at root
    rcases root with h | h
    · simp [f0] at h
    · rw [map_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
      obtain ⟨t, -, ht⟩ := h
      have : (t : L) = a := by
        simpa [sub_eq_zero, eq_comm] using ht
      exact this ▸ t.2
  rw [eq_top_iff, ← hL.2]
  exact adjoin_le_iff.mpr roots

end Arche.Developments.NoPreferredRoot.Claim4

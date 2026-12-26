import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus1.Shift

open Matrix
theorem certificate {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (h : A.IsSymm) :
    (∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) ↔ ∀ ε : ℝ, 0 < ε → (A + ε • (1 : Matrix n n ℝ)).PosDef := by
  constructor
  · intro hx ε he
    have ha : A.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
      ⟨by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using h.eq,
        fun x => by simpa using hx x⟩
    rw [add_comm]
    exact (PosDef.one.smul he).add_posSemidef ha
  · intro ha x
    have hlim : Tendsto (fun ε : ℝ => x ⬝ᵥ (A *ᵥ x) + ε * (x ⬝ᵥ x)) (𝓝[>] 0)
        (𝓝 (x ⬝ᵥ (A *ᵥ x))) := by
      have hc : Continuous (fun ε : ℝ => x ⬝ᵥ (A *ᵥ x) + ε * (x ⬝ᵥ x)) := by fun_prop
      simpa only [zero_mul, add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with ε he
    simpa [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul] using
      (ha ε he).posSemidef.dotProduct_mulVec_nonneg x

end Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus1.Shift

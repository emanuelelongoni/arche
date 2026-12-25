import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

namespace Arche.Developments.WhatIsReached.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.spaces.span.what-is-reached`: when `U` meets a sum in the
sum of its meetings. The sum `W + X` is `W ⊔ X` in Mathlib, and a line through 0 is a subspace of
dimension 1.
-/

/-- Two different lines through 0 in the plane `K ^ 2` meet only in 0 and span the plane. -/
theorem isCompl_of_lines {K : Type*} [Field K] {U W : Submodule K (Fin 2 → K)}
    (hU : Module.finrank K U = 1) (hW : Module.finrank K W = 1) (h : U ≠ W) : IsCompl U W := by
  have hinf : U ⊓ W = ⊥ := by
    by_contra hne
    have hpos : 0 < Module.finrank K (U ⊓ W : Submodule K (Fin 2 → K)) :=
      Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.1 h0)
    have h1 : U ⊓ W = U := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    have h2 : U ⊓ W = W := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
    exact h (h1.symm.trans h2)
  have hsup : U ⊔ W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hs := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hinf, finrank_bot, hU, hW] at hs
    rw [Module.finrank_fin_fun]
    omega
  exact ⟨disjoint_iff.2 hinf, codisjoint_iff.2 hsup⟩

/-- The claim `m5`. -/
theorem certificate :
    -- the safe case: `W` is contained in `U`
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (U W X : Submodule K V), W ≤ U →
      U ⊓ (W ⊔ X) = W ⊔ (U ⊓ X) ∧ W ⊔ (U ⊓ X) = (U ⊓ W) ⊔ (U ⊓ X)) ∧
    -- three different lines through 0 in the plane
    (∀ (K : Type*) [Field K] (U W X : Submodule K (Fin 2 → K)),
      Module.finrank K U = 1 → Module.finrank K W = 1 → Module.finrank K X = 1 →
      U ≠ W → U ≠ X → W ≠ X →
      U ⊓ (W ⊔ X) = U ∧ U ⊓ W = ⊥ ∧ U ⊓ X = ⊥ ∧ U ⊓ (W ⊔ X) ≠ (U ⊓ W) ⊔ (U ⊓ X)) ∧
    -- and there are three such lines over every field
    (∀ (K : Type*) [Field K], ∃ U W X : Submodule K (Fin 2 → K),
      Module.finrank K U = 1 ∧ Module.finrank K W = 1 ∧ Module.finrank K X = 1 ∧
      U ≠ W ∧ U ≠ X ∧ W ≠ X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ U W X h
    refine ⟨le_antisymm ?_ (sup_le (le_inf h le_sup_left) (inf_le_inf_left U le_sup_right)), ?_⟩
    · rintro u ⟨hu, hs⟩
      obtain ⟨w, hw, x, hx, rfl⟩ := Submodule.mem_sup.1 hs
      have hxU : x ∈ U := by simpa using sub_mem hu (h hw)
      exact Submodule.add_mem_sup hw ⟨hxU, hx⟩
    · rw [inf_eq_right.2 h]
  · intro K _ U W X hU hW hX hUW hUX hWX
    have h1 : U ⊓ (W ⊔ X) = U := by rw [(isCompl_of_lines hW hX hWX).sup_eq_top, inf_top_eq]
    have h2 := (isCompl_of_lines hU hW hUW).inf_eq_bot
    have h3 := (isCompl_of_lines hU hX hUX).inf_eq_bot
    refine ⟨h1, h2, h3, fun h => ?_⟩
    rw [h1, h2, h3, sup_bot_eq] at h
    rw [h, finrank_bot] at hU
    exact zero_ne_one hU
  · intro K _
    have hne : ∀ x y : Fin 2 → K, x 0 * y 1 ≠ x 1 * y 0 →
        Submodule.span K {x} ≠ Submodule.span K {y} := by
      intro x y hxy h
      have hx : x ∈ Submodule.span K {y} := h ▸ Submodule.mem_span_singleton_self x
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
      exact hxy (by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    refine ⟨Submodule.span K {![1, 0]}, Submodule.span K {![0, 1]}, Submodule.span K {![1, 1]},
      finrank_span_singleton fun h => ?_, finrank_span_singleton fun h => ?_,
      finrank_span_singleton fun h => ?_, hne _ _ ?_, hne _ _ ?_, hne _ _ ?_⟩
    · simpa using congrFun h 0
    · simpa using congrFun h 1
    · simpa using congrFun h 0
    all_goals simp

end Arche.Developments.WhatIsReached.Claim5

import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.TwentySevenTerms.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.det.unique.twenty-seven-terms`, stated in the opening
and in the section "Multiply out".

A triple of indices is a map `s : Fin 3 → Fin 3`, so the numbers 1, 2, 3 are written 0, 1, 2.
A triple has three different entries exactly when `s` is injective.
-/

/-- The claim `m1`. -/
theorem certificate :
    -- 27 triples; 6 have three different entries, and 21 have not
    (Fintype.card (Fin 3 → Fin 3) = 27 ∧
      (Finset.univ.filter fun s : Fin 3 → Fin 3 => Function.Injective s).card = 6 ∧
      (Finset.univ.filter fun s : Fin 3 → Fin 3 => ¬ Function.Injective s).card = 21) ∧
    -- the triples with three different entries are the permutations
    (∀ s : Fin 3 → Fin 3, Function.Injective s ↔ ∃ σ : Equiv.Perm (Fin 3), ⇑σ = s) ∧
    ∀ (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] (b : Module.Basis (Fin 3) R V),
      -- the values at the triples: 0 for the 21, a sign times one value for the 6
      (∀ w : V [⋀^Fin 3]→ₗ[R] R,
        (∀ s : Fin 3 → Fin 3, ¬ Function.Injective s → w ![b (s 0), b (s 1), b (s 2)] = 0) ∧
        (∀ σ : Equiv.Perm (Fin 3), w ![b (σ 0), b (σ 1), b (σ 2)] =
          ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * w ![b 0, b 1, b 2])) ∧
      -- one value decides the map
      (∀ w w' : V [⋀^Fin 3]→ₗ[R] R, w ![b 0, b 1, b 2] = w' ![b 0, b 1, b 2] → w = w') := by
  refine ⟨⟨by simp, by decide, by decide⟩, fun s => ⟨fun h => ?_, ?_⟩, ?_⟩
  · exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 h), rfl⟩
  · rintro ⟨σ, rfl⟩
    exact σ.injective
  · intro R V _ _ _ b
    have list (s : Fin 3 → Fin 3) : ![b (s 0), b (s 1), b (s 2)] = b ∘ s := by
      funext i; fin_cases i <;> rfl
    have list1 : ![b 0, b 1, b 2] = b := by funext i; fin_cases i <;> rfl
    refine ⟨fun w => ⟨fun s hs => ?_, fun σ => ?_⟩, fun w w' h => ?_⟩
    · rw [list]
      exact w.map_eq_zero_of_not_injective _ fun h => hs (Function.Injective.of_comp h)
    · rw [list, list1, w.map_perm, Units.smul_def, zsmul_eq_mul]
    · rw [list1] at h
      rw [w.eq_smul_basis_det b, w'.eq_smul_basis_det b, h]

end Arche.Developments.TwentySevenTerms.Claim1

import Arche.Lessons.CommutativeRings.Nakayama
import Arche.Lessons.CommutativeRings.FalseNakayama

namespace Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns1.Local

open Arche.Lessons.CommutativeRings Arche.Lessons.CommutativeRings.FalseNakayama IsLocalRing

noncomputable section

local instance : Module A ℚ := Module.compHom ℚ intoRat

/-- Elimination of generators in a local ring, and failure without finite generation
over the localization of the integers at (2). -/
theorem m3 :
    (∀ (R M : Type*) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
      [Module.Finite R M], maximalIdeal R • (⊤ : Submodule R M) = ⊤ → ∀ x : M, x = 0) ∧
    (∀ b : ℤ, b ∈ two.primeCompl ↔ Odd b) ∧
    (∀ J : Ideal A, J.IsMaximal ↔ J = Ideal.span {2}) ∧
    (∀ x : ℚ, ∃ y : ℚ, (2 : A) • y = x) ∧
    maximalIdeal A • (⊤ : Submodule A ℚ) = ⊤ ∧ Nontrivial ℚ ∧ ¬ Module.Finite A ℚ := by
  obtain ⟨odd, -, unique, full, nt, nf⟩ := FalseNakayama.witness
  refine ⟨?_, odd, unique, ?_, full, nt, nf⟩
  · intro R M _ _ _ _ _ h x
    have hs := (Nakayama.fewest (M := M) (ringJacobson_eq_maximalIdeal R).ge).1 h
    exact @Subsingleton.elim M hs x 0
  · intro x
    refine ⟨x / 2, ?_⟩
    change intoRat 2 * (x / 2) = x
    rw [map_ofNat]
    ring

end

/-- The pair 2, 3 in the additive integers, compared to any set generating the
unit ideal in a local ring. -/
theorem m4 :
    AddSubgroup.closure ({2, 3} : Set ℤ) = ⊤ ∧
    AddSubgroup.closure ({2} : Set ℤ) ≠ ⊤ ∧
    AddSubgroup.closure ({3} : Set ℤ) ≠ ⊤ ∧
    ∀ (R : Type*) [CommRing R] [IsLocalRing R] (s : Set R),
      Ideal.span s = ⊤ → ∃ x ∈ s, Ideal.span {x} = ⊤ := by
  have alone (n : ℤ) (h : ¬ n ∣ 1) : AddSubgroup.closure ({n} : Set ℤ) ≠ ⊤ := by
    intro ht
    have le : AddSubgroup.closure ({n} : Set ℤ) ≤ AddSubgroup.zmultiples n :=
      (AddSubgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr (Int.mem_zmultiples_iff.mpr dvd_rfl))
    rw [ht] at le
    exact h (Int.mem_zmultiples_iff.mp (le (show (1 : ℤ) ∈ (⊤ : AddSubgroup ℤ) from trivial)))
  refine ⟨?_, alone 2 (by decide), alone 3 (by decide), ?_⟩
  · let H := AddSubgroup.closure ({2, 3} : Set ℤ)
    have one : (1 : ℤ) ∈ H := by
      rw [show (1 : ℤ) = 3 - 2 by decide]
      exact H.sub_mem (AddSubgroup.subset_closure (by simp)) (AddSubgroup.subset_closure (by simp))
    apply eq_top_iff.mpr
    intro x _
    simpa using H.zsmul_mem one x
  · intro R _ _ s hs
    by_contra! h
    have le : Ideal.span s ≤ maximalIdeal R := Ideal.span_le.mpr fun x hx =>
      show ¬ IsUnit x from fun hu => h x hx (Ideal.span_singleton_eq_top.mpr hu)
    rw [hs] at le
    exact (inferInstance : (maximalIdeal R).IsMaximal).ne_top (top_unique le)

end Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns1.Local

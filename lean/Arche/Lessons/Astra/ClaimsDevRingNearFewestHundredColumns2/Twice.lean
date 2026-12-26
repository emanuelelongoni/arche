import Arche.Lessons.CommutativeRings.FalseNakayama

namespace Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns2.Twice
open Arche.Lessons.CommutativeRings.FalseNakayama IsLocalRing Submodule
noncomputable section

local instance : Module A ℚ := Module.compHom ℚ intoRat

def reduction : A →+* ZMod 8 :=
  IsLocalization.lift (M := two.primeCompl) (g := Int.castRingHom _) (by
    rintro ⟨z,hz⟩
    have hu : IsUnit (z.natAbs : ZMod (2^3)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by decide : 0 < 3)).mpr
        (fun h => hz (Ideal.mem_span_singleton.mpr (Int.natAbs_dvd_natAbs.mp h)))
    change IsUnit (z : ZMod (2^3))
    rcases Int.natAbs_eq z with e | e
    · exact (congrArg (fun y : ℤ => IsUnit (y : ZMod (2^3))) e).mpr (by simpa using hu)
    · exact (congrArg (fun y : ℤ => IsUnit (y : ZMod (2^3))) e).mpr (by simpa using hu))

local instance : Module A (ZMod 8) := Module.compHom (ZMod 8) reduction

/-- The submodule spanned by 1 is the image of the odd-denominator ring. -/
def imageR := A ∙ (1 : ℚ)
abbrev QmodR := ℚ ⧸ imageR

def divisible (M : Type*) [AddCommGroup M] := ∀ x : M, ∃ y : M, y + y = x

private theorem not_finite (M : Type*) [AddCommGroup M] [Module A M] [Nontrivial M]
    (h : divisible M) : ¬ Module.Finite A M := by
  intro fin
  have twoMem : (2 : A) ∈ maximalIdeal A := by
    rw [(witness.2.2.1 (maximalIdeal A)).mp inferInstance]
    exact Ideal.subset_span (by simp)
  have full : (⊤ : Submodule A M) ≤ maximalIdeal A • (⊤ : Submodule A M) := by
    intro x _
    obtain ⟨y, rfl⟩ := h x
    rw [← two_smul A y]
    exact smul_mem_smul twoMem (show y ∈ (⊤ : Submodule A M) from trivial)
  exact top_ne_bot (eq_bot_of_le_smul_of_le_jacobson _ _ fin.fg_top full
    (ringJacobson_eq_maximalIdeal A).ge)

theorem twice_itself :
    (∀ n : ℤ, n ∈ two.primeCompl ↔ Odd n) ∧
    (∀ q : ℚ, q ∈ imageR ↔ ∃ a : A, intoRat a = q) ∧
    (¬ divisible A) ∧ divisible ℚ ∧ (¬ divisible (ZMod 8)) ∧
    divisible QmodR ∧ divisible (ℕ → ℚ) ∧
    (¬ ∃ a : A, a + a = 1) ∧ (¬ ∃ a : ZMod 8, a + a = 1) ∧
    Module.Finite A A ∧ Module.Finite A (ZMod 8) ∧
    (¬ Module.Finite A ℚ) ∧ (¬ Module.Finite A QmodR) ∧ (¬ Module.Finite A (ℕ → ℚ)) := by
  have nA : ¬ ∃ a : A, a + a = 1 := by
    rintro ⟨a, ha⟩
    have e := (witness.2.2.1 (maximalIdeal A)).mp inferInstance
    exact (inferInstance : (maximalIdeal A).IsMaximal).ne_top
      (e.trans (Ideal.span_singleton_eq_top.mpr (isUnit_of_dvd_one ⟨a, by rw [two_mul, ha]⟩)))
  have n8 : ¬ ∃ a : ZMod 8, a + a = 1 := by decide
  have dq : divisible ℚ := fun x => ⟨x/2, by ring⟩
  have dr : divisible QmodR := by
    intro x
    obtain ⟨r,rfl⟩ := imageR.mkQ_surjective x
    exact ⟨imageR.mkQ (r/2), by rw [← map_add, show r/2+r/2=r by ring]⟩
  have ds : divisible (ℕ → ℚ) := fun x => ⟨fun i => x i/2, by funext i; simp⟩
  have proper : imageR ≠ ⊤ := by
    intro e
    exact witness.2.2.2.2.2 ⟨e ▸ (show imageR.FG from fg_span_singleton _)⟩
  have nt : Nontrivial QmodR := Submodule.Quotient.nontrivial_iff.mpr proper
  refine ⟨witness.1, ?_, fun h => nA (h 1), dq, fun h => n8 (h 1), dr, ds, nA, n8,
    inferInstance, inferInstance, witness.2.2.2.2.2, not_finite _ dr, not_finite _ ds⟩
  intro q
  rw [imageR, mem_span_singleton]
  change (∃ a : A, intoRat a * 1 = q) ↔ _
  simp

end
end Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns2.Twice

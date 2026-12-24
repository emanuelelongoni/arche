import Mathlib

namespace Arche.Lessons.CommutativeRings.FalseNakayama

open IsLocalization IsLocalRing
noncomputable section

def two : Ideal ℤ := Ideal.span {2}

instance : two.IsPrime := (Ideal.span_singleton_prime Int.prime_two.ne_zero).mpr Int.prime_two

abbrev A := Localization.AtPrime two

private lemma oddDen (b : ℤ) : b ∈ two.primeCompl ↔ Odd b := by
  change b ∉ Ideal.span ({2} : Set ℤ) ↔ _
  rw [Ideal.mem_span_singleton, ← even_iff_two_dvd, Int.not_even_iff_odd]

def intoRat : A →+* ℚ :=
  IsLocalization.lift (M := two.primeCompl) (g := Int.castRingHom ℚ) (by
    intro b
    have ne : b.val ≠ 0 := fun h => b.property (h.symm ▸ two.zero_mem)
    exact isUnit_iff_ne_zero.mpr (by simpa using ne))

local instance : Module A ℚ := Module.compHom ℚ intoRat

/-- ring.comm.false-nakayama.witness, odd denominators and the divisible module. -/
theorem witness :
    (∀ b : ℤ, b ∈ two.primeCompl ↔ Odd b) ∧
    (∀ a : ℤ, ∀ b : two.primeCompl, IsUnit (mk' A a b) ↔ Odd a) ∧
    (∀ J : Ideal A, J.IsMaximal ↔ J = Ideal.span {2}) ∧
    maximalIdeal A • (⊤ : Submodule A ℚ) = ⊤ ∧ Nontrivial ℚ ∧ ¬ Module.Finite A ℚ := by
  have units (a : ℤ) (b : two.primeCompl) :=
    (IsLocalization.AtPrime.isUnit_mk'_iff A two a b).trans (oddDen a)
  have gen : maximalIdeal A = Ideal.span {2} := by
    have e : Ideal.map (algebraMap ℤ A) (Ideal.span {2}) = maximalIdeal A :=
      Localization.AtPrime.map_eq_maximalIdeal (I := two)
    rw [Ideal.map_span, Set.image_singleton, map_ofNat] at e
    exact e.symm
  have unique (J : Ideal A) : J.IsMaximal ↔ J = Ideal.span {2} := by
    rw [← gen]
    exact ⟨eq_maximalIdeal, fun e => e.symm ▸ inferInstanceAs (maximalIdeal A).IsMaximal⟩
  have full : maximalIdeal A • (⊤ : Submodule A ℚ) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have mem : (2 : A) ∈ maximalIdeal A := gen.symm ▸ Ideal.subset_span (by simp)
    have e : (2 : A) • (x / 2) = x := by
      change intoRat 2 * (x / 2) = x
      rw [map_ofNat]
      ring
    exact e ▸ Submodule.smul_mem_smul mem (show x / 2 ∈ (⊤ : Submodule A ℚ) from trivial)
  refine ⟨oddDen, units, unique, full, inferInstance, fun fin => ?_⟩
  exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson _ _
    fin.fg_top full.ge (ringJacobson_eq_maximalIdeal A).ge)

/-- ring.comm.false-nakayama.witness, the nilpotent alternative in the remarks. -/
theorem nilpotent {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (nil : IsNilpotent I) (h : I • (⊤ : Submodule R M) = ⊤) :
    (⊤ : Submodule R M) = ⊥ := by
  have iter (n : ℕ) : I ^ n • (⊤ : Submodule R M) = ⊤ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, h, ih]
  obtain ⟨n, hn⟩ := nil
  simpa [hn] using (iter n).symm

end

end Arche.Lessons.CommutativeRings.FalseNakayama

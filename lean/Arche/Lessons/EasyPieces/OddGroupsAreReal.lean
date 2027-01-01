import Mathlib

/-! Certificate of `odd-groups-are-real`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.OddGroupsAreReal

theorem main : ∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L],
    Odd (Module.finrank ℚ L) → ∀ x : L, ∃ r : ℝ, (x : ℂ) = (r : ℂ) := by
  intro L _ _ hodd
  let c : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.restrictScalars ℚ Complex.conjAe
  let σ : L →ₐ[ℚ] ℂ := (c : ℂ →ₐ[ℚ] ℂ).comp L.val
  have hrange_eq : σ.fieldRange = L := by
    exact AlgHom.fieldRange_of_normal (F := ℚ) (K := ℂ) (E := L) σ
  have hmem : ∀ x : L, σ x ∈ L.toSubalgebra := by
    intro x
    change σ x ∈ L
    exact (le_of_eq hrange_eq) ⟨x, rfl⟩
  let φ : L →ₐ[ℚ] L := σ.codRestrict L.toSubalgebra hmem
  have hφinj : Function.Injective φ := by
    intro x y hxy
    apply RingHom.injective σ.toRingHom
    have hval : (↑(φ x) : ℂ) = (↑(φ y) : ℂ) :=
      congrArg (fun z : ↥L.toSubalgebra => (z : ℂ)) hxy
    exact hval
  have hφsurj : Function.Surjective φ := by
    exact LinearMap.surjective_of_injective (f := φ.toLinearMap) hφinj
  let τ : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
  have hτ_coe : ∀ x : L, (τ x : ℂ) = (starRingEnd ℂ) (x : ℂ) := by
    intro x
    change ((φ x : ↥L.toSubalgebra) : ℂ) = (starRingEnd ℂ) (x : ℂ)
    change σ x = (starRingEnd ℂ) (x : ℂ)
    simp [σ, c]
  have hτ2 : τ ^ 2 = 1 := by
    ext x
    rw [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply]
    rw [hτ_coe (τ x), hτ_coe x]
    simp
  have hτ_eq_one : τ = 1 := by
    by_contra hne
    have hord_ne : orderOf τ ≠ 1 := by
      simpa [orderOf_eq_one_iff] using hne
    have hord_dvd2 : orderOf τ ∣ 2 := (orderOf_dvd_iff_pow_eq_one).2 hτ2
    have hord_le : orderOf τ ≤ 2 := Nat.le_of_dvd (by decide) hord_dvd2
    have hord_pos : 0 < orderOf τ := orderOf_pos τ
    have hord_eq2 : orderOf τ = 2 := by
      interval_cases orderOf τ
      · exact False.elim (hord_ne rfl)
      · rfl
    have h2dvd : 2 ∣ Nat.card (L ≃ₐ[ℚ] L) := by
      rw [← hord_eq2]
      exact orderOf_dvd_natCard τ
    have hcard : Nat.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L :=
      IsGalois.card_aut_eq_finrank (F := ℚ) (E := L)
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := h2dvd
    omega
  intro x
  have hstar : (starRingEnd ℂ) (x : ℂ) = (x : ℂ) := by
    have h := hτ_coe x
    rw [hτ_eq_one] at h
    simpa using h.symm
  exact (Complex.conj_eq_iff_real).mp hstar

end Arche.Lessons.EasyPieces.OddGroupsAreReal

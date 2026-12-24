import Mathlib

namespace Arche.Lessons.CommutativeRings.FractionsExact

open LocalizedModule
variable {R : Type*} [CommRing R] (S : Submonoid R)
variable {A B C : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

private lemma middle (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : Function.Exact f g) :
    Function.Exact (LocalizedModule.map S f) (LocalizedModule.map S g) := by
  have comp (x : LocalizedModule S A) :
      LocalizedModule.map S g (LocalizedModule.map S f x) = 0 := by
    refine induction_on (fun a s => ?_) x
    rw [map_mk, map_mk, (h (f a)).mpr ⟨a, rfl⟩, zero_mk]
  intro y
  refine ⟨?_, by rintro ⟨x, rfl⟩; exact comp x⟩
  refine induction_on (fun b s hy => ?_) y
  rw [map_mk, ← zero_mk 1, mk_eq, one_smul, smul_zero] at hy
  obtain ⟨u, hu⟩ := hy
  have killed : g (u • b) = 0 := by
    rw [Submonoid.smul_def, map_smul]
    simpa [Submonoid.smul_def] using hu
  obtain ⟨a, ha⟩ := (h _).mp killed
  exact ⟨mk a (u * s), by rw [map_mk, ha, mk_cancel_common_left]⟩

/-- ring.comm.fractions-exact.proof, including both ends of the short exact sequence. -/
theorem fractions (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : Function.Exact f g) :
    Function.Exact (LocalizedModule.map S f) (LocalizedModule.map S g) ∧
    ∀ N : Submodule R B, Function.Injective (LocalizedModule.map S N.subtype) ∧
      Nonempty (LocalizedModule S (B ⧸ N) ≃ₗ[Localization S]
        (LocalizedModule S B ⧸ (LocalizedModule.map S N.subtype).range)) := by
  refine ⟨middle S f g h, fun N => ?_⟩
  have left := (middle S (0 : N →ₗ[R] N) N.subtype
    (LinearMap.exact_iff.mpr (by simp))).linearMap_ker_eq
  have mid := (middle S N.subtype N.mkQ (LinearMap.exact_subtype_mkQ N)).linearMap_ker_eq
  have right := (middle S N.mkQ (0 : (B ⧸ N) →ₗ[R] (B ⧸ N))
    (LinearMap.exact_iff.mpr (by rw [LinearMap.ker_zero,
      LinearMap.range_eq_top.mpr N.mkQ_surjective]))).linearMap_ker_eq
  rw [map_zero, LinearMap.ker_zero] at right
  refine ⟨LinearMap.ker_eq_bot.mp (by simpa using left), ?_⟩
  rw [← mid]
  exact ⟨((LocalizedModule.map S N.mkQ).quotKerEquivOfSurjective
    (LinearMap.range_eq_top.mp right.symm)).symm⟩

end Arche.Lessons.CommutativeRings.FractionsExact

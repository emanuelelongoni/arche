import Mathlib

namespace Arche.Lessons.CommutativeRings.FalseAvoidance

open MvPolynomial

/-- ring.comm.false-avoidance.witness -/
theorem plane (K : Type*) [Field K] :
    let A := MvPolynomial Bool K
    let I : Ideal A := Ideal.span {X false, X true}
    (∀ h : A, Irreducible h → (Ideal.span {h}).IsPrime) ∧
    (∀ f ∈ I, ∃ h : A, Irreducible h ∧ f ∈ Ideal.span {h}) ∧
    ∀ h : A, Irreducible h → ¬ I ≤ Ideal.span {h} := by
  intro A I
  have px : Prime (X false : MvPolynomial Bool K) := prime_X
  refine ⟨fun h hh => (Ideal.span_singleton_prime hh.ne_zero).mpr hh.prime, ?_, ?_⟩
  · intro f hf
    by_cases hz : f = 0
    · exact ⟨X false, px.irreducible, hz.symm ▸ (Ideal.span {X false} : Ideal A).zero_mem⟩
    have hk : I ≤ RingHom.ker (constantCoeff : MvPolynomial Bool K →+* K) := by
      apply Ideal.span_le.mpr
      rintro g (rfl | hg)
      · exact constantCoeff_X K false
      · obtain rfl := Set.mem_singleton_iff.mp hg
        exact constantCoeff_X K true
    have nu : ¬ IsUnit f := by
      intro hu
      exact (hu.map constantCoeff).ne_zero (RingHom.mem_ker.mp (hk hf))
    obtain ⟨h, irr, hd⟩ := WfDvdMonoid.exists_irreducible_factor nu hz
    exact ⟨h, irr, Ideal.mem_span_singleton.mpr hd⟩
  · intro h irr sub
    have hx : h ∣ X false := Ideal.mem_span_singleton.mp (sub (Ideal.subset_span (by simp)))
    have hy : h ∣ X true := Ideal.mem_span_singleton.mp (sub (Ideal.subset_span (by simp)))
    have bad := (irr.associated_of_dvd px.irreducible hx).symm.dvd.trans hy
    exact Bool.false_ne_true (X_dvd_X.mp bad)

end Arche.Lessons.CommutativeRings.FalseAvoidance

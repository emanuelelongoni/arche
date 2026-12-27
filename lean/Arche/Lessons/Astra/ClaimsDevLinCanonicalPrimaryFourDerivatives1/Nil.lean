import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Nilpotent.Basic

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Nil
open Module

/-- Only D needs an eigenbasis. The difference of the two commuting
nilpotents acts on each basis vector by the scalar μ - l, necessarily zero. -/
theorem certificate (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (∀ A B : End K V, Commute A B → IsNilpotent A → IsNilpotent B →
      IsNilpotent (A - B)) ∧
    ∀ (T D N : End K V) (l : K), IsNilpotent (T - l • (1 : End K V)) →
      T = D + N → Commute D N → IsNilpotent N →
      ∀ (ι : Type*) (b : Basis ι K V), (∀ i, ∃ μ : K, D (b i) = μ • b i) →
      D = l • (1 : End K V) := by
  refine ⟨fun _ _ h => h.isNilpotent_sub, ?_⟩
  intro T D N l ht eq comm hn ι b diag
  have ct : Commute T N := eq.symm ▸ comm.add_left (Commute.refl N)
  have cs := ct.sub_left ((Commute.one_left N).smul_left l)
  have nil : IsNilpotent (D - l • (1 : End K V)) := by
    have h := cs.isNilpotent_sub ht hn
    rwa [eq, sub_right_comm, add_sub_cancel_right] at h
  apply b.ext
  intro i
  obtain ⟨μ, hμ⟩ := diag i
  have hv : (D - l • (1 : End K V) : End K V).HasEigenvector (μ - l) (b i) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, b.ne_zero i⟩
    simp [hμ, sub_smul]
  obtain ⟨n, hn⟩ := nil
  have zero : (μ - l) ^ n = 0 := by
    simpa [hn, b.ne_zero i, eq_comm (a := (0 : V))] using hv.pow_apply n
  have e : μ = l := sub_eq_zero.mp (eq_zero_of_pow_eq_zero zero)
  simp [hμ, e]

end Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Nil

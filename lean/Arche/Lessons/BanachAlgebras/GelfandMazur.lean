import Arche.Lessons.BanachAlgebras.SpectrumRoots

/-!
A complex Banach algebra in which one can divide consists of the complex numbers.
-/

namespace Arche.Lessons.BanachAlgebras.GelfandMazur

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

/-- ana.banach-algebras.gelfand-mazur.proof. If every nonzero element is invertible, every
element is a multiple of `1`: for a spectral value `l` of `a` the element `l - a` is not
invertible, so it is `0`. -/
theorem gelfandMazur (h : ∀ a : A, a ≠ 0 → IsUnit a) (a : A) : ∃ l : ℂ, a = l • (1 : A) := by
  obtain ⟨l, hl⟩ := (SpectrumRoots.byRoots a).2.1
  have hzero : algebraMap ℂ A l - a = 0 := by
    by_contra hne
    exact hl (h _ hne)
  exact ⟨l, by rw [← Algebra.algebraMap_eq_smul_one, sub_eq_zero.1 hzero]⟩

end Arche.Lessons.BanachAlgebras.GelfandMazur

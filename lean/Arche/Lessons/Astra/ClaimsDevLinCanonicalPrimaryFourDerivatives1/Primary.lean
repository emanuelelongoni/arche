import Arche.Lessons.Operator.Coprime
import Arche.Lessons.CharPoly.Minimal

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Primary
open Polynomial Module LinearMap Finset
open Arche.Lessons.Operator.Coprime

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (T : End K V)

/-- The characteristic polynomial on the kernel of f(T) divides a power of f. -/
private lemma on_piece (f : K[X]) :
    (T.restrict (stable T f)).charpoly ∣ f ^ finrank K (piece T f) := by
  let S := T.restrict (stable T f)
  let b := Module.finBasis K (piece T f)
  have div := (CharPoly.Minimal.minimal (LinearMap.toMatrix b b S)).2.1
  rw [charpoly_toMatrix, minpoly_toMatrix] at div
  refine div.trans (pow_dvd_pow_of_dvd ?_ _)
  apply minpoly.dvd
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [restricted]
  exact x.property

/-- Separate one prime power from all other factors. The second restriction
contributes no copy of p to the product of characteristic polynomials. -/
theorem dimension {p g : K[X]} {e : ℕ} (hm : p.Monic) (hi : Irreducible p)
    (co : IsCoprime p g) (zero : aeval T (p ^ e * g) = 0) :
    finrank K (ker ((aeval T p) ^ e)) = p.natDegree * multiplicity p T.charpoly := by
  have split := splitTwo T (co.pow_left : IsCoprime (p ^ e) g)
  have full : IsCompl (piece T (p ^ e)) (piece T g) :=
    ⟨split.2.1, codisjoint_iff.mpr (split.1.symm.trans (ker_eq_top.mpr zero))⟩
  have factor := charpoly_eq_charpoly_restrict_mul_of_isCompl (f := T) full
    (stable T (p ^ e)) (stable T g)
  have div := on_piece T (p ^ e)
  rw [← pow_mul] at div
  obtain ⟨k, _, hk⟩ := (dvd_prime_pow hi.prime _).mp div
  have power := eq_of_monic_of_associated (T.restrict (stable T (p ^ e))).charpoly_monic
    (hm.pow k) hk
  have rest : ¬ p ∣ (T.restrict (stable T g)).charpoly :=
    fun d => hi.coprime_iff_not_dvd.mp co (hi.prime.dvd_of_dvd_pow (d.trans (on_piece T g)))
  have mult : multiplicity p T.charpoly = k := by
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [factor, power, emultiplicity_mul hi.prime, emultiplicity_eq_zero.mpr rest,
      add_zero, emultiplicity_pow_self_of_prime hi.prime]
  have deg := congrArg natDegree power
  rw [charpoly_natDegree, natDegree_pow] at deg
  rw [mult, mul_comm, ← map_pow]
  exact deg

theorem certificate {ι : Type*} [Fintype ι] (p : ι → K[X]) (e : ι → ℕ)
    (hin : Function.Injective p) (hm : ∀ i, (p i).Monic) (hi : ∀ i, Irreducible (p i))
    (hmin : minpoly K T = ∏ j, p j ^ e j) (i : ι) :
    finrank K (ker ((aeval T (p i)) ^ e i)) =
      (p i).natDegree * multiplicity (p i) T.charpoly := by
  classical
  let q := fun j => p j ^ e j
  apply dimension T (g := ∏ j ∈ univ.erase i, q j) (hm i) (hi i)
  · apply IsCoprime.prod_right
    intro j hj
    have ne := (mem_erase.mp hj).1
    have co : IsCoprime (p i) (p j) := (hi i).coprime_iff_not_dvd.mpr fun d =>
      ne.symm (hin (eq_of_monic_of_associated (hm i) (hm j)
        (((hi i).dvd_irreducible_iff_associated (hi j)).mp d)))
    exact co.pow_right
  · rw [mul_prod_erase _ q (mem_univ i), ← hmin, minpoly.aeval]

end Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives1.Primary

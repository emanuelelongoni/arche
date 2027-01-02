import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Density
import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Forms
import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Lengths

/-! nt.dedekind-zeta.class-primes.proof. A prime ideal in every class of an imaginary
quadratic field, with prime norm, and the two applications. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.ClassPrimes

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared Primes
open Arche.Lessons.QuadraticIdeals.Forms (Form)
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


/-- A check on the convention for the middle coefficient, ordering of variables and
positivity in the represented-prime predicates. The discriminant is -23. -/
example : (2,1) ∈ Forms.PrimePairs (D := -23) ⟨2,1,3,by decide,by decide⟩ := by
  exact ⟨13, by decide, by decide⟩

/-- All three conclusions for degree two and negative field discriminant. The class
size is the ordinary ideal class number. A form consists of arbitrary integers a,b,c
with a positive and b²-4ac equal to the discriminant. In the last clause either product
of irreducibles may include a unit. -/
theorem class_primes (K : Type*) [Field K] [NumberField K]
    (h₂ : finrank ℚ K = 2) (hD : discr K < 0) :
    (∀ c : Cl K, HasDensity (good c) (1 / (classNumber K : ℝ)) ∧ (good c).Infinite) ∧
    (∀ f : Form (discr K), (Forms.PrimeValues f).Infinite ∧ (Forms.PrimePairs f).Infinite) ∧
    (classNumber K ≤ 2 ↔ Lengths.EqualLengths K) := by
  have ha := Density.in_class h₂ hD
  have h (c : Cl K) := (ha c).2
  exact ⟨ha, Forms.forms h₂ hD h, Lengths.lengths h⟩

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.ClassPrimes

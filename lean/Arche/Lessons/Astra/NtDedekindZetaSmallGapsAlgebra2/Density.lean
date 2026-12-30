import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Powers
import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.ClassPrimes

/-! Use the ring of integers of the fraction field, carrying both norms and classes to ℤ[√−14]. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Density

open Ideal
open Arche.Lessons.QuadraticIdeals.Forms (Form eval equivalent)
open Arche.Lessons.GenusTheory SharedForms TwoDiscriminants
open Arche.Lessons.GenusTheory.Shared (R nm Belongs absNorm_elem norm_coord lattice)
open scoped nonZeroDivisors
open Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Shared

set_option maxHeartbeats 600000

open NumberField Module Powers
open Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1

abbrev K := FractionRing O

lemma degree_aux (L : Type) [Field L] [CharZero L] [Algebra O L] [IsFractionRing O L] :
    finrank ℚ L = 2 := by
  rw [IsFractionRing.finrank_eq ℤ ℚ O L]
  exact QuadraticAlgebra.finrank_eq_two _ _

lemma degree : finrank ℚ K = 2 := degree_aux K

instance field56 : NumberField K where
  to_finiteDimensional := Module.finite_of_finrank_pos (by rw [degree]; decide)

def model : 𝓞 K ≃+* O := RingOfIntegers.equiv O

lemma disc : discr K = -56 := by
  rw [NumberField.QuadraticField.discr_eq_quadraticAlgebra_discr model]
  decide

lemma number : classNumber K = 4 := by
  rw [classNumber, ← Nat.card_eq_fintype_card,
    Nat.card_congr (ClassGroup.mulEquiv model).toEquiv]
  exact card56

open Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Shared (Pr good pc)
open Arche.Lessons.DedekindZeta

def row (d : C) : Set (Pr K) :=
  {T | cl (Model.image model (Euler.toIdeal T)) = d ∧
       (size (Model.image model (Euler.toIdeal T))).Prime}

lemma transport (d : C) : row d = good ((ClassGroup.mulEquiv model).symm d) := by
  ext T
  simp only [row, good, Set.mem_ofPred_eq, cl, size, Model.image_class, Model.image_norm,
    MulEquiv.eq_symm_apply]
  rfl

lemma densities (d : C) : Primes.HasDensity (row d) (1 / 4) ∧ (row d).Infinite := by
  rw [transport]
  have h := (ClassPrimes.class_primes K degree (by rw [disc]; decide)).1
    ((ClassGroup.mulEquiv model).symm d)
  simpa only [number, Nat.cast_ofNat] using h

/-- Infinitely many distinct rational primes, even when both ideals over a prime
lie in the same class. -/
lemma primes (d : C) : {p : ℕ | occurs p d}.Infinite := by
  intro hf
  obtain ⟨M, hM⟩ := hf.bddAbove
  apply (densities d).2
  refine (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le M).subset ?_
  intro T ht
  let I := Model.image model (Euler.toIdeal T)
  have he : size I = Euler.N T := Model.image_norm _ _
  have hn : (size I).Prime := ht.2
  apply hM (show occurs (Euler.N T) d from ?_)
  exact ⟨he ▸ hn, I, prime_of_norm hn rfl, he, ht.1⟩

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Density

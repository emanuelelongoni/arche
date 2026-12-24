import Arche.Lessons.TruthInStructures.Ax
import Arche.Lessons.TruthInStructures.ClosedFields

namespace Arche.Lessons.TypesOfModels.AxTransfer
open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field MvPolynomial Finset
open Arche.Lessons.TruthInStructures

/-- Step 1. The sentence `φ_{n,d}` says in a field that every injective map given by polynomials
of degree at most `d` is surjective. -/
theorem sentence (n d : ℕ) : ∃ φ : Language.ring.Sentence,
    ∀ (K : Type*) [Field K] [CompatibleRing K], K ⊨ φ ↔
      ∀ f : Fin n → MvPolynomial (Fin n) K, (∀ i, (f i).totalDegree ≤ d) →
        Function.Injective (Ax.runMap f) → Function.Surjective (Ax.runMap f) :=
  ⟨Ax.assertion n d, fun K _ _ => Ax.meaning K n d⟩

/-- Step 2. The sentence is true in the algebraic closure of the field with `p` elements: the
coefficients and the coordinates of the target lie in a finite field. -/
theorem closure (n d p : ℕ) [Fact p.Prime] [CompatibleRing (AlgebraicClosure (ZMod p))] :
    AlgebraicClosure (ZMod p) ⊨ Ax.assertion n d :=
  (Ax.meaning _ n d).mpr fun f _ => Ax.overFiniteBase (ZMod p) _ f

/-- Step 3, positive characteristic, by completeness of the theory of closed fields. -/
theorem positive (n d p : ℕ) (hp : p.Prime) : Theory.ACF p ⊨ᵇ Ax.assertion n d := by
  have : Fact p.Prime := ⟨hp⟩
  let _ := compatibleRingOfRing (AlgebraicClosure (ZMod p))
  exact ((ClosedFields.complete (Or.inl hp)).realize_sentence_iff _
    (AlgebraicClosure (ZMod p))).mp (closure n d p)

/-- Step 3, first the complex numbers and then every closed field of characteristic zero. -/
theorem zero (n d : ℕ) : Theory.ACF 0 ⊨ᵇ Ax.assertion n d := by
  let _ := compatibleRingOfRing ℂ
  have complex : ℂ ⊨ Ax.assertion n d := by
    refine (ClosedFields.transfer _).1.mpr ?_
    refine (Set.infinite_univ (α := Nat.Primes)).mono fun p _ => ?_
    exact positive n d p p.property
  exact ((ClosedFields.complete (Or.inr rfl)).realize_sentence_iff _ ℂ).mp complex

/-- logic.types.ax.proof-by-transfer, for every algebraically closed field. -/
theorem surjective {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) k)
    (inj : Function.Injective fun (x : Fin n → k) i => eval x (f i)) :
    Function.Surjective fun (x : Fin n → k) i => eval x (f i) := by
  let d := univ.sup fun i => (f i).totalDegree
  let _ := compatibleRingOfRing k
  have true_in_k : k ⊨ Ax.assertion n d := by
    obtain ⟨p, hp⟩ := CharP.exists k
    rcases CharP.char_is_prime_or_zero k p with h | rfl
    · exact ((ClosedFields.complete (Or.inl h)).realize_sentence_iff _ k).mpr (positive n d p h)
    · exact ((ClosedFields.complete (Or.inr rfl)).realize_sentence_iff _ k).mpr (zero n d)
  exact (Ax.meaning k n d).mp true_in_k f
    (fun i => le_sup (f := fun j => (f j).totalDegree) (mem_univ i)) inj

end Arche.Lessons.TypesOfModels.AxTransfer

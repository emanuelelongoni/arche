import Mathlib

namespace Arche.Lessons.TruthInStructures.Ax
open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field MvPolynomial Finset

noncomputable section
variable {n : ℕ}

def monomials (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finsupp.finite_of_degree_le d).toFinset

lemma bounded {K : Type*} [Field K] (f : MvPolynomial (Fin n) K) (d : ℕ) :
    f.support ⊆ monomials n d ↔ f.totalDegree ≤ d := by
  simp only [monomials, Finset.subset_iff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    totalDegree, Finset.sup_le_iff]
  rfl

-- The definable domain is the whole affine space, with no parameters.
def assertion (n d : ℕ) : Language.ring.Sentence :=
  genericPolyMapSurjOnOfInjOn (⊤ : Language.ring.Formula (Empty ⊕ Fin n))
    (fun _ => monomials n d)

def runMap {K : Type*} [Field K] (f : Fin n → MvPolynomial (Fin n) K)
    (x : Fin n → K) (i : Fin n) := eval x (f i)

lemma meaning (K : Type*) [Field K] [CompatibleRing K] (n d : ℕ) :
    K ⊨ assertion n d ↔ ∀ f : Fin n → MvPolynomial (Fin n) K,
      (∀ i, (f i).totalDegree ≤ d) →
      Function.Injective (runMap f) → Function.Surjective (runMap f) := by
  unfold assertion
  rw [realize_genericPolyMapSurjOnOfInjOn]
  simp [bounded, Set.injOn_univ, Set.surjOn_univ]
  rfl

lemma overFiniteBase (P K : Type*) [Field P] [Finite P] [Field K] [Algebra P K]
    [alg : Algebra.IsAlgebraic P K] (f : Fin n → MvPolynomial (Fin n) K)
    (inj : Function.Injective (runMap f)) : Function.Surjective (runMap f) := by
  classical
  intro z
  let coeffs := univ.biUnion fun i => (f i).support.image (f i).coeff
  let s := coeffs ∪ univ.image z
  let k := Algebra.adjoin P (s : Set K)
  have hz (i : Fin n) : z i ∈ k :=
    Algebra.subset_adjoin (mem_union_right _ (mem_image_of_mem z (mem_univ i)))
  have hc (i : Fin n) (a : Fin n →₀ ℕ) (ha : a ∈ (f i).support) : (f i).coeff a ∈ k :=
    Algebra.subset_adjoin (mem_union_left _
      (mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ ha⟩))
  have := isNoetherian_adjoin_finset s (fun a _ => isAlgebraic_iff_isIntegral.mp
    (alg.isAlgebraic a))
  have : Finite k := Module.finite_of_finite P
  let inc : (Fin n → k) → Fin n → K := fun x j => x j
  let g : (Fin n → k) → Fin n → k := fun x i =>
    ⟨runMap f (inc x) i, eval_mem (hc i) (fun j => (x j).property)⟩
  have one : Function.Injective g := by
    intro x y he
    have eq : inc x = inc y := inj (congrArg inc he)
    exact funext fun i => Subtype.ext (congrFun eq i)
  have onto := Finite.injective_iff_surjective.mp one
  obtain ⟨x, hx⟩ := onto (fun i => ⟨z i, hz i⟩)
  exact ⟨inc x, congrArg inc hx⟩

lemma primeCase (n d : ℕ) (p : Nat.Primes) : Theory.ACF p ⊨ᵇ assertion n d := by
  have : Fact (Nat.Prime p.val) := ⟨p.property⟩
  let _ := compatibleRingOfRing (AlgebraicClosure (ZMod p.val))
  rw [← (ACF_isComplete (Or.inl p.property)).realize_sentence_iff _
    (AlgebraicClosure (ZMod p.val)), meaning]
  intro f _
  exact overFiniteBase (ZMod p.val) _ f

/-- logic.models.ax.proof. Transfer the bounded sentence, then specialise to the map. -/
theorem onto (f : Fin n → MvPolynomial (Fin n) ℂ)
    (inj : Function.Injective (runMap f)) : Function.Surjective (runMap f) := by
  let d := univ.sup fun i => (f i).totalDegree
  have allp := primeCase n d
  have zero : Theory.ACF 0 ⊨ᵇ assertion n d := by
    rw [ACF_zero_realize_iff_infinite_ACF_prime_realize]
    exact (Set.infinite_univ (α := Nat.Primes)).mono (fun p _ => allp p)
  let _ := compatibleRingOfRing ℂ
  rw [← (ACF_isComplete (Or.inr rfl)).realize_sentence_iff _ ℂ, meaning] at zero
  exact zero f (fun i => le_sup (f := fun j => (f j).totalDegree) (mem_univ i)) inj

/-- logic.models.ax.proof, the complex squaring counterexample in the remarks. -/
theorem square : Function.Surjective (fun z : ℂ => z ^ 2) ∧
    ¬ Function.Injective (fun z : ℂ => z ^ 2) := by
  constructor
  · intro z
    exact IsAlgClosed.exists_pow_nat_eq z zero_lt_two
  · intro h
    have eq := h (a₁ := (1 : ℂ)) (a₂ := -1) (by norm_num)
    norm_num at eq

end
end Arche.Lessons.TruthInStructures.Ax

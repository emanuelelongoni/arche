import Arche.Lessons.GroupProofs.ProductsDirect2.Shared
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Defs

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsDirect2.AbelianCoproduct

open Shared

variable {I : Type*} [DecidableEq I] (A : I → Type*) [∀ i, AddCommGroup (A i)]

/-- The coordinate embedding of `A i` into the direct sum. -/
def incl (i : I) : A i →+ directSumAdd A where
  toFun a := ⟨Pi.single i a, (Set.finite_singleton i).subset fun j hj => by
    by_contra h
    exact hj (Pi.single_eq_of_ne h a)⟩
  map_zero' := Subtype.ext (Pi.single_zero i)
  map_add' a b := Subtype.ext (Pi.single_add i a b)

theorem incl_apply (i j : I) (a : A i) : (incl A i a).1 j = (Pi.single i a : ∀ j, A j) j := rfl

/-- An element of the direct sum is the finite sum of its coordinates. -/
theorem eq_sum_incl (f : directSumAdd A) : f = ∑ i ∈ f.2.toFinset, incl A i (f.1 i) := by
  apply Subtype.ext
  funext j
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  simp only [incl_apply]
  rw [Finset.sum_pi_single]
  split_ifs with h
  · rfl
  · by_contra hj
    exact h ((Set.Finite.mem_toFinset _).mpr hj)

variable {A} {B : Type*} [AddCommGroup B]

omit [DecidableEq I] in
/-- The sum over the support may be taken over any finite set that contains the support. -/
theorem sum_support (φ : ∀ i, A i →+ B) (f : directSumAdd A) (S : Finset I)
    (hS : f.2.toFinset ⊆ S) :
    ∑ i ∈ f.2.toFinset, φ i (f.1 i) = ∑ i ∈ S, φ i (f.1 i) := by
  refine Finset.sum_subset hS fun i _ hi => ?_
  have zero : f.1 i = 0 := by
    by_contra h
    exact hi ((Set.Finite.mem_toFinset _).mpr h)
  rw [zero, map_zero]

/-- The homomorphism `f ↦ ∑ φ i (f i)`, the sum over the support of `f`. -/
noncomputable def assemble (φ : ∀ i, A i →+ B) : directSumAdd A →+ B where
  toFun f := ∑ i ∈ f.2.toFinset, φ i (f.1 i)
  map_zero' := Finset.sum_eq_zero fun i _ => map_zero (φ i)
  map_add' f g := by
    let S := f.2.toFinset ∪ g.2.toFinset ∪ (f + g).2.toFinset
    rw [sum_support φ (f + g) S Finset.subset_union_right,
      sum_support φ f S (Finset.subset_union_left.trans Finset.subset_union_left),
      sum_support φ g S (Finset.subset_union_right.trans Finset.subset_union_left),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => map_add (φ i) (f.1 i) (g.1 i)

theorem assemble_incl (φ : ∀ i, A i →+ B) (i : I) : (assemble φ).comp (incl A i) = φ i := by
  ext a
  change ∑ j ∈ (incl A i a).2.toFinset, φ j ((incl A i a).1 j) = φ i a
  have inside : (incl A i a).2.toFinset ⊆ {i} := by
    intro j hj
    rw [Finset.mem_singleton]
    by_contra h
    exact (Set.Finite.mem_toFinset _).mp hj (Pi.single_eq_of_ne h a)
  rw [sum_support φ (incl A i a) {i} inside, Finset.sum_singleton, incl_apply, Pi.single_eq_same]

/-- A homomorphism on the direct sum is given by the finite sum of its values on coordinates. -/
theorem formula (φ : ∀ i, A i →+ B) (ψ : directSumAdd A →+ B)
    (hψ : ∀ i, ψ.comp (incl A i) = φ i) (f : directSumAdd A) :
    ψ f = ∑ i ∈ f.2.toFinset, φ i (f.1 i) := by
  conv_lhs => rw [eq_sum_incl A f, map_sum]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hψ i) (f.1 i)

variable (A B)

/-- The map `Φ : φ ↦ (φ ∘ ι i) i`. It is additive for pointwise addition of homomorphisms. -/
def restrict : (directSumAdd A →+ B) →+ (∀ i, A i →+ B) where
  toFun φ i := φ.comp (incl A i)
  map_zero' := rfl
  map_add' _ _ := rfl

variable {A B}

omit [DecidableEq I] in
/-- If infinitely many `A i` are non-trivial, the direct sum is not the whole product. -/
theorem directSum_ne_top (inf : {i | Nontrivial (A i)}.Infinite) : directSumAdd A ≠ ⊤ := by
  classical
  intro top
  have pick (i : I) : ∃ a : A i, Nontrivial (A i) → a ≠ 0 := by
    by_cases h : Nontrivial (A i)
    · obtain ⟨a, ha⟩ := exists_ne (0 : A i)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose a ha using pick
  have mem : a ∈ directSumAdd A := by rw [top]; trivial
  exact inf (mem.subset fun i hi => ha i hi)

/-- `grp.products.coproduct-of-abelian-groups.proof-finite-sums-of-images`: the direct sum is the
coproduct of abelian groups, `Φ` is an isomorphism of groups, and the full product is not a coproduct
when infinitely many `A i` are non-trivial. -/
theorem abelian_coproduct :
    -- existence, uniqueness and the formula
    (∀ φ : ∀ i, A i →+ B, ∃ ψ : directSumAdd A →+ B,
      (∀ i, ψ.comp (incl A i) = φ i) ∧
      (∀ f, ψ f = ∑ i ∈ f.2.toFinset, φ i (f.1 i)) ∧
      ∀ ψ' : directSumAdd A →+ B, (∀ i, ψ'.comp (incl A i) = φ i) → ψ' = ψ) ∧
    -- `Φ` is a bijective homomorphism for the pointwise addition
    (∀ (φ ψ : directSumAdd A →+ B) (f : directSumAdd A), (φ + ψ) f = φ f + ψ f) ∧
    (∀ (φ : directSumAdd A →+ B) (i : I), restrict A B φ i = φ.comp (incl A i)) ∧
    Function.Bijective (restrict A B) ∧
    -- uniqueness fails for the product: the quotient map by the direct sum and the zero map
    ({i | Nontrivial (A i)}.Infinite →
      (∀ i, (QuotientAddGroup.mk' (directSumAdd A)).comp (AddMonoidHom.single A i) = 0) ∧
      QuotientAddGroup.mk' (directSumAdd A) ≠ 0) := by
  have unique (φ : ∀ i, A i →+ B) (ψ : directSumAdd A →+ B)
      (hψ : ∀ i, ψ.comp (incl A i) = φ i) : ψ = assemble φ :=
    AddMonoidHom.ext fun f => formula φ ψ hψ f
  refine ⟨fun φ => ⟨assemble φ, assemble_incl φ, fun _ => rfl, unique φ⟩, fun _ _ _ => rfl,
    fun _ _ => rfl, ⟨fun φ ψ h => ?_, fun φ => ⟨assemble φ, funext (assemble_incl φ)⟩⟩,
    fun inf => ⟨fun i => ?_, fun zero => directSum_ne_top inf ?_⟩⟩
  · exact (unique _ φ fun _ => rfl).trans (unique _ ψ fun i => (congrFun h i).symm).symm
  · ext a
    exact (QuotientAddGroup.eq_zero_iff _).mpr (incl A i a).2
  · rw [eq_top_iff]
    intro f _
    exact (QuotientAddGroup.eq_zero_iff f).mp (DFunLike.congr_fun zero f)

end Arche.Lessons.GroupProofs.ProductsDirect2.AbelianCoproduct

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic

namespace Arche.Lessons.MissingAlgebra.Linear.BasisSize
open Module

universe u v w
variable {K : Type*} {V : Type w} [Field K] [AddCommGroup V] [Module K V]

/-- The finite set of the indices that `b i` needs in the basis `c`. -/
noncomputable def needed {I : Type u} {J : Type v} (b : Basis I K V) (c : Basis J K V) (i : I) : Finset J :=
  (c.repr (b i)).support

/-- Step 1. The finite case, which the prose cites. -/
lemma finiteCase {I : Type u} {J : Type v} (b : Basis I K V) (c : Basis J K V) [Finite I] :
    Nonempty (I ≃ J) := by
  have : Module.Finite K V := Module.Finite.of_basis b
  have : Finite J := Module.Finite.finite_basis c
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  exact ⟨Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis c))⟩

/-- Step 2. Every index of the second basis is needed by some vector of the first. -/
lemma covered {I : Type u} {J : Type v} (b : Basis I K V) (c : Basis J K V) (j : J) :
    ∃ i, j ∈ needed b c i := by
  by_contra no
  push Not at no
  -- Every `b i`, hence every vector, is a combination of the `c k` with `k ≠ j`.
  have each (i : I) : b i ∈ Submodule.span K (c '' {k | k ≠ j}) := by
    rw [← c.linearCombination_repr (b i), Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨k, fun e => no i (e ▸ hk), rfl⟩
  have all : c j ∈ Submodule.span K (c '' {k | k ≠ j}) := by
    have le : Submodule.span K (Set.range b) ≤ Submodule.span K (c '' {k | k ≠ j}) :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact each i)
    exact le (b.span_eq ▸ Submodule.mem_top)
  -- This contradicts the independence of `c`.
  exact c.linearIndependent.notMem_span_image (s := {k | k ≠ j}) (fun h => h rfl) all

/-- Step 3, one inequality. An index `j` is determined by a pair `(i, m)`. -/
lemma embeds {I : Type u} {J : Type v} (b : Basis I K V) (c : Basis J K V) [Infinite I] :
    Nonempty (J ↪ I) := by
  classical
  choose i hi using covered b c
  let number (a : I) : needed b c a ≃ Fin (needed b c a).card := (needed b c a).equivFin
  let pair : J → I × ℕ := fun j => (i j, (number (i j) ⟨j, hi j⟩).val)
  have inj : Function.Injective pair := by
    intro j k h
    have key : ∀ (a a' : I) (x : needed b c a) (y : needed b c a'), a = a' →
        (number a x).val = (number a' y).val → x.val = y.val := by
      rintro a _ x y rfl h
      exact congrArg Subtype.val ((number a).injective (Fin.ext h))
    exact key _ _ ⟨j, hi j⟩ ⟨k, hi k⟩ (congrArg Prod.fst h) (congrArg Prod.snd h)
  have same : Nonempty (I × ℕ ≃ I) := by
    rw [← Cardinal.lift_mk_eq'.{u, u}]
    simp [Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk I)]
  exact ⟨(⟨pair, inj⟩ : J ↪ I × ℕ).trans same.some.toEmbedding⟩

/-- lin.further.basis-size.proof. Two bases of one vector space have index sets with a bijection
between them. The index sets may lie in different universes. -/
theorem basisSize {I : Type u} {J : Type v} (b : Basis I K V) (c : Basis J K V) :
    Nonempty (I ≃ J) := by
  -- Step 1.
  rcases finite_or_infinite I with _ | _
  · exact finiteCase b c
  rcases finite_or_infinite J with _ | _
  · exact ⟨(finiteCase c b).some.symm⟩
  -- Step 3, with the theorem of Cantor, Schröder and Bernstein.
  obtain ⟨f⟩ := embeds b c
  obtain ⟨g⟩ := embeds c b
  exact Function.Embedding.antisymm g f

/-- The remark in the statement: the zero space has only the empty basis. -/
theorem zeroSpace [Subsingleton V] {I : Type u} (b : Basis I K V) : IsEmpty I :=
  ⟨fun i => b.ne_zero i (Subsingleton.elim _ _)⟩

end Arche.Lessons.MissingAlgebra.Linear.BasisSize

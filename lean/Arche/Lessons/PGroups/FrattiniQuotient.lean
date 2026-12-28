import Arche.Lessons.LieRings.MaximalClass
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The Frattini quotient of a finite p-group as a vector space

Shared by the certificates of the basis theorem and of the central products of extraspecial groups:
the two inclusions of `Φ(G) = G^p G'`, and the structure of a vector space on `G/Φ(G)`.
-/

namespace Arche.Lessons.PGroups.FrattiniQuotient

open Subgroup

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]

/-- The `p`-th powers of a finite `p`-group lie in every maximal subgroup. -/
theorem pow_mem_frattini [Finite G] (hG : IsPGroup p G) (x : G) : x ^ p ∈ frattini G := by
  have hn : Group.IsNilpotent G := hG.isNilpotent
  suffices H : ∀ M : Subgroup G, IsCoatom M → x ^ p ∈ M by
    simpa [frattini, Order.radical, mem_iInf] using H
  intro M hM
  have : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  rw [← hG.isCoatom_iff_index_eq_prime.1 hM]
  exact M.pow_index_mem x

/-- The commutators of a finite `p`-group lie in every maximal subgroup. -/
theorem commutator_le_frattini [Finite G] (hG : IsPGroup p G) : commutator G ≤ frattini G :=
  LieRings.MaximalClass.commutator_le_frattini hG.isNilpotent

/-- The quotient `G/Φ(G)` is commutative. -/
@[instance_reducible]
def commGroup [Finite G] (hG : IsPGroup p G) : CommGroup (G ⧸ frattini G) :=
  { (inferInstance : Group (G ⧸ frattini G)) with
    mul_comm := (Normal.quotient_commutative_iff_commutator_le.2
      (commutator_le_frattini hG)).is_comm.comm }

/-- The vector space `V = G/Φ(G)` over the field with `p` elements, written additively. -/
@[instance_reducible]
def module [Finite G] (hG : IsPGroup p G) :
    letI := commGroup hG
    Module (ZMod p) (Additive (G ⧸ frattini G)) :=
  letI := commGroup hG
  AddCommGroup.zmodModule (n := p) fun v => by
    induction v using Additive.rec with | ofMul v =>
    induction v using QuotientGroup.induction_on with | H g =>
    exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff (g ^ p)).2 (pow_mem_frattini hG g))

omit hp in
/-- In a vector space the intersection of the maximal subgroups is trivial. -/
theorem frattini_eq_bot [Fact p.Prime] {A : Type*} [CommGroup A] (h : ∀ a : A, a ^ p = 1) :
    frattini A = ⊥ := by
  let _ : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule (n := p) h
  refine (eq_bot_iff_forall _).2 fun x hx => ?_
  by_contra hne
  have hat : IsAtom (Submodule.span (ZMod p) {Additive.ofMul x}) := nonzero_span_atom _ hne
  obtain ⟨W, hW⟩ := exists_isCompl (Submodule.span (ZMod p) {Additive.ofMul x})
  have hco : IsCoatom W := hW.isAtom_iff_isCoatom.1 hat
  let e : Subgroup A ≃o Submodule (ZMod p) (Additive A) :=
    Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule p)
  have hM : IsCoatom (e.symm W) := (OrderIso.isCoatom_iff e.symm W).2 hco
  have hxW : Additive.ofMul x ∈ W := frattini_le_coatom hM hx
  have := (Submodule.disjoint_def.1 hW.disjoint) _ (Submodule.mem_span_singleton_self _) hxW
  exact hne this

/-- A normal subgroup with the `p`-th powers and the commutators contains `Φ(G)`. -/
theorem frattini_le (N : Subgroup G) [N.Normal] (h1 : ∀ x : G, x ^ p ∈ N) (h2 : commutator G ≤ N) :
    frattini G ≤ N := by
  let _ : CommGroup (G ⧸ N) := { (inferInstance : Group (G ⧸ N)) with
    mul_comm := (Normal.quotient_commutative_iff_commutator_le.2 h2).is_comm.comm }
  have h : frattini (G ⧸ N) = ⊥ := frattini_eq_bot (p := p) fun a => by
    induction a using QuotientGroup.induction_on with | H g =>
    exact (QuotientGroup.eq_one_iff (g ^ p)).2 (h1 g)
  have := frattini_le_comap_frattini_of_surjective (QuotientGroup.mk'_surjective N)
  rwa [h, MonoidHom.comap_bot, QuotientGroup.ker_mk'] at this

end Arche.Lessons.PGroups.FrattiniQuotient

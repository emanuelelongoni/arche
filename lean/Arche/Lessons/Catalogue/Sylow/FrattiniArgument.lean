import Arche.Lessons.Sylow.ConjugateAndCounted
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic

/-! The Frattini argument, by a computation in the group and through a lemma on actions. -/

namespace Arche.Lessons.Catalogue.Sylow.FrattiniArgument

open Subgroup MulAction
open scoped Pointwise

variable {G : Type*} [Group G] {p : ℕ}

/-- A subgroup of the subgroup `N`, seen as a subgroup of `G`. -/
abbrev up {N : Subgroup G} (P : Subgroup N) : Subgroup G := P.map N.subtype

/-- The conclusion of the Frattini argument for a normal subgroup `N` of `G` and a Sylow
`p`-subgroup `P` of `N`. -/
structure Frattini (N : Subgroup G) (P : Sylow p N) : Prop where
  /-- (a) `G = N N_G(P)`. -/
  left : (N : Set G) * (normalizer (up P.toSubgroup : Set G) : Set G) = Set.univ
  /-- (a) `G = N_G(P) N`. -/
  right : (normalizer (up P.toSubgroup : Set G) : Set G) * (N : Set G) = Set.univ
  /-- (b) `G` acts by conjugation on the Sylow `p`-subgroups of `N`, transitively. -/
  transitive : ∃ act : MulAction G (Sylow p N),
    (∀ (g : G) (R : Sylow p N), up (act.smul g R).toSubgroup =
      (up R.toSubgroup).map (MulAut.conj g).toMonoidHom) ∧
    ∀ R S : Sylow p N, ∃ g : G, act.smul g R = S
  /-- (b) The number of Sylow `p`-subgroups of `N` is the index of the normaliser in `G`. -/
  count : Nat.card (Sylow p N) = (normalizer (up P.toSubgroup : Set G)).index
  /-- (c) `[G : N] = [N_G(P) : N ∩ N_G(P)]`. -/
  index : N.index = (N ⊓ normalizer (up P.toSubgroup : Set G)).relIndex
    (normalizer (up P.toSubgroup : Set G))

section Normal

variable (N : Subgroup G) [N.Normal]

/-- Conjugation by the elements of `G` permutes the Sylow `p`-subgroups of the normal
subgroup `N`. -/
@[instance_reducible]
def conjugation (p : ℕ) : MulAction G (Sylow p N) :=
  MulAction.compHom (Sylow p N) (MulAut.conjNormal : G →* MulAut N)

attribute [local instance] conjugation

variable {N}

lemma up_smul (g : G) (R : Sylow p N) :
    up (g • R).toSubgroup = (up R.toSubgroup).map (MulAut.conj g).toMonoidHom := by
  change ((R.toSubgroup).map (MulAut.conjNormal g : MulAut N).toMonoidHom).map N.subtype = _
  rw [map_map, map_map]
  congr 1

omit [N.Normal] in
lemma up_injective {R S : Sylow p N} (h : up R.toSubgroup = up S.toSubgroup) : R = S :=
  Sylow.ext (map_injective N.subtype_injective h)

/-- The elements of `N` act as they do on the Sylow subgroups of their own group. -/
lemma inner_smul (x : N) (R : Sylow p N) : (x : G) • R = MulAut.conj x • R := by
  change (MulAut.conjNormal (x : G) : MulAut N) • R = MulAut.conj x • R
  rw [MulAut.conjNormal_val]

omit [N.Normal] in
lemma mem_normalizer_up {g : G} {P : Sylow p N} :
    g ∈ normalizer (up P.toSubgroup : Set G) ↔
      (up P.toSubgroup).map (MulAut.conj g).toMonoidHom = up P.toSubgroup :=
  mem_normalizer_iff_map_conj_eq

lemma stabilizer_eq (P : Sylow p N) :
    stabilizer G P = normalizer (up P.toSubgroup : Set G) := by
  ext g
  rw [mem_normalizer_up, ← up_smul, mem_stabilizer_iff]
  exact ⟨fun h => by rw [h], up_injective⟩

/-- Taking inverses turns one factorisation into the other. -/
lemma swap {A B : Subgroup G} (h : (A : Set G) * (B : Set G) = Set.univ) :
    (B : Set G) * (A : Set G) = Set.univ := by
  rw [← inv_coe_set (H := A), ← inv_coe_set (H := B), ← mul_inv_rev, h, Set.inv_univ]

/-- Part (b), orbit and stabiliser. -/
lemma count_eq (P : Sylow p N) (trans : ∀ R : Sylow p N, ∃ g : G, g • P = R) :
    Nat.card (Sylow p N) = (normalizer (up P.toSubgroup : Set G)).index := by
  have all : orbit G P = Set.univ := Set.eq_univ_of_forall trans
  rw [← stabilizer_eq, index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer G P), all]
  exact Nat.card_congr (Equiv.Set.univ _).symm

omit [N.Normal] in
/-- Part (c), by the product formula and Lagrange's theorem. -/
lemma index_eq [Finite G] (M : Subgroup G) (h : (N : Set G) * (M : Set G) = Set.univ) :
    N.index = (N ⊓ M).relIndex M := by
  have formula := Arche.Lessons.Sylow.ConjugateAndCounted.productCard N M
  rw [h, Nat.card_congr (Equiv.Set.univ G), ← card_mul_index N, mul_assoc] at formula
  have e := Nat.eq_of_mul_eq_mul_left Nat.card_pos formula
  have l := relIndex_mul_card (N ⊓ M) M
  rw [inf_eq_left.mpr (inf_le_right : N ⊓ M ≤ M)] at l
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(N ⊓ M))) (e.trans l.symm)

/-- Parts (b) and (c) follow from the conjugacy theorem in `N` and part (a). -/
lemma assemble [Finite G] [Fact p.Prime] (P : Sylow p N)
    (a : (N : Set G) * (normalizer (up P.toSubgroup : Set G) : Set G) = Set.univ) :
    Frattini N P := by
  have trans (R S : Sylow p N) : ∃ g : G, g • R = S := by
    obtain ⟨x, hx⟩ := Arche.Lessons.Sylow.ConjugateAndCounted.conjugacy R S
    exact ⟨x, (inner_smul x R).trans hx.symm⟩
  exact ⟨a, swap a, ⟨conjugation N p, up_smul, trans⟩, count_eq P (trans P), index_eq _ a⟩

/-- The Frattini argument: a conjugate of `P` is conjugated back inside `N`.
Atom: `grp.sylow.frattini-argument.proof-conjugate-back-inside`. -/
theorem by_conjugating_back [Finite G] (hp : p.Prime) (P : Sylow p N) : Frattini N P := by
  have := Fact.mk hp
  refine assemble P (Set.eq_univ_of_forall fun g => ?_)
  -- `g P g⁻¹` is a Sylow subgroup of `N`, so it is `x P x⁻¹` with `x` in `N`
  obtain ⟨x, hx⟩ := Arche.Lessons.Sylow.ConjugateAndCounted.conjugacy P (g • P)
  have e : (up P.toSubgroup).map (MulAut.conj g).toMonoidHom =
      (up P.toSubgroup).map (MulAut.conj (x : G)).toMonoidHom := by
    rw [← up_smul, ← up_smul, inner_smul, hx, Sylow.smul_def]
  -- `y = x⁻¹ g` normalises `P`
  have comp (a b : G) (H : Subgroup G) : H.map (MulAut.conj (a * b)).toMonoidHom =
      (H.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom := by
    rw [map_map]; congr 1; ext z; simp
  have hy : (x : G)⁻¹ * g ∈ normalizer (up P.toSubgroup : Set G) := by
    rw [mem_normalizer_up, comp, e, ← comp, inv_mul_cancel]
    ext z; simp
  exact ⟨x, x.2, (x : G)⁻¹ * g, hy, mul_inv_cancel_left _ _⟩

end Normal

/-- A subgroup that is transitive on a set permuted by `G`, times the stabiliser of a point, is
all of `G`. No finiteness is needed. -/
theorem transitive_mul_stabilizer {X : Type*} [MulAction G X] (K : Subgroup G)
    (trans : ∀ x y : X, ∃ k ∈ K, k • x = y) (x : X) :
    (K : Set G) * (stabilizer G x : Set G) = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨k, hk, e⟩ := trans x (g • x)
  refine ⟨k, hk, k⁻¹ * g, ?_, mul_inv_cancel_left k g⟩
  change (k⁻¹ * g) • x = x
  rw [mul_smul, ← e, inv_smul_smul]

attribute [local instance] conjugation in
/-- The Frattini argument: `N` is transitive on its Sylow subgroups, which `G` permutes, and
`N_G(P)` is a stabiliser.
Atom: `grp.sylow.frattini-argument.proof-transitive-normal-subgroup`. -/
theorem by_a_transitive_subgroup [Finite G] (hp : p.Prime) {N : Subgroup G} [N.Normal]
    (P : Sylow p N) : Frattini N P := by
  have := Fact.mk hp
  have h := transitive_mul_stabilizer (X := Sylow p N) N (fun R S => by
    obtain ⟨x, hx⟩ := Arche.Lessons.Sylow.ConjugateAndCounted.conjugacy R S
    exact ⟨x, x.2, (inner_smul x R).trans hx.symm⟩) P
  rw [stabilizer_eq] at h
  exact assemble P h

end Arche.Lessons.Catalogue.Sylow.FrattiniArgument

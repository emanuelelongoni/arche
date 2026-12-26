import Mathlib.Tactic
import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
import Arche.Lessons.Solvable.AbelianMinimalNormal
import Arche.Lessons.Solvable.SimpleSolvable

/-!
# Minimal normal subgroups of solvable groups

Two proofs of `grp.solvable.minimal-normal-elementary-abelian`: a minimal normal subgroup `N` of a
finite solvable group is elementary abelian. The first shows that the derived subgroup of `N` is
trivial, the second writes `N` as a product of copies of a simple group. Both need only that `N` is
finite and solvable.
-/

namespace Arche.Lessons.Solvable.MinimalNormalElementaryAbelian

open Subgroup Arche.Lessons.GroupSeries.Defs
open Arche.Lessons.Solvable.AbelianMinimalNormal Arche.Lessons.Solvable.SimpleSolvable
open scoped commutatorElement

universe u

variable {G : Type u} [Group G]

/-- `N` is abelian, `x ^ p = 1` on `N`, every non-identity element has order `p`, `N` is a
`p`-group, and `|N| = p ^ d` with `d ≥ 1`. -/
def ElementaryAbelian (p : ℕ) (N : Subgroup G) : Prop :=
  (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧ ElementaryAt p N

/-- `grp.series.minimal-normal-subgroup-exists`: a non-trivial normal subgroup of least order is a
minimal normal subgroup. -/
theorem exists_minimalNormal (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, MinimalNormal N := by
  obtain ⟨N, ⟨hN, h1⟩, hmin⟩ := Set.exists_min_image {N : Subgroup G | N.Normal ∧ N ≠ ⊥}
    (fun N => Nat.card N) (Set.toFinite _) ⟨⊤, inferInstance, top_ne_bot⟩
  exact ⟨N, hN, h1, fun M hM hle => or_iff_not_imp_left.2 fun hM1 =>
    eq_of_le_of_card_ge hle (hmin M ⟨hM, hM1⟩)⟩

/-- Proof A for a finite solvable minimal normal subgroup of any group. -/
theorem elementary_of_solvable {N : Subgroup G} (hN : MinimalNormal N) (hfin : Finite N)
    (hs : Group.IsSolvable N) : ∃ p, p.Prime ∧ ElementaryAbelian p N := by
  obtain ⟨hn, h1, hmin⟩ := hN
  -- `N' ≠ N`, or else the derived series of `N` would be constant
  have : Nontrivial N := (nontrivial_iff_ne_bot N).2 h1
  have hne : commutator N ≠ ⊤ := fun h => not_isSolvable_of_perfect h hs
  -- `N'` is characteristic in `N`, so it is normal in `G`
  have hchar : (commutator N).Characteristic := inferInstance
  have hnormal : ((commutator N).map N.subtype).Normal := inferInstance
  -- minimality makes it trivial
  have hbot : commutator N = ⊥ := by
    rcases hmin _ hnormal (map_subtype_le _) with h | h
    · exact (map_eq_bot_iff_of_injective _ N.subtype_injective).1 h
    · refine absurd (map_injective N.subtype_injective (h.trans ?_)) hne
      rw [← MonoidHom.range_eq_map, N.range_subtype]
  have hab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := fun a ha b hb => by
    have h : ⁅(⟨a, ha⟩ : N), ⟨b, hb⟩⁆ ∈ commutator N :=
      commutator_mem_commutator (mem_top _) (mem_top _)
    rw [hbot, mem_bot] at h
    exact congrArg Subtype.val (commutatorElement_eq_one_iff_mul_comm.1 h)
  obtain ⟨p, hp, h⟩ := elementary_by_torsion N ⟨hn, h1, hmin⟩ hab hfin
  exact ⟨p, hp, hab, h⟩

/-- `grp.solvable.minimal-normal-elementary-abelian.proof-characteristic-subgroups-of-the-minimal-normal`,
with the closing remark of the theorem as its second part. -/
theorem elementary_by_derived_subgroup (G : Type u) [Group G] :
    (Finite G → Group.IsSolvable G → ∀ N : Subgroup G, MinimalNormal N →
      ∃ p, p.Prime ∧ ElementaryAbelian p N) ∧
    ∀ N : Subgroup G, MinimalNormal N → Finite N → Group.IsSolvable N →
      ∃ p, p.Prime ∧ ElementaryAbelian p N :=
  ⟨fun _ _ _ hN => elementary_of_solvable hN inferInstance inferInstance,
    fun _ hN hf hs => elementary_of_solvable hN hf hs⟩

/-- Proof B for a finite solvable minimal normal subgroup of any group: `N ≅ S × ⋯ × S`. -/
theorem elementary_of_simple_power {N : Subgroup G} (hN : MinimalNormal N) (hfin : Finite N)
    (hs : Group.IsSolvable N) : ∃ p, p.Prime ∧ ElementaryAbelian p N := by
  have hN' : N.IsMinimalNormal := ⟨hN.1, hN.2.1, fun M h hn => hN.2.2 M hn h⟩
  obtain ⟨S, -, hS, k, ⟨e⟩⟩ := hN'.exists_mulEquiv_pi
  have hk : k ≠ 0 := by
    rintro rfl
    have : Subsingleton N := e.toEquiv.subsingleton
    exact hN.2.1 ((eq_bot_iff_forall N).2 fun x hx =>
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1))
  -- the first factor is a subgroup of `N`, so `S` is solvable, and simple
  let i : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  let f : S →* N := e.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ => S) i)
  have hf : Function.Injective f := e.symm.injective.comp
    (Pi.mulSingle_injective (M := fun _ : Fin k => S) i)
  have hsS : Group.IsSolvable S := Group.isSolvable_of_isSolvable_injective hf
  obtain ⟨hc, hp⟩ := (simple_solvable_by_derived_subgroup.1 S hS).1 hsS
  have hf : Fact (Nat.card S).Prime := ⟨hp⟩
  have hcomm : ∀ x y : S, x * y = y * x := hc.commGroup.mul_comm
  -- commutativity, exponent and order are read off the product coordinatewise
  have hpow : ∀ a ∈ N, a ^ Nat.card S = 1 := fun a ha => by
    have : (⟨a, ha⟩ : N) ^ Nat.card S = 1 := e.injective (by
      rw [map_pow, map_one]; exact funext fun j => pow_card_eq_one')
    exact congrArg Subtype.val this
  refine ⟨_, hp, fun a ha b hb => ?_, hpow, fun a ha h1 => orderOf_eq_prime (hpow a ha) h1,
    fun a => ⟨1, Subtype.ext (by simpa using hpow a a.2)⟩, k, Nat.pos_of_ne_zero hk, ?_⟩
  · have : (⟨a, ha⟩ : N) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ := e.injective (by
      rw [map_mul, map_mul]; exact funext fun j => hcomm _ _)
    exact congrArg Subtype.val this
  · rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin]

/-- `grp.solvable.minimal-normal-elementary-abelian.proof-product-of-simple-groups` -/
theorem elementary_by_simple_groups (G : Type u) [Group G] :
    (Finite G → Group.IsSolvable G → ∀ N : Subgroup G, MinimalNormal N →
      ∃ p, p.Prime ∧ ElementaryAbelian p N) ∧
    ∀ N : Subgroup G, MinimalNormal N → Finite N → Group.IsSolvable N →
      ∃ p, p.Prime ∧ ElementaryAbelian p N :=
  ⟨fun _ _ _ hN => elementary_of_simple_power hN inferInstance inferInstance,
    fun _ hN hf hs => elementary_of_simple_power hN hf hs⟩

end Arche.Lessons.Solvable.MinimalNormalElementaryAbelian

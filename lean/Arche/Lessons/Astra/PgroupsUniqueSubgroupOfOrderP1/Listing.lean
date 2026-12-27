import Arche.Lessons.PGroups.CyclicMaximalSubgroup
import Arche.Lessons.PGroups.AbelianUniqueSubgroupOfOrderP
import Arche.Lessons.PGroups.ModularGroupProperties
import Arche.Lessons.Astra.PgroupsOrderPSquared1.Subgroups

namespace Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Listing

open Arche.Lessons.PGroups
open CyclicIndexModels PgroupsOrderPSquared1.Subgroups

variable {G : Type*} [Group G] {p n : ℕ} [hp : Fact p.Prime]

private lemma no_modular [Finite G] (hn : 3 ≤ n) (h2 : p = 2 → 4 ≤ n)
    (one : Nat.card (Subs G p) = 1) (e : G ≃* Modular p n hn) : False := by
  obtain ⟨size,x,y,hy⟩ := ModularGroupProperties.exists_pair (p := p) hn
  obtain ⟨Ω,_,_,_,_,⟨split⟩⟩ := ModularGroupProperties.part_three hn h2 size hy
  let f := e.symm.toMonoidHom.comp (Ω.subtype.comp split.symm.toMonoidHom)
  have inj : Function.Injective f :=
    e.symm.injective.comp (Ω.subtype_injective.comp split.symm.injective)
  let liftSub : Subs (C p × C p) p → Subs G p := fun A =>
    ⟨A.val.map f,(Subgroup.card_map_of_injective inj).trans A.property⟩
  have hi : Function.Injective liftSub := fun _ _ eq =>
    Subtype.ext (Subgroup.map_injective inj (congrArg Subtype.val eq))
  have le := Nat.card_le_card_of_injective liftSub hi
  rw [(PgroupsOrderPSquared1.Subgroups.certificate.{0} p hp.out).2.1.2.1,one] at le
  have := hp.out.pos
  omega

theorem classify (card : Nat.card G = p ^ n) {A : Subgroup G} (cyc : IsCyclic A)
    (idx : A.index = p) (unique : ∃! H : Subgroup G, Nat.card H = p) :
    IsCyclic G ∨ p = 2 ∧ 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2^(n-2))) := by
  have : Finite G := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _ hp.out.ne_zero)
  by_cases ab : ∀ a b : G, a * b = b * a
  · let : CommGroup G := { ‹Group G› with mul_comm := ab }
    have hn : 1 ≤ n := by
      obtain ⟨P,hP,_⟩ := unique
      have l := P.card_le_card_group
      rw [hP,card] at l
      by_contra! hn
      rw [show n = 0 by omega,pow_zero] at l
      exact hp.out.one_lt.not_ge l
    exact .inl ((AbelianUniqueSubgroupOfOrderP.count_the_solutions hp.out hn card).mp unique)
  have one : Nat.card (Subs G p) = 1 := by
    obtain ⟨P,hP,h⟩ := unique
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun Q R =>
      Subtype.ext ((h Q Q.property).trans (h R R.property).symm)⟩,⟨⟨P,hP⟩⟩⟩
  obtain ⟨hn,odd,small,big⟩ :=
    (CyclicMaximalSubgroup.action_on_the_cyclic_subgroup p n).1 G card ab ⟨A,cyc,idx⟩
  have eq : p = 2 := by
    by_contra ne
    exact no_modular hn (fun e => (ne e).elim) one (odd ne).some
  refine .inr ⟨eq,hn,?_⟩
  subst eq
  have inv : Nat.card {g : G // orderOf g = 2} = 1 := by
    have h := blocks G (by decide : Nat.Prime 2)
    rw [one] at h
    exact h
  have no_d (e : G ≃* DihedralGroup (2^(n-1))) : False := by
    have h := (involutions_congr e).trans (involutions_dihedral (by omega : 2 ≤ n))
    rw [inv] at h
    have pos : 0 < 2^(n-1) := by positivity
    omega
  rcases eq_or_lt_of_le hn with h|h
  · subst n
    rcases small rfl rfl with ⟨⟨e⟩,_⟩|⟨e,_⟩
    · exact (no_d e).elim
    · exact e
  obtain ⟨F,⟨e⟩,_⟩ := big rfl h
  cases F with
  | dihedral => exact (no_d e).elim
  | quaternion => exact ⟨e⟩
  | semidihedral =>
    have c := (involutions_congr e).trans (involutions_semidihedral hn)
    rw [inv] at c
    have pos : 0 < 2^(n-2) := by positivity
    omega
  | modular => exact (no_modular hn (fun _ => h) one e).elim

end Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1.Listing

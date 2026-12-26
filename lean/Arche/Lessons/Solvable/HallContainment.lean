import Arche.Lessons.Solvable.HallInduction
import Mathlib.Tactic

/-!
# Every `π`-subgroup of a finite solvable group lies in a Hall `π`-subgroup

`grp.solvable.hall-containment.proof-conjugate-inside-km`.
-/

namespace Arche.Lessons.Solvable.HallContainment

open Subgroup ClimbAChiefSeries HallInduction
open HallSubgroupsInherited (card_mul_relIndex index_inf_eq)

universe u

variable {G : Type u} [Group G] {π : Set ℕ}

/-- `K` is a `π`-subgroup: all primes that divide its order lie in `π`. -/
def IsPi (π : Set ℕ) (K : Subgroup G) : Prop := ∀ q, q.Prime → q ∣ Nat.card K → q ∈ π

lemma le_preimage (M : Subgroup G) [M.Normal] (L : Subgroup (G ⧸ M)) :
    M ≤ L.comap (QuotientGroup.mk' M) := by
  conv_lhs => rw [← QuotientGroup.ker_mk' M]
  exact ker_le_comap _ _

/-- The case `p ∉ π`. Here `L ≥ KM` is the preimage of a Hall `π`-subgroup of `G / M`. A Hall
`π`-subgroup `H` of `L` meets `J = KM` in a Hall `π`-subgroup of `J`, which is conjugate to `K`
in `J`. -/
lemma conjugate_inside [Finite G] [Group.IsSolvable G] {M K L : Subgroup G} [M.Normal]
    (hM : ∀ q, q.Prime → q ∣ Nat.card M → q ∉ π) (hK : IsPi π K) (hML : M ≤ L) (hKL : K ≤ L)
    (h1 : ∀ q, q.Prime → q ∣ M.relIndex L → q ∈ π) (h2 : ∀ q, q.Prime → q ∣ L.index → q ∉ π) :
    ∃ H : Subgroup G, IsHall π H ∧ K ≤ H := by
  obtain ⟨H₀, hH₀⟩ := (climbAChiefSeries (G := L) π).1
  obtain ⟨H, hH, hHL⟩ : ∃ H : Subgroup G, IsHall π H ∧ H ≤ L :=
    ⟨_, IsHall.of_subgroup h2 hH₀, map_subtype_le _⟩
  -- `L = MH`, because `[L : MH]` divides both `[L : M]` and `[G : H]`
  have eL : M ⊔ H = L := by
    refine le_antisymm (sup_le hML hHL) (relIndex_eq_one.mp ?_)
    by_contra hne
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hne
    exact hH.2 q hq ((hd.trans (relIndex_dvd_of_le_left L le_sup_right)).trans
      (relIndex_dvd_index_of_le hHL)) (h1 q hq (hd.trans (relIndex_dvd_of_le_left L le_sup_left)))
  let J := K ⊔ M
  have hJL : J ≤ L := sup_le hKL hML
  -- Dedekind's law: `J = M (H ∩ J)`
  have eJ : (H ⊓ J) ⊔ M = J := by
    refine le_antisymm (sup_le inf_le_right le_sup_right) fun x hx => ?_
    have hx' : x ∈ ((M ⊔ H : Subgroup G) : Set G) := by rw [eL]; exact hJL hx
    rw [normal_mul] at hx'
    obtain ⟨m, hm, h, hh, rfl⟩ := hx'
    have hhJ : h ∈ J := by
      have := J.mul_mem (J.inv_mem ((le_sup_right : M ≤ J) hm)) hx
      simpa using this
    exact mul_mem ((le_sup_right : M ≤ (H ⊓ J) ⊔ M) hm)
      ((le_sup_left : H ⊓ J ≤ (H ⊓ J) ⊔ M) ⟨hh, hhJ⟩)
  -- a `π`-subgroup `A` with `A M = J` is a Hall `π`-subgroup of `J`
  have hall : ∀ A : Subgroup G, IsPi π A → A ⊔ M = J → IsHall π (A.subgroupOf J) := by
    intro A hA e
    have hAJ : A ≤ J := e ▸ le_sup_left
    refine ⟨?_, fun q hq hd => hM q hq (hd.trans ?_)⟩
    · rw [Nat.card_congr (subgroupOfEquivOfLe hAJ).toEquiv]
      exact hA
    · change A.relIndex J ∣ _
      rw [← e, ← index_inf_eq]
      exact (A.subgroupOf M).index_dvd_card
  obtain ⟨x, hx⟩ := (climbAChiefSeries (G := J) π).2 _ _
    (hall (H ⊓ J) (fun q hq hd => hH.1 q hq (hd.trans (card_dvd_of_le inf_le_left))) eJ)
    (hall K hK rfl)
  refine ⟨conj (x : G) H, hH.of_card_eq (card_conj _ _), fun k hk => ?_⟩
  have hk' : (⟨k, (le_sup_left : K ≤ J) hk⟩ : J) ∈ K.subgroupOf J := hk
  rw [← hx] at hk'
  obtain ⟨y, hy, hyk⟩ := hk'
  exact ⟨y, (mem_subgroupOf.mp hy).1, congrArg Subtype.val hyk⟩

/-- The first sentence of the theorem, by induction on `|G|`. -/
lemma exists_hall_above (π : Set ℕ) (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
    (K : Subgroup G) (hK : IsPi π K) : ∃ H : Subgroup G, IsHall π H ∧ K ≤ H := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hn
  rcases subsingleton_or_nontrivial G with hG | hG
  · -- the trivial group
    refine ⟨K, ⟨hK, fun q hq hd => ?_⟩, le_rfl⟩
    rw [Subsingleton.elim K ⊤, index_top] at hd
    exact (hq.one_lt.ne' (Nat.dvd_one.mp hd)).elim
  obtain ⟨M, -, hn, hne, hmin⟩ := Nilpotent.FittingSolvable.minimalNormalBelow (⊤ : Subgroup G)
    inferInstance top_ne_bot
  obtain ⟨-, p, a, hp, hc, -⟩ :=
    Nilpotent.FittingSolvable.minimalNormalOfSolvable M hn hne hmin
  have hM : IsPGroup p M := IsPGroup.of_card hc
  have hs := QuotientGroup.mk'_surjective M
  have smaller : Nat.card (G ⧸ M) < Nat.card G := by
    rw [← M.card_mul_index]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero FiniteIndex.index_ne_zero)
      (M.one_lt_card_iff_ne_bot.mpr hne)
  -- the image of `K` lies in a Hall subgroup `L / M` of `G / M`
  obtain ⟨L₀, hL₀, hKL₀⟩ := ih _ smaller (G ⧸ M) (K.map (QuotientGroup.mk' M))
    (fun q hq hd => hK q hq (hd.trans (K.card_map_dvd _))) rfl
  have hKL : K ≤ L₀.comap (QuotientGroup.mk' M) := map_le_iff_le_comap.mp hKL₀
  have hML := le_preimage M L₀
  have hi : ∀ q, q.Prime → q ∣ (L₀.comap (QuotientGroup.mk' M)).index → q ∉ π := by
    intro q hq hd
    rw [index_comap_of_surjective _ hs] at hd
    exact hL₀.2 q hq hd
  by_cases hpπ : p ∈ π
  · -- `L` is a Hall `π`-subgroup of `G`
    refine ⟨_, ⟨fun q hq hd => ?_, hi⟩, hKL⟩
    rw [← card_mul_relIndex hML, relIndex_preimage] at hd
    exact (hq.dvd_mul.mp hd).elim (fun h => prime_of_dvd hp hM hq h ▸ hpπ) (hL₀.1 q hq)
  · refine conjugate_inside (fun q hq hd => prime_of_dvd hp hM hq hd ▸ hpπ) hK hML hKL
      (fun q hq hd => hL₀.1 q hq ?_) hi
    rwa [relIndex_preimage] at hd

/-- Certificate for `grp.solvable.hall-containment.proof-conjugate-inside-km`. -/
theorem hall_containment (G : Type u) [Group G] [Finite G] [Group.IsSolvable G] (π : Set ℕ) :
    (∀ K : Subgroup G, IsPi π K → ∃ H : Subgroup G, IsHall π H ∧ K ≤ H) ∧
    (∀ K : Subgroup G, IsPi π K → ∀ H : Subgroup G, IsHall π H →
      ∃ g : G, K ≤ H.map (MulAut.conj g).toMonoidHom) ∧
    ∀ H : Subgroup G, IsHall π H ↔ Maximal (IsPi π) H := by
  refine ⟨exists_hall_above π G, fun K hK H hH => ?_, fun H => ⟨fun hH => ?_, fun hH => ?_⟩⟩
  · obtain ⟨H', hH', le⟩ := exists_hall_above π G K hK
    obtain ⟨g, hg⟩ := (climbAChiefSeries π).2 H H' hH hH'
    exact ⟨g, hg ▸ le⟩
  · -- a `π`-subgroup that contains `H` has order at most `|H|`
    refine ⟨hH.1, fun K hK le => ?_⟩
    have co : (Nat.card K).Coprime H.index :=
      Nat.coprime_of_dvd fun q hq h1 h2 => hH.2 q hq h2 (hK q hq h1)
    have hd : Nat.card K ∣ Nat.card H := by
      refine co.dvd_of_dvd_mul_right ?_
      rw [H.card_mul_index]
      exact card_subgroup_dvd_card K
    exact (eq_of_le_of_card_ge le (Nat.le_of_dvd Nat.card_pos hd)).ge
  · obtain ⟨H', hH', le⟩ := exists_hall_above π G H hH.1
    rwa [le_antisymm le (hH.2 hH'.1 le)]

end Arche.Lessons.Solvable.HallContainment

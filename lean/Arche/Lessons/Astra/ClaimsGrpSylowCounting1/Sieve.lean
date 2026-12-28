import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Check04
import Mathlib.GroupTheory.IndexNormal

namespace Arche.Lessons.Astra.ClaimsGrpSylowCounting1.Sieve

open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
open Arche.Lessons.Sylow.ConjugateAndCounted

variable {G : Type*} [Group G]

private lemma tests [Finite G] {p a m : ℕ} [Fact p.Prime] (h : Nat.card G = p ^ a * m)
    (hm : ¬ p ∣ m) : Nat.card (Sylow p G) ∣ m ∧ Nat.card (Sylow p G) % p = 1 := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  exact ⟨(counting h hm P).2.2.2.2.2, allowed.2⟩

theorem order_eighty_four (h : Nat.card G = 84) :
    (∀ n : ℕ, (n ∣ 12 ∧ n % 7 = 1) ↔ n = 1) ∧ Nat.card (Sylow 7 G) = 1 ∧
    ∀ P : Sylow 7 G, Nat.card P = 7 ∧ P.Normal := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have only : ∀ n : ℕ, (n ∣ 12 ∧ n % 7 = 1) ↔ n = 1 := by
    intro n
    constructor
    · rintro ⟨d,r⟩
      have := Nat.le_of_dvd (by decide : 0 < 12) d
      have key : ∀ k ∈ List.range 13, k ∣ 12 → k % 7 = 1 → k = 1 := by decide
      exact key n (List.mem_range.mpr (by omega)) d r
    · rintro rfl
      decide
  have one := (only _).mp (tests (p := 7) (a := 1) (m := 12) h (by decide))
  exact ⟨only, one, fun P => ⟨sylowCard (n := 1) (m := 12) h (by decide) P, normalOfOne one P⟩⟩

theorem order_seventy_two (h : Nat.card G = 72) :
    (∀ n : ℕ, (n ∣ 8 ∧ n % 3 = 1) ↔ n = 1 ∨ n = 4) ∧
    (Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have sieve : ∀ n : ℕ, (n ∣ 8 ∧ n % 3 = 1) ↔ n = 1 ∨ n = 4 := by
    intro n
    constructor
    · rintro ⟨d,r⟩
      have := Nat.le_of_dvd (by decide : 0 < 8) d
      have key : ∀ k ∈ List.range 9, k ∣ 8 → k % 3 = 1 → k = 1 ∨ k = 4 := by decide
      exact key n (List.mem_range.mpr (by omega)) d r
    · rintro (rfl | rfl) <;> decide
  exact ⟨sieve, (sieve _).mp (tests (p := 3) (a := 2) (m := 8) h (by decide))⟩

theorem order_forty_five (h : Nat.card G = 45) (p : ℕ) [Fact p.Prime] :
    Nat.card (Sylow p G) = 1 ∧ ∀ P : Sylow p G, P.Normal := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  suffices one : Nat.card (Sylow p G) = 1 from ⟨one, normalOfOne one⟩
  by_cases d : p ∣ 45
  · have cases : p = 3 ∨ p = 5 := by
      have key : ∀ k ∈ List.range 46, k.Prime → k ∣ 45 → k = 3 ∨ k = 5 := by decide
      exact key p (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) d; omega)) Fact.out d
    rcases cases with rfl | rfl
    · obtain ⟨dv,r⟩ := tests (p := 3) (a := 2) (m := 5) h (by decide)
      rcases (show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _ dv with e | e <;> omega
    · obtain ⟨dv,r⟩ := tests (p := 5) (a := 1) (m := 9) h (by decide)
      have key : ∀ k ∈ List.range 10, k ∣ 9 → k % 5 = 1 → k = 1 := by decide
      exact key _ (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) dv; omega)) dv r
  · have bot (P : Sylow p G) : P.toSubgroup = ⊥ := by
      apply Subgroup.card_eq_one.mp
      simpa using sylowCard (p := p) (n := 0) (m := 45) (by simpa using h) d P
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun P Q => Sylow.ext ((bot P).trans (bot Q).symm)⟩,
      Sylow.nonempty⟩

open Arche.Developments.SylowSimpleOrdersWhatANumberForbids Subgroup

theorem allowed_but_impossible (h : Nat.card G = 66) :
    (22 ∣ 66 / 3 ∧ 22 % 3 = 1) ∧ Nat.card (Sylow 3 G) = 1 ∧
    Nat.card (Sylow 3 G) ≠ 22 ∧ Nat.card (Sylow 11 G) = 1 ∧
    ∃ (N : Sylow 11 G) (K : Subgroup G), N.Normal ∧ Nat.card N = 11 ∧
      (∀ S : Sylow 3 G, N.toSubgroup ⊔ S.toSubgroup = K) ∧
      Nat.card K = 33 ∧ K.index = 2 ∧ K.Normal ∧
      (∀ x : G, orderOf x = 3 → x ∈ K) ∧ Nat.card (Sylow 3 K) = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have n11 : Nat.card (Sylow 11 G) = 1 := by
    simpa using Check04.cases (p := 11) (S := [1]) h (by decide) (by decide)
  obtain ⟨N⟩ := Sylow.nonempty (p := 11) (G := G)
  have : N.Normal := normalOfOne n11 N
  have size : Nat.card N.toSubgroup = 11 := sylowCard (n := 1) (m := 6) h (by decide) N
  let f := QuotientGroup.mk' N.toSubgroup
  have qsize : Nat.card (G ⧸ N.toSubgroup) = 6 := by
    have e := card_eq_card_quotient_mul_card_subgroup N.toSubgroup
    rw [size,h] at e
    omega
  have one : Nat.card (Sylow 3 (G ⧸ N.toSubgroup)) = 1 := by
    simpa using Check04.cases (p := 3) (S := [1]) qsize (by decide) (by decide)
  have := (Nat.card_eq_one_iff_unique.mp one).1
  obtain ⟨Q⟩ := Sylow.nonempty (p := 3) (G := G ⧸ N.toSubgroup)
  let K := Q.toSubgroup.comap f
  have ix : K.index = 2 := by
    have e := Q.toSubgroup.card_mul_index
    have cq : Nat.card Q.toSubgroup = 3 := sylowCard (n := 1) (m := 2) qsize (by decide) Q
    rw [cq,qsize] at e
    rw [show K.index = Q.toSubgroup.index from
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N.toSubgroup)]
    omega
  have ck : Nat.card K = 33 := by
    have e := K.card_mul_index
    rw [ix,h] at e
    omega
  have le (S : Sylow 3 G) : S.toSubgroup ≤ K := by
    intro x hx
    change f x ∈ Q.toSubgroup
    rw [Subsingleton.elim Q (S.mapSurjective (QuotientGroup.mk'_surjective N.toSubgroup)),
      Sylow.coe_mapSurjective]
    exact mem_map_of_mem _ hx
  have k3 : Nat.card (Sylow 3 K) = 1 := by
    simpa using Check04.cases (p := 3) (S := [1]) ck (by decide) (by decide)
  have := (Nat.card_eq_one_iff_unique.mp k3).1
  have n3 : Nat.card (Sylow 3 G) = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun S T => Sylow.subtype_injective (Subsingleton.elim (S.subtype (le S))
      (T.subtype (le T)))⟩, Sylow.nonempty⟩
  refine ⟨by decide,n3,by omega,n11,N,K,normalOfOne n11 N,size,?_,ck,ix,
    normal_of_index_eq_two ix,?_,k3⟩
  · intro S
    apply Subgroup.eq_of_le_of_card_ge
    · refine sup_le ?_ (le S)
      intro x hx
      change QuotientGroup.mk' N.toSubgroup x ∈ Q.toSubgroup
      rw [show QuotientGroup.mk' N.toSubgroup x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
      exact Q.toSubgroup.one_mem
    · let J := N.toSubgroup ⊔ S.toSubgroup
      have a : Nat.card N.toSubgroup ∣ Nat.card J := Subgroup.card_dvd_of_le le_sup_left
      have b : Nat.card S.toSubgroup ∣ Nat.card J := Subgroup.card_dvd_of_le le_sup_right
      have cs : Nat.card S.toSubgroup = 3 := sylowCard (n := 1) (m := 22) h (by decide) S
      rw [size] at a
      rw [cs] at b
      have pos : 0 < Nat.card J := Nat.card_pos
      change Nat.card K ≤ Nat.card J
      omega
  · intro x hx
    obtain ⟨S,hS⟩ := memSome (p := 3) (k := 1) (by simpa using hx)
    exact le S hS

end Arche.Lessons.Astra.ClaimsGrpSylowCounting1.Sieve

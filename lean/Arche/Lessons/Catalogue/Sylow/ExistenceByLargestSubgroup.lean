import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! # A subgroup of the full power of `p`: a `p`-subgroup of largest order -/

namespace Arche.Lessons.Catalogue.Sylow.ExistenceByLargestSubgroup

open Subgroup

/-- A maximal `p`-subgroup has index prime to `p`: neither the number of its conjugates nor its
index in its normaliser is a multiple of `p`. -/
lemma index_prime {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (S : Sylow p G) :
    ¬ p ∣ (S : Subgroup G).index := by
  have := Fact.mk hp
  have conj : ¬ p ∣ (normalizer (S : Set G)).index := by
    rw [← S.card_eq_index_normalizer]
    exact not_dvd_card_sylow p G
  have inside : ¬ p ∣ (S : Subgroup G).relIndex (normalizer (S : Set G)) :=
    (S.subtype le_normalizer).not_dvd_index
  have mul : (S : Subgroup G).relIndex (normalizer (S : Set G)) *
      (normalizer (S : Set G)).index = (S : Subgroup G).index :=
    relIndex_mul_index le_normalizer
  rw [← mul]
  exact hp.not_dvd_mul inside conj

/-- A finite group of order `p ^ n * m`, where the prime `p` does not divide `m`, has a subgroup of
order `p ^ n`, namely any `p`-subgroup of largest order.
Atom: `grp.sylow.existence.proof-maximal-subgroup-index`. -/
theorem certificate {G : Type*} [Group G] [Finite G] {p n m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) :
    (∃ H : Subgroup G, Nat.card H = p ^ n) ∧
    ∀ S : Subgroup G, IsPGroup p S →
      (∀ T : Subgroup G, IsPGroup p T → Nat.card T ≤ Nat.card S) → Nat.card S = p ^ n := by
  have := Fact.mk hp
  have order : ∀ S : Subgroup G, IsPGroup p S →
      (∀ T : Subgroup G, IsPGroup p T → Nat.card T ≤ Nat.card S) → Nat.card S = p ^ n := by
    intro S hS big
    let P : Sylow p G := ⟨S, hS, fun T hT le => (eq_of_le_of_card_ge le (big T hT)).ge⟩
    have hi : ¬ p ∣ S.index := index_prime hp P
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hS
    have mul := S.card_mul_index
    rw [hk, hG] at mul
    have co (a b : ℕ) (h : ¬ p ∣ b) : (p ^ a).Coprime b :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
    rw [hk]
    exact Nat.dvd_antisymm ((co k m hm).dvd_of_dvd_mul_right ⟨_, mul.symm⟩)
      ((co n _ hi).dvd_of_dvd_mul_right ⟨_, mul⟩)
  refine ⟨?_, order⟩
  have : Nonempty {H : Subgroup G // IsPGroup p H} := ⟨⟨⊥, IsPGroup.of_bot⟩⟩
  obtain ⟨⟨S, hS⟩, big⟩ :=
    Finite.exists_max fun H : {H : Subgroup G // IsPGroup p H} => Nat.card H.1
  exact ⟨S, order S hS fun T hT => big ⟨T, hT⟩⟩

end Arche.Lessons.Catalogue.Sylow.ExistenceByLargestSubgroup

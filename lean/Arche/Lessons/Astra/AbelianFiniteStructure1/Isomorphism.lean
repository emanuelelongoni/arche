import Arche.Lessons.CertFour.AbDual.Types

namespace Arche.Lessons.Astra.AbelianFiniteStructure1.Isomorphism
open Arche.Lessons.CertFour.AbDual
open Arche.Lessons.CertFour.AbDual.Shared
open Types (count)

variable (G H : Type*) [CommGroup G] [CommGroup H] [Finite G] [Finite H]

/-- Equality of multiplicities for any two primary cyclic decompositions. -/
def sameDivisors : Prop :=
  ∀ {s t : ℕ} (Z : Fin s → Subgroup G) (Y : Fin t → Subgroup H),
    IsInternalProduct Z → IsInternalProduct Y →
    (∀ i, IsCyclic (Z i) ∧ IsPrimePow (Nat.card (Z i))) →
    (∀ i, IsCyclic (Y i) ∧ IsPrimePow (Nat.card (Y i))) →
    ∀ n : ℕ, Nat.card {i // Nat.card (Z i) = n} = Nat.card {i // Nat.card (Y i) = n}

def allKilled : Prop := ∀ n : ℕ, 0 < n → Nat.card (tors G n) = Nat.card (tors H n)

def tests : Prop := Nat.card G = Nat.card H ∧
  ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → p ^ k ∣ Nat.card G →
    Nat.card (tors G (p ^ k)) = Nat.card (tors H (p ^ k))

def sameOrders : Prop := ∀ n : ℕ, 0 < n →
  Nat.card {x : G // orderOf x = n} = Nat.card {y : H // orderOf y = n}

lemma a_e (h : Nonempty (G ≃* H)) : sameOrders G H := by
  obtain ⟨e⟩ := h
  intro n _
  exact Nat.card_congr (e.toEquiv.subtypeEquiv (fun x => by simp [e.orderOf_eq]))

/-- Match the order fibres first. Restricting this bijection to orders dividing
n joins exactly the fibres making up the two killed subgroups. -/
lemma e_c (h : sameOrders G H) : allKilled G H := by
  have h' (d : ℕ) : Nat.card {x : G // orderOf x = d} =
      Nat.card {x : H // orderOf x = d} := by
    rcases d.eq_zero_or_pos with rfl | hd
    · have : IsEmpty {x : G // orderOf x = 0} := ⟨fun x => (orderOf_pos x.val).ne' x.property⟩
      have : IsEmpty {x : H // orderOf x = 0} := ⟨fun x => (orderOf_pos x.val).ne' x.property⟩
      rw [Nat.card_of_isEmpty,Nat.card_of_isEmpty]
    · exact h d hd
  choose e using fun d => Finite.card_eq.mp (h' d)
  intro n _
  change Nat.card {x : G // x ^ n = 1} = Nat.card {x : H // x ^ n = 1}
  apply Nat.card_congr
  refine (Equiv.ofFiberEquiv e).subtypeEquiv fun x => ?_
  rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one,
    Equiv.ofFiberEquiv_map e]

lemma full : Nat.card (tors G (Nat.card G)) = Nat.card G := by
  have top : tors G (Nat.card G) = ⊤ := eq_top_iff.mpr fun x _ => pow_card_eq_one' x
  rw [top, Subgroup.card_top]

lemma c_d (h : allKilled G H) : tests G H := by
  refine ⟨le_antisymm ?_ ?_, fun p hp k _ _ => h _ (pow_pos hp.pos k)⟩
  · exact (full G).symm.le.trans ((h _ Nat.card_pos).le.trans (Subgroup.card_le_card_group _))
  · exact (full H).symm.le.trans ((h _ Nat.card_pos).symm.le.trans (Subgroup.card_le_card_group _))

lemma noDivisor {s : ℕ} (Z : Fin s → Subgroup G) (p k : ℕ) (hn : ¬ p^k ∣ Nat.card G) :
    count (fun i => Nat.card (Z i)) p k = 0 := by
  apply Finset.card_eq_zero.mpr
  exact Finset.filter_eq_empty_iff.mpr fun i _ hd => hn (hd.trans (Z i).card_subgroup_dvd_card)

lemma exactCount {s : ℕ} (q : Fin s → ℕ) (hq : ∀ i, IsPrimePow (q i))
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 0 < k) :
    Nat.card {i // q i = p^k} = count q p k - count q p (k+1) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun i => p^k ∣ q i))
    (fun i => p^(k+1) ∣ q i)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have first (i : Fin s) : (p^k ∣ q i ∧ p^(k+1) ∣ q i) ↔ p^(k+1) ∣ q i :=
    ⟨And.right, fun h => ⟨(pow_dvd_pow p (Nat.le_succ _)).trans h, h⟩⟩
  have last (i : Fin s) : (p^k ∣ q i ∧ ¬ p^(k+1) ∣ q i) ↔ q i = p^k := by
    obtain ⟨r,l,hr,_,he⟩ := hq i
    constructor
    · rintro ⟨a,b⟩
      rw [← he] at a b ⊢
      have eq := (Nat.prime_dvd_prime_iff_eq hp hr.nat_prime).mp
        (hp.dvd_of_dvd_pow ((dvd_pow_self p hk.ne').trans a))
      subst r
      rw [Nat.pow_dvd_pow_iff_le_right hp.one_lt] at a b
      rw [show l = k by omega]
    · intro a
      rw [a, Nat.pow_dvd_pow_iff_le_right hp.one_lt, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
      omega
  simp only [first,last] at h
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold count
  omega

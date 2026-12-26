import Arche.Lessons.Astra.AbelianFiniteStructure1.Primary

namespace Arche.Lessons.Astra.AbelianFiniteStructure1.Isomorphism
open Arche.Lessons.CertFour.AbDual
open Arche.Lessons.CertFour.AbDual.Shared
open Arche.Lessons.CertFour.AbDual.Types (count)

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

omit [Finite G] [Finite H] in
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
  let e := fun d => Classical.choice (Finite.card_eq.mp (h' d))
  intro n _
  change Nat.card {x : G // x ^ n = 1} = Nat.card {x : H // x ^ n = 1}
  apply Nat.card_congr
  refine (Equiv.ofFiberEquiv e).subtypeEquiv fun x => ?_
  rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one,
    Equiv.ofFiberEquiv_map e]

omit [Finite G] in
lemma full : Nat.card (tors G (Nat.card G)) = Nat.card G := by
  have top : tors G (Nat.card G) = ⊤ := eq_top_iff.mpr fun x _ => pow_card_eq_one'
  rw [top, Subgroup.card_top]

lemma c_d (h : allKilled G H) : tests G H := by
  refine ⟨le_antisymm ?_ ?_, fun p hp k _ _ => h _ (pow_pos hp.pos k)⟩
  · exact (full G).symm.le.trans ((h _ Nat.card_pos).le.trans (Subgroup.card_le_card_group _))
  · exact (full H).symm.le.trans ((h _ Nat.card_pos).symm.le.trans (Subgroup.card_le_card_group _))

omit [Finite G] in
lemma noDivisor {s : ℕ} (Z : Fin s → Subgroup G) (p k : ℕ) (hn : ¬ p^k ∣ Nat.card G) :
    count (fun i => Nat.card (Z i)) p k = 0 := by
  apply Finset.card_eq_zero.mpr
  exact Finset.filter_eq_empty_iff.mpr fun i _ hd => hn (hd.trans (Z i).card_subgroup_dvd_card)

open Arche.Lessons.Astra.AbelianFiniteStructure1.Shared (exactCount)
open Arche.Lessons.Astra.AbelianFiniteStructure1.Primary (existence)

lemma d_b (h : tests G H) : sameDivisors G H := by
  intro s t Z Y hZ hY hz hy
  have eq (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 1 ≤ k) :
      count (fun i => Nat.card (Z i)) p k = count (fun i => Nat.card (Y i)) p k := by
    by_cases hd : p^k ∣ Nat.card G
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      have prev : Nat.card (tors G (p^j)) = Nat.card (tors H (p^j)) := by
        by_cases hj : j = 0
        · simp [hj, tors]
        · exact h.2 p hp j (by omega) ((pow_dvd_pow p (Nat.le_succ j)).trans hd)
      have hn := h.2 p hp _ hk hd
      rw [SizeOfKilledSubgroup.card_step hZ (fun i => (hz i).1) (fun _ => inferInstance)
        (fun i => (hz i).2) p hp j,
        SizeOfKilledSubgroup.card_step hY (fun i => (hy i).1) (fun _ => inferInstance)
        (fun i => (hy i).2) p hp j, prev] at hn
      exact Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_right Nat.card_pos hn)
    · rw [noDivisor G Z p k hd, noDivisor H Y p k (by rw [← h.1]; exact hd)]
  intro n
  by_cases hn : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := hn
    rw [exactCount _ (fun i => (hz i).2) p hp.nat_prime k hk,
      exactCount _ (fun i => (hy i).2) p hp.nat_prime k hk,
      eq p hp.nat_prime k hk, eq p hp.nat_prime (k+1) (by omega)]
  · have : IsEmpty {i // Nat.card (Z i) = n} := ⟨fun i => hn (i.2 ▸ (hz i).2)⟩
    have : IsEmpty {i // Nat.card (Y i) = n} := ⟨fun i => hn (i.2 ▸ (hy i).2)⟩
    rw [Nat.card_of_isEmpty,Nat.card_of_isEmpty]

lemma b_a (h : sameDivisors G H) : Nonempty (G ≃* H) := by
  obtain ⟨s,Z,hZ,hz⟩ := existence G
  obtain ⟨t,Y,hY,hy⟩ := existence H
  let e := fun d => Classical.choice (Finite.card_eq.mp (h Z Y hZ hY hz hy d))
  let σ := Equiv.ofFiberEquiv e
  let g (i : Fin s) : Z i ≃* Y (σ i) := by
    letI := (hz i).1
    letI := (hy (σ i)).1
    exact mulEquivOfCyclicCardEq (Equiv.ofFiberEquiv_map e i).symm
  let u : (∀ i, Y (σ i)) ≃* (∀ j, Y j) :=
    { Equiv.piCongrLeft (fun j => ↥(Y j)) σ with
      map_mul' := by
        intro a b
        funext j
        obtain ⟨i,rfl⟩ := σ.surjective j
        simp [Equiv.piCongrLeft_apply_apply] }
  exact ⟨hZ.equiv.symm.trans ((MulEquiv.piCongrRight g).trans (u.trans hY.equiv))⟩

theorem certificate : List.TFAE [Nonempty (G ≃* H), sameDivisors G H,
    allKilled G H, tests G H, sameOrders G H] := by
  tfae_have 1 → 5 := a_e G H
  tfae_have 5 → 3 := e_c G H
  tfae_have 3 → 4 := c_d G H
  tfae_have 4 → 2 := d_b G H
  tfae_have 2 → 1 := b_a G H
  tfae_finish

end Arche.Lessons.Astra.AbelianFiniteStructure1.Isomorphism


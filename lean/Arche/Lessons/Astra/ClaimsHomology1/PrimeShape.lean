import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsHomology1.PrimeShape

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius symmDiff

def faces (n : ℕ) : Finset (Finset ℕ) :=
  ((Icc 2 n).filter Squarefree).image Nat.primeFactors

lemma membership (n : ℕ) (s : Finset ℕ) :
    s ∈ faces n ↔ s.Nonempty ∧ (∀ p ∈ s, Nat.Prime p) ∧ (∏ p ∈ s, p) ≤ n := by
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hm,sq⟩ := mem_filter.mp hm
    rw [mem_Icc] at hm
    refine ⟨?_, fun _ hp => Nat.prime_of_mem_primeFactors hp,
      (Nat.prod_primeFactors_of_squarefree sq).trans_le hm.2⟩
    by_contra! h
    have := Nat.prod_primeFactors_of_squarefree sq
    rw [h,prod_empty] at this
    omega
  · rintro ⟨hne,hp,hn⟩
    let m := ∏ p ∈ s, p
    have he : m.primeFactors = s := Nat.primeFactors_prod hp
    have sq := Nat.squarefree_prod_primeFactors m
    rw [he] at sq
    refine mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,hn⟩,sq⟩,he⟩
    obtain ⟨p,h⟩ := hne
    rw [← he] at h
    have := Nat.mem_primeFactors.mp h
    exact this.1.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero this.2.2) this.2.1)

theorem alternating (n : ℕ) (hn : 1 ≤ n) :
    (∑ s ∈ faces n, -((-1:ℤ)^s.card)) = 1 - ∑ m ∈ Icc 1 n, μ m := by
  have inj : Set.InjOn Nat.primeFactors (↑((Icc 2 n).filter Squarefree) : Set ℕ) := by
    intro a ha b hb e
    simpa [Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2,
      Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2] using
      congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) e
  have first : Icc 1 n = insert 1 (Icc 2 n) := by ext; simp; omega
  rw [faces, sum_image inj, sum_neg_distrib, first, sum_insert (by simp), moebius_apply_one,
    show ∀ x : ℤ, 1 - (1+x) = -x by intro x; omega]
  congr 1
  rw [sum_filter]
  apply sum_congr rfl
  intro m _
  split
  · next h =>
    rw [moebius_apply_of_squarefree h, cardFactors_apply, Nat.primeFactors,
      List.toFinset_card_of_nodup h.nodup_primeFactorsList]
  · next h => exact (moebius_eq_zero_of_not_squarefree h).symm

def V : Finset ℕ := {2,3,5,7,11,13,17,19,23,29}
def E : Finset (Finset ℕ) := {{2,3},{2,5},{2,7},{2,11},{2,13},{3,5},{3,7}}
def T : Finset (Finset ℕ) := {{2,3,5}}

set_option maxHeartbeats 1000000 in
lemma enumeration : faces 30 = V.image (fun p => {p}) ∪ E ∪ T := by
  decide +kernel

end Arche.Lessons.Astra.ClaimsHomology1.PrimeShape

import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks1.Double

noncomputable section
open Finset

abbrev Blocks {ι : Type*} (m : ι → ℕ) := (i : ι) → ZMod (2 ^ m i)

def count (A : Type*) [AddCommGroup A] (k : ℕ) :=
  Nat.card (Set.range fun a : A => (2 ^ k : ℕ) • a)

lemma cyclic (m k : ℕ) : count (ZMod (2 ^ m)) k = 2 ^ (m - k) := by
  have eq : (Set.range fun a : ZMod (2 ^ m) => (2 ^ k : ℕ) • a) =
      (AddSubgroup.zmultiples (↑(2 ^ k : ℕ) : ZMod (2 ^ m)) : Set _) := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨x.val, by simp [nsmul_eq_mul, mul_comm]⟩
    · intro ha
      obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
      exact ⟨z, by simp [zsmul_eq_mul, nsmul_eq_mul, mul_comm]⟩
  unfold count
  rw [eq, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by positivity)]
  rcases le_total k m with h|h
  · rw [Nat.gcd_eq_right (pow_dvd_pow 2 h)]
    exact Nat.div_eq_of_eq_mul_left (by positivity)
      (by rw [← pow_add, Nat.sub_add_cancel h])
  · rw [Nat.gcd_eq_left (pow_dvd_pow 2 h), Nat.div_self (by positivity),
      Nat.sub_eq_zero_of_le h, pow_zero]

lemma formula {ι : Type*} [Fintype ι] (m : ι → ℕ) (k : ℕ) :
    count (Blocks m) k = 2 ^ (∑ i, (m i - k)) := by
  let g := fun i (a : ZMod (2 ^ m i)) => (2 ^ k : ℕ) • a
  change Nat.card (Set.range (Pi.map g)) = _
  rw [Set.range_piMap, Nat.card_congr (Equiv.Set.univPi (fun i => Set.range (g i))),
    Nat.card_pi, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i _ => cyclic (m i) k

theorem index {ι : Type*} [Fintype ι] (m : ι → ℕ) (k : ℕ) :
    count (Blocks m) k = 2 ^ (univ.filter (fun i => k+1 ≤ m i)).card *
      count (Blocks m) (k+1) := by
  rw [formula, formula, ← pow_add, ← sum_boole, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by split <;> omega

lemma transfer {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (k : ℕ) :
    count A k = count B k := by
  apply Nat.card_congr
  refine e.toEquiv.subtypeEquiv ?_
  intro a
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e x, (map_nsmul e _ _).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨e.symm x, by apply e.injective; simpa using hx⟩

theorem decompose (A : Type*) [AddCommGroup A] [Finite A] {n : ℕ}
    (h : Nat.card A = 2 ^ n) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ), (∀ i, 1 ≤ m i) ∧
      Nonempty (A ≃+ Blocks m) := by
  classical
  obtain ⟨ι, fi, r, hr, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let d := e.trans (DirectSum.addEquivProd fun i => ZMod (r i))
  have hd : ∏ i, r i = 2 ^ n := by
    rw [← h, Nat.card_congr d.toEquiv, Nat.card_pi]
    exact prod_congr rfl fun i _ => (Nat.card_zmod _).symm
  choose m _ hm using fun i => (Nat.dvd_prime_pow Nat.prime_two).mp
    (show r i ∣ 2 ^ n by rw [← hd]; exact dvd_prod_of_mem _ (mem_univ i))
  refine ⟨ι, fi, m, ?_, ?_⟩
  · intro i
    have hi := hr i
    by_contra! hh
    rw [hm i, show m i = 0 by omega, pow_zero] at hi
    omega
  · exact ⟨d.trans (AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (hm i)).toAddEquiv)⟩

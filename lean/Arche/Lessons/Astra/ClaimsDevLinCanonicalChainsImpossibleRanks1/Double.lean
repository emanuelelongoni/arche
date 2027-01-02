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
  rw [eq]
  change Nat.card (AddSubgroup.zmultiples (↑(2 ^ k : ℕ) : ZMod (2 ^ m))) = _
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by positivity)]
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
  have hb : (univ.filter (fun i => k+1 ≤ m i)).card =
      ∑ i, if k+1 ≤ m i then 1 else 0 := by simp
  rw [formula, formula, ← pow_add, hb, ← sum_add_distrib]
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

lemma zero (A : Type*) [AddCommGroup A] : count A 0 = Nat.card A := by
  simp [count]

lemma pair {ι : Type*} [Fintype ι] (m : ι → ℕ) (h : Fintype.card ι = 2)
    (sum : ∑ i, m i = 5) (tail : ∑ i, (m i - 2) = 1) :
    Nonempty (Blocks m ≃+ ZMod 8 × ZMod 4) := by
  let t := Fintype.equivFinOfCardEq h
  let d : Blocks m ≃+ Blocks (fun i => m (t.symm i)) :=
    { Equiv.piCongrLeft' (fun i => ZMod (2 ^ m i)) t with map_add' := fun _ _ => rfl }
  let e := d.trans (RingEquiv.piFinTwo (fun i => ZMod (2 ^ m (t.symm i)))).toAddEquiv
  rw [← Equiv.sum_comp t.symm m, Fin.sum_univ_two] at sum
  rw [← Equiv.sum_comp t.symm (fun i => m i - 2), Fin.sum_univ_two] at tail
  have key : (m (t.symm 0) = 3 ∧ m (t.symm 1) = 2) ∨
      (m (t.symm 0) = 2 ∧ m (t.symm 1) = 3) := by omega
  rcases key with ⟨h0,h1⟩|⟨h0,h1⟩
  · exact ⟨e.trans (AddEquiv.prodCongr (ZMod.ringEquivCongr (by rw [h0]; decide)).toAddEquiv
      (ZMod.ringEquivCongr (by rw [h1]; decide)).toAddEquiv)⟩
  · exact ⟨(e.trans AddEquiv.prodComm).trans (AddEquiv.prodCongr
      (ZMod.ringEquivCongr (by rw [h1]; decide)).toAddEquiv
      (ZMod.ringEquivCongr (by rw [h0]; decide)).toAddEquiv)⟩

theorem classify (A : Type*) [AddCommGroup A] [Finite A] (h : Nat.card A = 32) :
    (count A 1 = 8 → count A 2 = 2 → Nonempty (A ≃+ ZMod 8 × ZMod 4)) ∧
    ¬(count A 1 = 16 ∧ count A 2 = 4) := by
  obtain ⟨ι, fi, m, pos, ⟨e⟩⟩ := decompose A (n := 5) h
  have zero' : count (Blocks m) 0 = 32 := by rw [← transfer e, zero, h]
  have step := index m 0
  rw [show univ.filter (fun i => 0+1 ≤ m i) = univ from filter_true_of_mem (fun i _ => pos i),
    card_univ, zero', ← transfer e 1] at step
  have inj := pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide) |>.injective
  constructor
  · intro a b
    rw [a] at step
    have card : Fintype.card ι = 2 := inj (show 2 ^ Fintype.card ι = 2 ^ 2 by omega)
    rw [formula] at zero'
    simp only [Nat.sub_zero] at zero'
    rw [transfer e, formula] at b
    obtain ⟨d⟩ := pair m card (inj zero') (inj b)
    exact ⟨e.trans d⟩
  · rintro ⟨a,b⟩
    rw [a] at step
    have card : Fintype.card ι = 1 := inj (show 2 ^ Fintype.card ι = 2 ^ 1 by omega)
    have step' := index m 1
    rw [← transfer e, ← transfer e, a, b] at step'
    have big : (univ.filter fun i => 1+1 ≤ m i).card = 2 := by
      apply inj
      change 2 ^ (univ.filter fun i => 1+1 ≤ m i).card = (4 : ℕ)
      omega
    have small := card_filter_le univ (fun i => 1+1 ≤ m i)
    rw [card_univ, card, big] at small
    omega

lemma example_counts : Nat.card (ZMod 8 × ZMod 4) = 32 ∧
    count (ZMod 8 × ZMod 4) 1 = 8 ∧ count (ZMod 8 × ZMod 4) 2 = 2 := by
  let m : Fin 2 → ℕ := ![3,2]
  let e : Blocks m ≃+ ZMod 8 × ZMod 4 :=
    (RingEquiv.piFinTwo (fun i => ZMod (2 ^ m i))).toAddEquiv
  rw [← zero, ← transfer e, ← transfer e, ← transfer e, formula, formula, formula]
  simp [Fin.sum_univ_two, m]

theorem m5 :
    (∀ {ι : Type*} [Fintype ι] (m : ι → ℕ) (k : ℕ),
      count (Blocks m) k = 2 ^ (univ.filter (fun i => k+1 ≤ m i)).card *
        count (Blocks m) (k+1)) ∧
    (∀ (A : Type*) [AddCommGroup A] [Finite A], Nat.card A = 32 →
      ((count A 1 = 8 ∧ count A 2 = 2) ↔ Nonempty (A ≃+ ZMod 8 × ZMod 4)) ∧
      ¬(count A 1 = 16 ∧ count A 2 = 4)) ∧
    (∀ (A : Type*) [AddCommGroup A] [Finite A] (n : ℕ), Nat.card A = 2 ^ n →
      ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ), (∀ i, 1 ≤ m i) ∧
        Nonempty (A ≃+ Blocks m)) := by
  refine ⟨fun m k => index m k, ?_, fun A _ _ _ h => decompose A h⟩
  intro A _ _ h
  obtain ⟨yes, no⟩ := classify A h
  refine ⟨⟨fun hab => yes hab.1 hab.2, ?_⟩, no⟩
  rintro ⟨e⟩
  rw [transfer e, transfer e]
  exact example_counts.2

end
end Arche.Lessons.Astra.ClaimsDevLinCanonicalChainsImpossibleRanks1.Double

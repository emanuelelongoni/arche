import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Shared

namespace Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Orders
open DihedralGroup AddSubgroup ZooDihedralSubgroupsAndCentre1.Shared
variable {n : ℕ} [NeZero n]

private theorem rotation (i : ZMod n) :
    orderOf (r i) = addOrderOf i ∧ orderOf (r i) = n / Nat.gcd n i.val := by
  have h := ZMod.addOrderOf_coe i.val (NeZero.ne n)
  rw [ZMod.natCast_zmod_val] at h
  exact ⟨(orderOf_r i).trans h.symm, orderOf_r i⟩

private theorem half (i : ZMod n) :
    orderOf (r i) = 2 ↔ Even n ∧ i = ↑(n/2 : ℕ) := by
  constructor
  · intro h
    have sqr := pow_orderOf_eq_one (r i)
    rw [h, sq, r_mul_r, one_def, r.injEq, ← neg_eq_iff_add_eq_zero, twice] at sqr
    rcases sqr with h₀|e
    · simp [h₀] at h
    exact e
  · rintro ⟨he, rfl⟩
    rw [orderOf_r, ZMod.val_natCast_of_lt (by have := NeZero.ne n; omega),
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd (even_iff_two_dvd.mp he))]
    exact Nat.div_div_self (even_iff_two_dvd.mp he) (NeZero.ne n)

/-- The order-m rotations are the generators of the unique subgroup of size m. -/
private theorem rotCount (m : ℕ) :
    Nat.card {i : ZMod n // orderOf (r i) = m} = if m ∣ n then Nat.totient m else 0 := by
  classical
  simp_rw [fun i : ZMod n => (rotation i).1]
  split_ifs with hd
  · let H := zmultiples (↑(n/m) : ZMod n)
    have hc : Nat.card H = m := by
      unfold H
      rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne n),
        Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd (NeZero.ne n)]
    have gen (i : ZMod n) (hi : addOrderOf i = m) : zmultiples i = H := by
      rw [IsAddCyclic.addSubgroup_eq_iff_card_eq, Nat.card_zmultiples, hi, hc]
    let e : {i : ZMod n // addOrderOf i = m} ≃ {j : H // addOrderOf j = m} :=
      { toFun := fun i => ⟨⟨i.val, (gen i.val i.property) ▸ mem_zmultiples i.val⟩,
          by rw [addOrderOf_mk, i.property]⟩
        invFun := fun j => ⟨j.val.val, (addOrderOf_coe j.val).trans j.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsAddCyclic.card_addOrderOf_eq_totient (by rw [← Nat.card_eq_fintype_card, hc])
  · have empty (i : ZMod n) : addOrderOf i ≠ m := by
      intro hi
      apply hd
      simpa only [hi, ZMod.card] using (addOrderOf_dvd_card (x := i))
    simp [Nat.card_eq_fintype_card, empty]

private theorem splitCount (m : ℕ) :
    Nat.card {g : DihedralGroup n // orderOf g = m} =
      (if m ∣ n then Nat.totient m else 0) + (if m = 2 then n else 0) := by
  classical
  let e : {g : DihedralGroup n // orderOf g = m} ≃
      {i : ZMod n // orderOf (r i) = m} ⊕ {i : ZMod n // orderOf (sr i) = m} :=
    (Equiv.subtypeEquiv equivSum (q := fun z => orderOf (equivSum.symm z) = m)
      (fun g => by cases g <;> rfl)).trans Equiv.subtypeSum
  rw [Nat.card_congr e, Nat.card_sum, rotCount]
  by_cases h : m = 2
  · simp [h, Nat.card_eq_fintype_card, Fintype.card_subtype, ZMod.card]
  · simp [h, Ne.symm h, Nat.card_eq_fintype_card]

theorem certificate (n : ℕ) [NeZero n] :
    (∀ i : ZMod n, (sr i)^2 = 1 ∧ sr i ≠ 1 ∧ orderOf (sr i) = 2) ∧
    (∀ i : ZMod n, orderOf (r i) = addOrderOf i ∧ orderOf (r i) = n / Nat.gcd n i.val) ∧
    (∀ g : DihedralGroup n, orderOf g = 2 ↔
      (∃ i : ZMod n, g = sr i) ∨ Even n ∧ g = r ↑(n/2 : ℕ)) ∧
    ∀ m : ℕ, 1 ≤ m → Nat.card {g : DihedralGroup n // orderOf g = m} =
      if m = 1 then 1 else if m = 2 then (if Even n then n+1 else n)
      else if m ∣ n then Nat.totient m else 0 := by
  refine ⟨fun i => ⟨by rw [sq, sr_mul_self], by simp [← r_zero], orderOf_sr i⟩, rotation, ?_, ?_⟩
  · rintro (i|i)
    · simp [half]
    · simp
  · intro m _
    rw [splitCount]
    by_cases h : m = 1
    · simp [h]
    by_cases h₂ : m = 2
    · simp [h₂, even_iff_two_dvd, Nat.totient_two, add_comm]; split <;> simp
    simp [h, h₂]

end Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Orders

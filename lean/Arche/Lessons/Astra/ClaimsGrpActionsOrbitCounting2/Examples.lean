import Mathlib
import Arche.Drills.Items.Colourings

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting2.Examples

noncomputable section

def maps : Finset (Fin 2 → Fin 2) := {id, fun _ => 0}

theorem benchMaps :
    maps.card = 2 ∧ (∀ f ∈ maps, ∀ g ∈ maps, f ∘ g ∈ maps) ∧
      (∑ f ∈ maps, ((Finset.univ.filter fun x => f x = x).card : ℚ)) / maps.card = 3 / 2 := by
  have hn : (id : Fin 2 → Fin 2) ≠ (fun _ => 0) := fun h =>
    one_ne_zero (α := Fin 2) (congrFun h 1)
  have hc : maps.card = 2 := Finset.card_pair hn
  refine ⟨hc, ?_, ?_⟩
  · intro f hf g hg
    simp only [maps, Finset.mem_insert, Finset.mem_singleton] at hf hg ⊢
    rcases hf with rfl | rfl
    · exact hg
    · exact Or.inr rfl
  · rw [hc, maps, Finset.sum_pair hn]
    have he : (Finset.univ.filter fun x : Fin 2 => 0 = x).card = 1 := by decide
    norm_num [he]

theorem benchSigns :
    Fintype.card ℤˣ = 2 ∧ (∀ x : ℤ, (-1 : ℤˣ) • x = -x) ∧
    Infinite (MulAction.orbitRel.Quotient ℤˣ ℤ) ∧
    {x : ℤ | (1 : ℤˣ) • x = x}.Infinite := by
  refine ⟨by decide, fun x => by change (-1 : ℤ) * x = -x; ring, ?_, by simpa using (Set.infinite_univ : (Set.univ : Set ℤ).Infinite)⟩
  let f : ℕ → MulAction.orbitRel.Quotient ℤˣ ℤ := fun n =>
    Quotient.mk (MulAction.orbitRel ℤˣ ℤ) (n : ℤ)
  apply Infinite.of_injective f
  intro m n h
  obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact h))
  change (u : ℤ) * (n : ℤ) = (m : ℤ) at hu
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp at hu <;> omega

def shift (m : ℤ) (x : ZMod 3) : ZMod 3 := m + x

theorem benchRemainders :
    (∀ x, shift 0 x = x) ∧ (∀ (m n : ℤ) x, shift (m + n) x = shift m (shift n x)) ∧
    (∀ x y, ∃ m, shift m x = y) ∧
    ∀ m : ℤ, {x | shift m x = x}.ncard = if 3 ∣ m then 3 else 0 := by
  refine ⟨fun x => by simp [shift], fun m n x => by simp [shift, add_assoc], ?_, ?_⟩
  · intro x y
    exact ⟨(y - x).val, by simp [shift]⟩
  · intro m
    have e : (m : ZMod 3) = 0 ↔ 3 ∣ m := ZMod.intCast_zmod_eq_zero_iff_dvd m 3
    by_cases h : 3 ∣ m <;> simp [shift, e, h, Set.ncard_univ]

theorem bench : (type_of% benchMaps) ∧ (type_of% benchSigns) ∧ (type_of% benchRemainders) :=
  ⟨benchMaps, benchSigns, benchRemainders⟩

open Finset

theorem gcd (n a : ℕ) (hn : 1 ≤ n) (_ha : 1 ≤ a) :
    n ∣ (∑ j ∈ range n, a ^ Nat.gcd (j + 1) n) ∧
    (n.Prime → n ∣ a ^ n - a) := by
  have : NeZero n := ⟨by omega⟩
  let f (j : ℕ) := a ^ Nat.gcd n j
  have he : (∑ j ∈ range n, a ^ Nat.gcd (j + 1) n) = ∑ j ∈ range n, f j := by
    have h := (sum_range_succ' f n).symm.trans (sum_range_succ f n)
    have h0 : f 0 = f n := by simp [f]
    rw [h0] at h
    exact (sum_congr rfl fun j _ => congrArg (a ^ ·) (Nat.gcd_comm (j + 1) n)).trans
      (Nat.add_right_cancel h)
  have hd : n ∣ ∑ j ∈ range n, f j := by
    have h := Arche.Drills.Items.Colourings.necklace_count n (Fin a)
    simp only [Nat.card_fin] at h
    exact ⟨_, h.symm⟩
  refine ⟨he.symm ▸ hd, ?_⟩
  intro hp
  have hsum : (∑ j ∈ range n, f j) = (n - 1) * a + a ^ n := by
    conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel hn]
    rw [sum_range_succ']
    have hone : ∀ j ∈ range (n - 1), f (j + 1) = a := by
      intro j hj
      have hj' := mem_range.mp hj
      have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
        (show 0 < j + 1 by omega) (by omega))
      simp [f, hc.gcd_eq_one]
    rw [sum_congr rfl hone]
    simp [f]
  rw [hsum] at hd
  have h := Nat.dvd_sub hd (dvd_mul_right n a)
  have hna : n * a = (n - 1) * a + a := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  rw [hna, Nat.add_sub_add_left] at h
  exact h

end
end Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting2.Examples


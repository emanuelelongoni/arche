import Mathlib

namespace Arche.Lessons.Astra.ClaimsRingResiduesClasses2.Division
open Finset

private lemma incompatible {R : Type*} [CommRing R] {c : R} (h : ∃ u, c * u = 1) :
    ¬ ∃ d, d ≠ 0 ∧ c * d = 0 := by
  obtain ⟨u, hu⟩ := h
  rintro ⟨d, hd, hz⟩
  apply hd
  calc
    d = (c * u) * d := by rw [hu, one_mul]
    _ = (c * d) * u := by ring
    _ = 0 := by rw [hz, zero_mul]

theorem invert_or_kill :
    (7 : ZMod 12) * 7 = 1 ∧ (4 : ZMod 12) * 3 = 0 ∧ (∀ k : ZMod 12, 2 * k ≠ 1) ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ c : ℤ, let g := Int.gcd c n
      (g = 1 → ∃ u : ZMod n, c * u = 1) ∧
      (1 < g → (c : ZMod n) * ↑(n/g) = 0 ∧ (↑(n/g) : ZMod n) ≠ 0 ∧
        ¬ ∃ u : ZMod n, c * u = 1) ∧
      (¬ (n : ℤ) ∣ c → Xor (∃ u : ZMod n, c * u = 1)
        (∃ d : ZMod n, d ≠ 0 ∧ c * d = 0)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro n hn c g
  have hi (h : g = 1) : ∃ u : ZMod n, c * u = 1 := by
    refine ⟨(Int.gcdA c n : ZMod n), ?_⟩
    have e := Int.gcd_eq_gcd_ab c n
    change (g : ℤ) = _ at e
    rw [h] at e
    have e' := congrArg (fun i : ℤ => (i : ZMod n)) e
    simpa using e'.symm
  have hk (h : 1 < g) : (c : ZMod n) * ↑(n/g) = 0 ∧ (↑(n/g) : ZMod n) ≠ 0 ∧
      ¬ ∃ u : ZMod n, c * u = 1 := by
    have hg : g ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right c n)
    have hz : (↑(n/g) : ZMod n) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hn hg) (by omega))
        (Nat.div_lt_self hn h)
    have eq : (c : ZMod n) * ↑(n/g) = 0 := by
      obtain ⟨k,hk⟩ := Int.gcd_dvd_left c n
      change c = (g : ℤ) * k at hk
      rw [hk, Int.cast_mul, Int.cast_natCast, mul_right_comm, ← Nat.cast_mul,
        Nat.mul_div_cancel' hg, ZMod.natCast_self, zero_mul]
    exact ⟨eq, hz, fun hu => incompatible hu ⟨_, hz, eq⟩⟩
  refine ⟨hi,hk,fun _ => ?_⟩
  have hpos : 0 < g := Int.gcd_pos_of_ne_zero_right c (by omega)
  rcases eq_or_lt_of_le hpos with h|h
  · exact Or.inl ⟨hi h.symm, incompatible (hi h.symm)⟩
  · exact Or.inr ⟨(hk h).2.2, _, (hk h).2.1, (hk h).1⟩

private lemma common {K : Type*} [Field K] (s : Finset ℕ) (h : ∀ i ∈ s, (i : K) ≠ 0) :
    (∑ i ∈ s, (i : K)⁻¹) * ∏ i ∈ s, (i : K) =
      ∑ i ∈ s, ∏ j ∈ s.erase i, (j : K) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← mul_prod_erase s (fun j => (j : K)) hi, inv_mul_cancel_left₀ (h i hi)]

private lemma cancelInverses (p : ℕ) [Fact p.Prime] (ho : Odd p) :
    ∑ i ∈ Ico 1 p, (i : ZMod p)⁻¹ = 0 := by
  have hn : (2 : ZMod p) ≠ 0 := by
    have hp := (Fact.out : p.Prime).two_le
    obtain ⟨k,hk⟩ := ho
    have : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp this
  calc
    _ = ∑ a ∈ (univ : Finset (ZMod p)).erase 0, a⁻¹ := by
      apply sum_bij' (fun i _ => (i : ZMod p)) (fun a _ => a.val)
      · intro i hi
        obtain ⟨hi,hp⟩ := mem_Ico.mp hi
        exact mem_erase.mpr ⟨mt (ZMod.natCast_eq_zero_iff i p).mp
          (Nat.not_dvd_of_pos_of_lt hi hp), mem_univ _⟩
      · intro a ha
        have n := (mem_erase.mp ha).1
        exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).mp n), a.val_lt⟩
      · intro i hi; exact ZMod.val_natCast_of_lt (mem_Ico.mp hi).2
      · intro a _; exact ZMod.natCast_zmod_val a
      · intro i _; rfl
    _ = ∑ a : ZMod p, a⁻¹ := by rw [sum_erase_eq_of_mem (mem_univ _)]; simp
    _ = ∑ a : ZMod p, a := Equiv.sum_comp (Equiv.inv (ZMod p)) id
    _ = 0 := by
      have e : -(∑ a : ZMod p, a) = ∑ a : ZMod p, a := by
        rw [← sum_neg_distrib]
        exact Equiv.sum_comp (Equiv.neg (ZMod p)) id
      apply (mul_eq_zero.mp _).resolve_left hn
      rw [two_mul, ← e] -- pair each residue with its negative
      exact neg_add_cancel _

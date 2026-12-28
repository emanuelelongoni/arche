import Mathlib

namespace Arche.Lessons.Astra.ClaimsFourierSeries1.Gap
open Finset AddChar ZMod
noncomputable section

/-- Shift the sum on a common period by one step of the given progression. -/
lemma cancel {N D : ℕ} [NeZero N] [NeZero D] (π : ZMod N →+* ZMod D)
    (d : ℕ) (hd : 0 < d) (hlt : d < D)
    (f : ZMod N → ℂ) (hf : ∀ x, f (x+d) = f x) :
    ∑ x, stdAddChar (π x) * f x = 0 := by
  have h : stdAddChar (d : ZMod D) ≠ 1 := by
    intro e
    exact Nat.not_dvd_of_pos_of_lt hd hlt ((natCast_eq_zero_iff d D).mp
      (injective_stdAddChar (e.trans stdAddChar.map_zero_eq_one.symm)))
  have e : (∑ x, stdAddChar (π x) * f x) * stdAddChar (d : ZMod D) =
      ∑ x, stdAddChar (π x) * f x := by
    rw [sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight (d : ZMod N))
    intro x
    change _ = stdAddChar (π (x+d)) * f (x+d)
    rw [hf, map_add, map_natCast π, map_add_eq_mul]
    ring
  exact (mul_eq_zero.mp (show (∑ x, stdAddChar (π x) * f x) *
    (stdAddChar (d : ZMod D) - 1) = 0 by rw [mul_sub, e, mul_one, sub_self])).resolve_right
      (sub_ne_zero.mpr h)

theorem certificate {ι : Type*} [Fintype ι] [Nontrivial ι]
    (r : ι → ℤ) (d : ι → ℕ) (pos : ∀ i, 0 < d i)
    (cover : ∀ x : ℤ, ∃! i, (d i : ℤ) ∣ x - r i)
    (j : ι) (maximal : ∀ i, d i ≤ d j) :
    ∃ i, i ≠ j ∧ d i = d j := by
  classical
  by_contra! unique
  have smaller (i) (h : i ≠ j) := lt_of_le_of_ne (maximal i) (unique i h)
  obtain ⟨i, hi⟩ := exists_ne j
  have big : 1 < d j := lt_of_le_of_lt (pos i) (smaller i hi)
  let N := ∏ i, d i
  have : NeZero N := ⟨(prod_pos (fun i _ => pos i)).ne'⟩
  have : NeZero (d j) := ⟨(pos j).ne'⟩
  let π (i : ι) := castHom (show d i ∣ N from dvd_prod_of_mem d (mem_univ i)) (ZMod (d i))
  let f (i : ι) (x : ZMod N) : ℂ := if π i x = (r i : ZMod (d i)) then 1 else 0
  have total (x : ZMod N) : ∑ i, f i x = 1 := by
    have test (i : ι) : π i x = (r i : ZMod (d i)) ↔
        (d i : ℤ) ∣ (x.val : ℤ) - r i := by
      rw [← CharP.intCast_eq_zero_iff (ZMod (d i)) (d i), Int.cast_sub, sub_eq_zero,
        Int.cast_natCast]
      have e := map_natCast (π i) x.val
      rw [natCast_zmod_val] at e
      rw [e]
    obtain ⟨k,hk,hu⟩ := cover x.val
    rw [sum_eq_single k]
    · exact ite_eq_left ((test k).mpr hk)
    · intro l _ hl
      exact ite_eq_right (fun he => hl (hu l ((test l).mp he)))
    · simp
  let c (i : ι) := ∑ x, stdAddChar (π j x) * f i x
  have allzero : ∑ i, c i = 0 := by
    unfold c
    rw [sum_comm]
    simp only [← mul_sum, total]
    exact cancel (π j) 1 (by decide) big (fun _ => 1) (fun _ => rfl)
  have single : c j = 0 := by
    rw [sum_eq_single j] at allzero
    · exact allzero
    · intro l _ hl
      apply cancel (π j) (d l) (pos l) (smaller l hl)
      intro x
      simp only [f, map_add, map_natCast, ZMod.natCast_self, add_zero]
    · simp
  let S := univ.filter fun x : ZMod N => π j x = (r j : ZMod (d j))
  have nonempty : S.Nonempty := ⟨(r j : ZMod N), mem_filter.mpr ⟨mem_univ _, map_intCast _ _⟩⟩
  have calcS : c j = S.card * stdAddChar (r j : ZMod (d j)) := by
    unfold c f
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    change ∑ x ∈ S, stdAddChar (π j x) = _
    rw [sum_congr rfl (g := fun _ => stdAddChar (r j : ZMod (d j))) (fun _ hx =>
      congrArg stdAddChar (mem_filter.mp hx).2), sum_const, nsmul_eq_mul]
  rw [calcS] at single
  have hn : stdAddChar (r j : ZMod (d j)) ≠ 0 := by
    intro e
    have := Circle.norm_coe (toCircle (r j : ZMod (d j)))
    rw [← stdAddChar_apply, e, norm_zero] at this
    exact zero_ne_one this
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr nonempty).ne') hn single

end
end Arche.Lessons.Astra.ClaimsFourierSeries1.Gap

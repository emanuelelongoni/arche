import Arche.Lessons.Modular.PowerSums

/-! Selections of vectors with sum zero modulo a prime. -/

namespace Arche.Lessons.Next.N5Remainders.VectorSelections
open Finset MvPolynomial
open Arche.Lessons.Modular.PowerSums (chevalley)

variable {p : ℕ} [hp : Fact p.Prime]

/-- By Fermat's theorem `x ^ (p - 1)` tells whether `x` is `0`. -/
lemma flag (x : ZMod p) : x ^ (p - 1) = if x ≠ 0 then 1 else 0 := by
  split_ifs with h
  · exact ZMod.pow_card_sub_one_eq_one h
  · rw [not_ne_iff.mp h, zero_pow (Nat.sub_pos_of_lt hp.out.one_lt).ne']

/-- One equation `∑ c k i X_i ^ (p - 1) = 0` for each `k`. A common zero other than `0` gives
a non-empty set of positions, the set of all `i` with `x_i ≠ 0`. -/
lemma common {ι : Type*} [Fintype ι] {n : ℕ} (c : ι → Fin n → ℤ)
    (h : Fintype.card ι * (p - 1) < n) :
    ∃ I : Finset (Fin n), I.Nonempty ∧ ∀ k, (p : ℤ) ∣ ∑ i ∈ I, c k i := by
  have hp1 := hp.out.one_lt
  let f (k : ι) : MvPolynomial (Fin n) (ZMod p) := ∑ i, C (c k i : ZMod p) * X i ^ (p - 1)
  have hd (k : ι) : (f k).totalDegree ≤ p - 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X_pow, zero_add])
  have deg : ∑ k, (f k).totalDegree < Fintype.card (Fin n) := by
    apply lt_of_le_of_lt (sum_le_sum fun k _ => hd k)
    simpa using h
  obtain ⟨x, hx, he⟩ := chevalley f deg (by simp [f, zero_pow (show p - 1 ≠ 0 by omega)])
  refine ⟨univ.filter fun i => x i ≠ 0, ?_, fun k => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  · have hh := he k
    simp only [f, map_sum, map_mul, eval_C, eval_X, map_pow, flag, mul_ite, mul_zero, mul_one,
      ← sum_filter] at hh
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
    exact hh

/-- The list for (b): `p - 1` times `(1, 0)`, then `p - 1` times `(0, 1)`. -/
def list (p : ℕ) (i : Fin (2 * p - 2)) : ℤ × ℤ := if i.val < p - 1 then (1, 0) else (0, 1)

omit hp in
/-- The two kinds have `p - 1` positions each. -/
lemma kinds (p : ℕ) :
    #{i : Fin (2 * p - 2) | i.val < p - 1} = p - 1 ∧
    #{i : Fin (2 * p - 2) | ¬ i.val < p - 1} = p - 1 := by
  have h1 : #{i : Fin (2 * p - 2) | i.val < p - 1} = p - 1 := by
    rw [Fin.card_filter_val_lt]; omega
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * p - 2))))
    (fun i => i.val < p - 1)
  rw [card_univ, Fintype.card_fin] at h2
  omega

/-- Certifies `x.nt.remainders.selections.solution`. -/
theorem selections :
    (∀ a : Fin (2 * p - 1) → ℤ × ℤ, ∃ I : Finset (Fin (2 * p - 1)), I.Nonempty ∧
      (p : ℤ) ∣ (∑ i ∈ I, a i).1 ∧ (p : ℤ) ∣ (∑ i ∈ I, a i).2) ∧
    (#{i | list p i = (1, 0)} = p - 1 ∧ #{i | list p i = (0, 1)} = p - 1 ∧
      ¬ ∃ I : Finset (Fin (2 * p - 2)), I.Nonempty ∧
        (p : ℤ) ∣ (∑ i ∈ I, list p i).1 ∧ (p : ℤ) ∣ (∑ i ∈ I, list p i).2) ∧
    (∀ a : Fin (3 * p - 2) → ℤ × ℤ, ∃ I : Finset (Fin (3 * p - 2)), (#I = p ∨ #I = 2 * p) ∧
      (p : ℤ) ∣ (∑ i ∈ I, a i).1 ∧ (p : ℤ) ∣ (∑ i ∈ I, a i).2) := by
  have hp1 := hp.out.one_lt
  refine ⟨fun a => ?_, ⟨?_, ?_, ?_⟩, fun a => ?_⟩
  · -- Step 1
    obtain ⟨I, hI, h⟩ := common (p := p) ![fun i => (a i).1, fun i => (a i).2]
      (by rw [Fintype.card_fin]; omega)
    refine ⟨I, hI, ?_, ?_⟩
    · rw [Prod.fst_sum]; exact h 0
    · rw [Prod.snd_sum]; exact h 1
  · rw [← (kinds p).1]
    congr 1; ext i
    by_cases h : i.val < p - 1 <;> simp [list, h] <;> omega
  · rw [← (kinds p).2]
    congr 1; ext i
    by_cases h : i.val < p - 1 <;> simp [list]
  · -- Step 2
    rintro ⟨I, hI, h1, h2⟩
    have hu : (∑ i ∈ I, list p i).1 = #{i ∈ I | i.val < p - 1} := by
      rw [Prod.fst_sum, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i.val < p - 1 <;> simp [list, h]
    have hv : (∑ i ∈ I, list p i).2 = #{i ∈ I | ¬ i.val < p - 1} := by
      rw [Prod.snd_sum, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i.val < p - 1 <;> simp [list, h]
    rw [hu, Int.natCast_dvd_natCast] at h1
    rw [hv, Int.natCast_dvd_natCast] at h2
    have b1 : #{i ∈ I | i.val < p - 1} ≤ p - 1 :=
      (card_le_card (filter_subset_filter _ (subset_univ I))).trans (kinds p).1.le
    have b2 : #{i ∈ I | ¬ i.val < p - 1} ≤ p - 1 :=
      (card_le_card (filter_subset_filter _ (subset_univ I))).trans (kinds p).2.le
    have z1 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
    have z2 := Nat.eq_zero_of_dvd_of_lt h2 (by omega)
    have := card_filter_add_card_filter_not (s := I) (fun i => i.val < p - 1)
    have := card_pos.mpr hI
    omega
  · -- Step 3
    obtain ⟨I, hI, h⟩ := common (p := p) ![fun i => (a i).1, fun i => (a i).2, fun _ => 1]
      (by rw [Fintype.card_fin]; omega)
    refine ⟨I, ?_, ?_, ?_⟩
    · have h3 : (p : ℤ) ∣ ∑ i ∈ I, 1 := h 2
      rw [sum_const, nsmul_one, Int.natCast_dvd_natCast] at h3
      obtain ⟨k, hk⟩ := h3
      have h4 := card_pos.mpr hI
      have h5 : #I ≤ 3 * p - 2 := by simpa using card_le_univ I
      have k1 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have k2 : k < 3 := by
        by_contra! hc
        have := Nat.mul_le_mul_left p hc
        omega
      interval_cases k <;> omega
    · rw [Prod.fst_sum]; exact h 0
    · rw [Prod.snd_sum]; exact h 1

end Arche.Lessons.Next.N5Remainders.VectorSelections

import Mathlib

namespace Arche.Lessons.Transcendence.Siegel
open Finset

private lemma count {M N D : ℕ} (h : M < N) (hd : 0 < D) :
    let B := ⌊(D : ℝ) ^ ((M : ℝ) / ↑(N-M))⌋₊
    (D * (B+1)) ^ M < (B+1) ^ N := by
  intro B
  have hp : 0 < N-M := by omega
  have hr := pow_lt_pow_left₀ (Nat.lt_floor_add_one ((D : ℝ) ^ ((M : ℝ) / ↑(N-M))))
    (by positivity) hp.ne'
  rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ (by positivity),
    Real.rpow_natCast] at hr
  have hl : D ^ M < (B+1) ^ (N-M) := by exact_mod_cast hr
  rw [mul_pow]
  exact (Nat.mul_lt_mul_of_pos_right hl (by positivity : 0 < (B+1)^M)).trans_eq
    (by rw [← pow_add, Nat.sub_add_cancel h.le])

private lemma shift {A B : ℕ} {a x : ℤ} (ha : |a| ≤ (A : ℤ))
    (hx : 0 ≤ x) (hb : x ≤ (B : ℤ)) :
    0 ≤ a*x - min a 0 * B ∧ a*x - min a 0 * B ≤ (A : ℤ)*B := by
  rcases abs_le.mp ha with ⟨hl,hu⟩
  rcases le_total a 0 with h|h
  · rw [min_eq_left h]
    constructor <;> nlinarith
  · rw [min_eq_right h]
    constructor <;> nlinarith

/-- nt.transc.siegel.proof. Translate each row by its minimum before counting. -/
theorem siegel {M N : ℕ} (_hm : 1 ≤ M) (h : M < N) (A : ℕ) (ha : 1 ≤ A)
    (a : Fin M → Fin N → ℤ) (bound : ∀ i j, |a i j| ≤ (A : ℤ)) :
    ∃ x : Fin N → ℤ, x ≠ 0 ∧ (∀ i, ∑ j, a i j * x j = 0) ∧
      ∀ j, (↑|x j| : ℝ) ≤ ((N : ℝ)*A) ^ ((M : ℝ) / ↑(N-M)) := by
  let D := N*A
  have hd : 0 < D := Nat.mul_pos (by omega) ha
  let B := ⌊(D : ℝ) ^ ((M : ℝ) / ↑(N-M))⌋₊
  let row (v : Fin N → Fin (B+1)) (i : Fin M) :=
    ∑ j, (a i j * (v j).val - min (a i j) 0 * (B : ℤ))
  have limits (v) (i) : 0 ≤ row v i ∧ row v i < (↑(D*(B+1)) : ℤ) := by
    have hs (j) := shift (B := B) (x := (v j : Fin (B+1)).val) (bound i j)
      (by positivity) (by exact_mod_cast Nat.le_of_lt_succ (v j).isLt)
    refine ⟨sum_nonneg fun j _ => (hs j).1, ?_⟩
    calc
      row v i ≤ ∑ _j : Fin N, (A : ℤ)*B := sum_le_sum fun j _ => (hs j).2
      _ = (D : ℤ)*B := by simp [D]; ring
      _ < _ := by push_cast; nlinarith
  let imageRow (v) (i) : Fin (D*(B+1)) :=
    ⟨(row v i).toNat, (Int.toNat_lt (limits v i).1).mpr (limits v i).2⟩
  obtain ⟨v,w,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt imageRow
    (by simpa [Fintype.card_fun, B] using count h hd)
  refine ⟨fun j => (v j).val - ((w j).val : ℤ), ?_, ?_, ?_⟩
  · intro he
    apply ne
    funext j
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp (show ((v j).val : ℤ) - (w j).val = 0 from congrFun he j)
  · intro i
    have e := congrArg (fun z : Fin (D*(B+1)) => (z.val : ℤ)) (congrFun eq i)
    simp only [imageRow, Int.toNat_of_nonneg (limits _ _).1] at e
    simp only [row, sum_sub_distrib] at e
    simp only [mul_sub, sum_sub_distrib, sub_left_inj.mp e, sub_self]
  · intro j
    have hv := (v j).isLt
    have hw := (w j).isLt
    have hb : |((v j).val : ℤ) - (w j).val| ≤ (B : ℤ) := abs_le.mpr (by omega)
    refine le_trans (b := (B : ℝ)) (by exact_mod_cast hb) ?_
    simpa [B,D] using Nat.floor_le (by positivity :
      0 ≤ (D : ℝ) ^ ((M : ℝ) / ↑(N-M)))

end Arche.Lessons.Transcendence.Siegel

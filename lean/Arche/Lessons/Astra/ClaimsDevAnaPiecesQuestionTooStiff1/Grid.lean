import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Grid

open Finset

abbrev Field := ℕ → ℕ → ℝ

def Solves (m : ℕ) (v : Field) : Prop :=
  (∀ i ≤ m, v i 0 = 0 ∧ v i m = 0 ∧ v 0 i = 0 ∧ v m i = 0) ∧
  ∀ i < m-1, ∀ j < m-1, 4*v (i+1) (j+1) - v i (j+1) - v (i+2) (j+1) -
    v (i+1) j - v (i+1) (j+2) = 1 / (m : ℝ)^2

noncomputable def vol (m : ℕ) (v : Field) : ℝ :=
  (∑ i ∈ range (m-1), ∑ j ∈ range (m-1), v (i+1) (j+1)) / (m : ℝ)^2

private def flux (u v : ℕ → ℝ) (i : ℕ) := u (i+1)*v i - v (i+1)*u i

private lemma cancel {m : ℕ} (hm : 0 < m) (u v : ℕ → ℝ)
    (u0 : u 0 = 0) (um : u m = 0) (v0 : v 0 = 0) (vm : v m = 0) :
    (∑ i ∈ range (m-1), (flux u v (i+1) - flux u v i)) = 0 := by
  rw [sum_range_sub]
  simp [flux, Nat.sub_add_cancel hm, u0, um, v0, vm]

/-- Summing the fluxes in both directions cancels all interior edges. -/
theorem reciprocal {m : ℕ} (hm : 0 < m) {u v : Field} (hu : Solves m u) (hv : Solves m v) :
    vol m u = vol m v := by
  let row (i j : ℕ) := flux (u (i+1)) (v (i+1)) j
  let col (j i : ℕ) := flux (fun k => u k (j+1)) (fun k => v k (j+1)) i
  have hr (i : ℕ) (hi : i ∈ range (m-1)) :
      (∑ j ∈ range (m-1), (row i (j+1) - row i j)) = 0 := by
    have h : i+1 ≤ m := by rw [mem_range] at hi; omega
    exact cancel hm _ _ (hu.1 _ h).1 (hu.1 _ h).2.1 (hv.1 _ h).1 (hv.1 _ h).2.1
  have hc (j : ℕ) (hj : j ∈ range (m-1)) :
      (∑ i ∈ range (m-1), (col j (i+1) - col j i)) = 0 := by
    have h : j+1 ≤ m := by rw [mem_range] at hj; omega
    exact cancel hm (fun k => u k (j+1)) (fun k => v k (j+1))
      (hu.1 _ h).2.2.1 (hu.1 _ h).2.2.2 (hv.1 _ h).2.2.1 (hv.1 _ h).2.2.2
  have he (i : ℕ) (hi : i ∈ range (m-1)) (j : ℕ) (hj : j ∈ range (m-1)) :
      (u (i+1) (j+1) - v (i+1) (j+1)) / (m:ℝ)^2 =
      (row i (j+1) - row i j) + (col j (i+1) - col j i) := by
    have h₁ := hu.2 i (mem_range.mp hi) j (mem_range.mp hj)
    have h₂ := hv.2 i (mem_range.mp hi) j (mem_range.mp hj)
    unfold row col flux
    rw [div_eq_mul_one_div, ← h₂, sub_mul]
    linear_combination v (i+1) (j+1) * (h₁ - h₂)
  apply sub_eq_zero.mp
  unfold vol
  rw [← sub_div, ← sum_sub_distrib, sum_div]
  simp_rw [← sum_sub_distrib, sum_div]
  rw [sum_congr rfl (fun i hi => sum_congr rfl (he i hi))]
  simp only [sum_add_distrib]
  rw [sum_eq_zero hr, zero_add, sum_comm]
  exact sum_eq_zero hc

private def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n

private lemma accum_eq (f : ℕ → ℕ) (n : ℕ) :
    accum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accum, ih, sum_range_succ]

/-- The nodal numerators have common denominator m²d. -/
private def Checked (m d t : ℕ) (a : ℕ → ℕ → ℕ) : Prop :=
  (∀ i : Fin (m+1), a i 0 = 0 ∧ a i m = 0 ∧ a 0 i = 0 ∧ a m i = 0) ∧
  (∀ i j : Fin (m-1), 4*a (i.val+1) (j.val+1) =
    a i.val (j.val+1) + a (i.val+2) (j.val+1) +
    a (i.val+1) j.val + a (i.val+1) (j.val+2) + d) ∧
  accum (fun i => accum (fun j => a (i+1) (j+1)) (m-1)) (m-1) = t

private noncomputable def nodal (m d : ℕ) (a : ℕ → ℕ → ℕ) : Field :=
  fun i j => (a i j : ℝ) / ((m:ℝ)^2*d)

variable {m d t : ℕ} {a : ℕ → ℕ → ℕ}

private lemma solves (hm : 0 < m) (hd : 0 < d) (h : Checked m d t a) :
    Solves m (nodal m d a) := by
  constructor
  · intro i hi
    have hb := h.1 ⟨i, by omega⟩
    dsimp at hb
    simp [nodal, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  · intro i hi j hj
    have hc := congrArg (Nat.cast : ℕ → ℝ) (h.2.1 ⟨i, hi⟩ ⟨j, hj⟩)
    push_cast at hc
    unfold nodal
    field_simp
    linarith

private lemma exactVol (h : Checked m d t a) :
    vol m (nodal m d a) = (t:ℝ) / ((m:ℝ)^2*d) / (m:ℝ)^2 := by
  rw [← h.2.2]
  simp only [vol, nodal, accum_eq, Nat.cast_sum, sum_div]

private def lookup (rows : List (List ℕ)) (i j : ℕ) := (rows[i]?.getD [])[j]?.getD 0

set_option maxHeartbeats 4000000

private def grid2 : ℕ → ℕ → ℕ := lookup
  [[0, 0, 0],
  [0, 1, 0],
  [0, 0, 0]]

private theorem ok2 : Checked 2 4 1 grid2 := by
  unfold Checked
  constructor
  · decide +kernel
  constructor <;> decide +kernel

theorem two {v : Field} (h : Solves 2 v) :
    vol 2 v = 1 / 64 := by
  rw [reciprocal (by decide) h (solves (by decide) (by decide) ok2),
    exactVol ok2]
  norm_num

private def grid4 : ℕ → ℕ → ℕ := lookup
  [[0, 0, 0, 0, 0],
  [0, 11, 14, 11, 0],
  [0, 14, 18, 14, 0],
  [0, 11, 14, 11, 0],
  [0, 0, 0, 0, 0]]

private theorem ok4 : Checked 4 16 118 grid4 := by
  unfold Checked
  constructor
  · decide +kernel
  constructor <;> decide +kernel

theorem four {v : Field} (h : Solves 4 v) :
    vol 4 v = 59 / 2048 := by
  rw [reciprocal (by decide) h (solves (by decide) (by decide) ok4),
    exactVol ok4]
  norm_num

private def grid8 : ℕ → ℕ → ℕ := lookup
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 619, 966, 1146, 1202, 1146, 966, 619, 0],
  [0, 966, 1555, 1872, 1972, 1872, 1555, 966, 0],
  [0, 1146, 1872, 2271, 2398, 2271, 1872, 1146, 0],
  [0, 1202, 1972, 2398, 2534, 2398, 1972, 1202, 0],
  [0, 1146, 1872, 2271, 2398, 2271, 1872, 1146, 0],
  [0, 966, 1555, 1872, 1972, 1872, 1555, 966, 0],
  [0, 619, 966, 1146, 1202, 1146, 966, 619, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0]]

private theorem ok8 : Checked 8 544 74474 grid8 := by
  unfold Checked
  constructor
  · decide +kernel
  constructor <;> decide +kernel

theorem eight {v : Field} (h : Solves 8 v) :
    vol 8 v = 37237 / 1114112 := by
  rw [reciprocal (by decide) h (solves (by decide) (by decide) ok8),
    exactVol ok8]
  norm_num

private def grid16 : ℕ → ℕ → ℕ := lookup
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 150236161755, 252991759766, 327009592442, 381037491266, 419748925786, 445855398678, 460953871354, 465897019106, 460953871354, 445855398678, 419748925786, 381037491266, 327009592442, 252991759766, 150236161755, 0],
  [0, 252991759766, 439760157379, 579047991248, 682430319348, 757141685712, 807757670084, 837101940144, 846719206228, 837101940144, 807757670084, 757141685712, 682430319348, 579047991248, 439760157379, 252991759766, 0],
  [0, 327009592442, 579047991248, 772030768335, 917532981678, 1023668700142, 1095970528314, 1138015885422, 1151814798030, 1138015885422, 1095970528314, 1023668700142, 917532981678, 772030768335, 579047991248, 327009592442, 0],
  [0, 381037491266, 682430319348, 917532981678, 1097041011399, 1229068477376, 1319478730120, 1372215147712, 1389547087560, 1372215147712, 1319478730120, 1229068477376, 1097041011399, 917532981678, 682430319348, 381037491266, 0],
  [0, 419748925786, 757141685712, 1023668700142, 1229068477376, 1381124340355, 1485699639590, 1546857760258, 1566982129298, 1546857760258, 1485699639590, 1381124340355, 1229068477376, 1023668700142, 757141685712, 419748925786, 0],
  [0, 445855398678, 807757670084, 1095970528314, 1319478730120, 1485699639590, 1600376600139, 1667572996944, 1689704781628, 1667572996944, 1600376600139, 1485699639590, 1319478730120, 1095970528314, 807757670084, 445855398678, 0],
  [0, 460953871354, 837101940144, 1138015885422, 1372215147712, 1546857760258, 1667572996944, 1738391718263, 1761729875838, 1738391718263, 1667572996944, 1546857760258, 1372215147712, 1138015885422, 837101940144, 460953871354, 0],
  [0, 465897019106, 846719206228, 1151814798030, 1389547087560, 1566982129298, 1689704781628, 1761729875838, 1785470157710, 1761729875838, 1689704781628, 1566982129298, 1389547087560, 1151814798030, 846719206228, 465897019106, 0],
  [0, 460953871354, 837101940144, 1138015885422, 1372215147712, 1546857760258, 1667572996944, 1738391718263, 1761729875838, 1738391718263, 1667572996944, 1546857760258, 1372215147712, 1138015885422, 837101940144, 460953871354, 0],
  [0, 445855398678, 807757670084, 1095970528314, 1319478730120, 1485699639590, 1600376600139, 1667572996944, 1689704781628, 1667572996944, 1600376600139, 1485699639590, 1319478730120, 1095970528314, 807757670084, 445855398678, 0],
  [0, 419748925786, 757141685712, 1023668700142, 1229068477376, 1381124340355, 1485699639590, 1546857760258, 1566982129298, 1546857760258, 1485699639590, 1381124340355, 1229068477376, 1023668700142, 757141685712, 419748925786, 0],
  [0, 381037491266, 682430319348, 917532981678, 1097041011399, 1229068477376, 1319478730120, 1372215147712, 1389547087560, 1372215147712, 1319478730120, 1229068477376, 1097041011399, 917532981678, 682430319348, 381037491266, 0],
  [0, 327009592442, 579047991248, 772030768335, 917532981678, 1023668700142, 1095970528314, 1138015885422, 1151814798030, 1138015885422, 1095970528314, 1023668700142, 917532981678, 772030768335, 579047991248, 327009592442, 0],
  [0, 252991759766, 439760157379, 579047991248, 682430319348, 757141685712, 807757670084, 837101940144, 846719206228, 837101940144, 807757670084, 757141685712, 682430319348, 579047991248, 439760157379, 252991759766, 0],
  [0, 150236161755, 252991759766, 327009592442, 381037491266, 419748925786, 445855398678, 460953871354, 465897019106, 460953871354, 445855398678, 419748925786, 381037491266, 327009592442, 252991759766, 150236161755, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private theorem ok16 : Checked 16 94961127488 215968152726034 grid16 := by
  unfold Checked
  constructor
  · decide +kernel
  constructor <;> decide +kernel

theorem sixteen {v : Field} (h : Solves 16 v) :
    vol 16 v = 107984076363017 / 3111686225526784 := by
  rw [reciprocal (by decide) h (solves (by decide) (by decide) ok16),
    exactVol ok16]
  norm_num

/-- All four assembled systems have solutions, independent of any uniqueness claim. -/
theorem existence : (∃ v, Solves 2 v) ∧ (∃ v, Solves 4 v) ∧
    (∃ v, Solves 8 v) ∧ ∃ v, Solves 16 v :=
  ⟨⟨_, solves (by decide) (by decide) ok2⟩, ⟨_, solves (by decide) (by decide) ok4⟩,
   ⟨_, solves (by decide) (by decide) ok8⟩, ⟨_, solves (by decide) (by decide) ok16⟩⟩

end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Grid

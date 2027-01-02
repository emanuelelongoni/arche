import Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Digits

namespace Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Blocks
noncomputable section
open _root_.Set Function Module
open Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Shared
open Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Digits
open scoped Classical

variable {m : ℕ}

lemma residue (a : Word m) (n : ℕ) :
    entry (term a a) n =
      if n % (m^a.length) = address a 0 then (1:K m) else 0 := by
  rw [Digits.diagonal]
  have h : (∃ j, n = address a j ∧ n = address a j) ↔
      n % (m^a.length) = address a 0 := by
    constructor
    · rintro ⟨j,rfl,_⟩
      rw [digits a j,Nat.mul_add_mod,Nat.mod_eq_of_lt (bound a)]
    · intro w
      exact ⟨n / m^a.length,by rw [digits,← w,Nat.div_add_mod],
        by rw [digits,← w,Nat.div_add_mod]⟩
  simp only [h]

lemma period {q r : ℕ} (hr : r < q) (u : ℕ) :
    (∑ n ∈ Finset.Ico (q*u) (q*(u+1)), if n%q = r then (1:K m) else 0) = 1 := by
  rw [Finset.sum_Ico_eq_sum_range,Nat.mul_succ,Nat.add_sub_cancel_left]
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
  · rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hr,ite_eq_left rfl]
  · intro j hj ne
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (Finset.mem_range.mp hj),ite_eq_right ne]

lemma periods {q r : ℕ} (hr : r < q) (u t : ℕ) :
    (∑ n ∈ Finset.Ico (q*u) (q*(u+t)), if n%q = r then (1:K m) else 0) = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc,← Finset.sum_Ico_consecutive _
      (Nat.mul_le_mul_left q (Nat.le_add_right u t))
      (Nat.mul_le_mul_left q (Nat.le_succ (u+t))),ih,period hr,Nat.cast_succ]

lemma counted (a : Word m) {N : ℕ} (h : a.length ≤ N) (u : ℕ) :
    block (term a a) N u = (↑(m^(N-a.length)) : K m) := by
  have w := periods (m := m) (bound a) (u*m^(N-a.length)) (m^(N-a.length))
  rw [show m^a.length * (u*m^(N-a.length) + m^(N-a.length)) = (u+1)*m^N by
        rw [← Nat.succ_mul,mul_left_comm,← pow_add,Nat.add_sub_of_le h],
      mul_left_comm _ u,← pow_add,Nat.add_sub_of_le h] at w
  unfold block
  simp only [residue]
  exact w

theorem equal (hm : 3 ≤ m) (a : Word m) {N : ℕ} (h : a.length ≤ N) (u : ℕ) :
    block (term a a) N u = 1 := by
  rw [counted a h,Nat.cast_pow,cast_m hm,one_pow]

lemma same_length {a b : Word m} (l : a.length = b.length) (ne : a ≠ b) (n : ℕ) :
    entry (term a b) n = 0 := by
  rw [Digits.diagonal]
  apply ite_eq_right
  rintro ⟨j,h,e⟩
  apply ne
  apply separate l
  have t := e.symm.trans h
  rw [digits a j,digits b j,l] at t
  exact Nat.add_left_cancel t
/-- For differing lengths, write the fixed-index equation with the
larger power on the right. The gap of the powers is at least two
thirds of the larger one. -/
lemma gap {a b : Word m} (hm : 3 ≤ m) (l : a.length < b.length) :
    2*m^b.length ≤ 3*(m^b.length-m^a.length) := by
  have v : 3*m^a.length ≤ m^b.length := calc
    _ ≤ m*m^a.length := Nat.mul_le_mul_right _ hm
    _ = m^(a.length+1) := Nat.pow_succ'.symm
    _ ≤ m^b.length := Nat.pow_le_pow_right (by omega) l
  omega

lemma equation {a b : Word m} (l : a.length < b.length) {j : ℕ}
    (h : address a j = address b j) :
    (m^b.length-m^a.length)*j + address b 0 = address a 0 := by
  rw [digits a j,digits b j] at h
  rw [Nat.sub_mul]
  have w := Nat.mul_le_mul_right j
    (Nat.pow_le_pow_right (n := m) (by cases b with
      | nil => simp at l
      | cons i b => exact Nat.zero_lt_of_lt i.isLt) l.le)
  omega

lemma unique_index {a b : Word m} (hm : 3 ≤ m) (l : a.length < b.length)
    {i j : ℕ} (u : address a i = address b i) (v : address a j = address b j) :
    i = j := by
  have pos : 0 < m^b.length - m^a.length := by have := gap hm l; have := bound b; omega
  exact Nat.eq_of_mul_eq_mul_left pos
    (Nat.add_right_cancel ((equation l u).trans (equation l v).symm))

lemma small {a b : Word m} (hm : 3 ≤ m) (l : a.length < b.length) {j : ℕ}
    (h : address a j = address b j) :
    j ≤ 1 ∧ address b j < 2*m^b.length := by
  have j1 : j ≤ 1 := by
    by_contra v
    have := Nat.mul_le_mul_left (m^b.length-m^a.length) (show 2 ≤ j by omega)
    have := equation l h
    have := gap hm l
    have := bound a
    have := bound b
    omega
  refine ⟨j1,?_⟩
  rw [digits b j]
  have := Nat.mul_le_mul_left (m^b.length) j1
  have := bound b
  omega

lemma far {a b : Word m} (hm : 3 ≤ m) (l : a.length ≠ b.length)
    {n : ℕ} (hn : m^(max a.length b.length + 1) ≤ n) : entry (term a b) n = 0 := by
  rw [Digits.diagonal]
  apply ite_eq_right
  rintro ⟨j,u,v⟩
  have w := v.symm.trans u
  rw [Nat.pow_succ'] at hn
  rcases l.lt_or_gt with t|t
  · rw [max_eq_right t.le,u] at hn
    exact (small hm t w).2.not_ge ((Nat.mul_le_mul_right _ (by omega : 2 ≤ m)).trans hn)
  · rw [max_eq_left t.le,v] at hn
    exact (small hm t w.symm).2.not_ge ((Nat.mul_le_mul_right _ (by omega : 2 ≤ m)).trans hn)

theorem stabilized (hm : 3 ≤ m) (a b : Word m) :
    Stable (term a b) (if a = b then 1 else 0) := by
  by_cases e : a = b
  · subst b
    rw [ite_eq_left rfl]
    exact ⟨a.length,fun _ h u _ => equal hm a h u⟩
  rw [ite_eq_right e]
  refine ⟨max a.length b.length + 1,fun N h u hu => ?_⟩
  apply Finset.sum_eq_zero
  intro n hn
  by_cases l : a.length = b.length
  · exact same_length l e _
  · apply far hm l
    exact (Nat.pow_le_pow_right (by omega : 0 < m) h).trans
      ((Nat.le_mul_of_pos_left _ hu).trans (Finset.mem_Ico.mp hn).1)

end
end Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Blocks

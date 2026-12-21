import Mathlib

namespace Arche.Nilpotents
open Matrix Finset

theorem zeroIndex (R : Type*) [Ring R] :
    IsLeast {m : ℕ | 0 < m ∧ (0 : R)^m = 0} 1 :=
  ⟨⟨by decide, pow_one _⟩, fun _ h => h.1⟩

theorem geometric {R : Type*} [Ring R] (a : R) (n : ℕ) (_hn : 0 < n) (h : a^n = 0) :
    let s := ∑ i ∈ range n, a^i
    (1-a)*s = 1 ∧ s*(1-a) = 1 ∧ IsUnit (1-a) := by
  let s := ∑ i ∈ range n, a^i
  let shifted := ∑ i ∈ range n, a^(i+1)
  have leftShift : a*s = shifted := by simp only [s, shifted, mul_sum, pow_succ']
  have rightShift : s*a = shifted := by simp only [s, shifted, sum_mul, pow_succ]
  have align : s + a^n = shifted + 1 := by
    unfold s shifted
    rw [← sum_range_succ, sum_range_succ', pow_zero]
  have cancel : s - shifted = 1 := by
    rw [h, add_zero, add_comm shifted] at align
    exact sub_eq_iff_eq_add.mpr align
  have l : (1-a)*s = 1 := by rw [sub_mul, one_mul, leftShift, cancel]
  have r : s*(1-a) = 1 := by rw [mul_sub, mul_one, rightShift, cancel]
  exact ⟨l, r, ⟨⟨1-a,s,l,r⟩,rfl⟩⟩

theorem residues : ∀ a : ZMod 6, a^2 = a ↔ a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4 := by
  decide

theorem level {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, j ≤ i → A i j = 0) (m : ℕ) (hm : 0 < m) (i j : Fin n)
    (hj : j.val < i.val + m) : (A^m) i j = 0 := by
  induction m, hm using Nat.le_induction generalizing i j with
  | base =>
    rw [pow_one]
    exact h i j (by omega)
  | succ m _ ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : j.val < k.val + m
    · rw [ih k j hk, mul_zero]
    · have le : k ≤ i := by omega
      rw [h i k le, zero_mul]

theorem triangular {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : (∀ i j, j ≤ i → A i j = 0) ∨ (∀ i j, i ≤ j → A i j = 0)) :
    A^n = 0 ∧ IsNilpotent A := by
  have upper (B : Matrix (Fin n) (Fin n) ℝ) (hb : ∀ i j, j ≤ i → B i j = 0) :
      B^n = 0 := by
    ext i j
    exact level B hb n hn i j (by omega)
  have z : A^n = 0 := by
    rcases h with hu | hl
    · exact upper A hu
    · have ht := upper Aᵀ (fun i j hij => hl j i hij)
      rw [← Matrix.transpose_pow] at ht
      simpa using congrArg Matrix.transpose ht
  exact ⟨z, n, z⟩

theorem two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A^2 = A ↔ A = 0 ∨ A = 1 ∨ (A.trace = 1 ∧ A.det = 0) := by
  have coords : A^2 = A ↔
      A 0 0 ^2 + A 0 1*A 1 0 = A 0 0 ∧
      A 0 1*(A 0 0+A 1 1-1) = 0 ∧ A 1 0*(A 0 0+A 1 1-1) = 0 ∧
      A 1 1 ^2 + A 0 1*A 1 0 = A 1 1 := by
    rw [sq, ← Matrix.ext_iff, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    constructor
    · rintro ⟨⟨h,i⟩,j,k⟩
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨h,i,j,k⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  rw [coords, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
  simp only [Matrix.diag_apply]
  constructor
  · rintro ⟨h,i,j,k⟩
    by_cases ht : A 0 0 + A 1 1 - 1 = 0
    · right; right
      exact ⟨by linarith, by nlinarith [congrArg (fun x => A 0 0 * x) ht]⟩
    have b := (mul_eq_zero.mp i).resolve_right ht
    have c := (mul_eq_zero.mp j).resolve_right ht
    rw [b,zero_mul,add_zero] at h k
    have a : A 0 0 = 0 ∨ A 0 0 = 1 := by
      rcases mul_eq_zero.mp (show A 0 0 * (A 0 0 - 1) = 0 by nlinarith) with u|u
      · exact Or.inl u
      · exact Or.inr (sub_eq_zero.mp u)
    have d : A 1 1 = 0 ∨ A 1 1 = 1 := by
      rcases mul_eq_zero.mp (show A 1 1 * (A 1 1 - 1) = 0 by nlinarith) with u|u
      · exact Or.inl u
      · exact Or.inr (sub_eq_zero.mp u)
    rcases a with a | a <;> rcases d with d | d
    · left; ext u v; fin_cases u <;> fin_cases v <;> simp [a,b,c,d]
    · exfalso; apply ht; linarith
    · exfalso; apply ht; linarith
    · right; left; ext u v; fin_cases u <;> fin_cases v <;> simp [a,b,c,d]
  · rintro (rfl | rfl | ⟨t,z⟩)
    · simp
    · simp
    · rw [t,sub_self,mul_zero,mul_zero]
      exact ⟨by nlinarith [congrArg (fun x => A 0 0 * x) t],rfl,rfl,
        by nlinarith [congrArg (fun x => A 1 1 * x) t]⟩

theorem parameters (a b c d : ℝ) :
    (a + d = 1 ∧ a*d - b*c = 0) ↔
      (c ≠ 0 ∧ a = 1-d ∧ b = d*(1-d)/c) ∨
      (c = 0 ∧ ((a = 1 ∧ d = 0) ∨ (a = 0 ∧ d = 1))) := by
  constructor
  · rintro ⟨t,z⟩
    by_cases h : c = 0
    · right
      refine ⟨h, ?_⟩
      rw [h, mul_zero, sub_zero] at z
      rcases mul_eq_zero.mp z with ha | hd
      · exact Or.inr ⟨ha, by linarith⟩
      · exact Or.inl ⟨by linarith, hd⟩
    · exact Or.inl ⟨h, by linarith, (eq_div_iff h).mpr (by nlinarith [congrArg (fun x => x*d) t])⟩
  · rintro (⟨h,t,z⟩ | ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
    · exact ⟨by linarith, by nlinarith [(eq_div_iff h).mp z, congrArg (fun x => x*d) t]⟩
    · simp
    · simp

end Arche.Nilpotents

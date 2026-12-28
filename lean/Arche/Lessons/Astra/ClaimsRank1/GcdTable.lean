import Mathlib
namespace Arche.Lessons.Astra.ClaimsRank1.GcdTable
open Finset Matrix

def table (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  of fun i j => (Nat.gcd (i.val+1) (j.val+1) : ℚ)

def incidence (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  of fun i j => if j.val + 1 ∣ i.val + 1 then 1 else 0

def weights (n : ℕ) : Fin n → ℚ := fun i => Nat.totient (i.val+1)

lemma totients {n m : ℕ} (hm : 0 < m) (h : m ≤ n) :
    (∑ i : Fin n with i.val+1 ∣ m, weights n i) = (m : ℚ) := by
  calc
    _ = ∑ d ∈ m.divisors, (Nat.totient d : ℚ) := by
      apply sum_bij (fun i _ => i.val+1)
      · intro i hi
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,hm.ne'⟩
      · intro i _ j _ he
        exact Fin.ext (Nat.succ.inj he)
      · intro d hd
        have hle := Nat.divisor_le hd
        have hp := Nat.pos_of_mem_divisors hd
        refine ⟨⟨d-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
        · simpa only [Nat.sub_add_cancel hp] using Nat.dvd_of_mem_divisors hd
        · exact Nat.sub_add_cancel hp
      · intro i _
        rfl
    _ = _ := by exact_mod_cast Nat.sum_totient m

lemma factor (n : ℕ) :
    table n = incidence n * diagonal (weights n) * (incidence n)ᵀ := by
  ext i j
  have hp := Nat.gcd_pos_of_pos_left (j.val+1) (Nat.succ_pos i.val)
  have hle := (Nat.gcd_le_left (j.val+1) (Nat.succ_pos i.val)).trans i.isLt
  rw [table,of_apply, ← totients hp hle,Matrix.mul_apply,sum_filter]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_diagonal,transpose_apply]
  simp only [incidence,of_apply,Nat.dvd_gcd_iff]
  split_ifs <;> simp_all

lemma det_incidence (n : ℕ) : (incidence n).det = 1 := by
  have tri : (incidence n).IsLowerTriangular := by
    intro i j h
    change i < j at h
    have nd : ¬ j.val+1 ∣ i.val+1 := fun hd =>
      (not_le.mpr (Nat.succ_lt_succ (Fin.lt_def.mp h))) (Nat.le_of_dvd (by omega) hd)
    simp [incidence,nd]
  rw [det_of_isLowerTriangular _ tri]
  simp [incidence]

theorem certificate (n : ℕ) : (table n).rank = n := by
  have h : (table n).det ≠ 0 := by
    rw [factor,det_mul,det_mul,det_transpose,det_incidence,det_diagonal,one_mul,mul_one]
    apply prod_ne_zero_iff.mpr
    intro i _
    unfold weights
    exact_mod_cast (Nat.totient_pos.mpr (Nat.succ_pos i.val)).ne'
  exact (rank_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr h)).trans
    (Fintype.card_fin n)

end Arche.Lessons.Astra.ClaimsRank1.GcdTable

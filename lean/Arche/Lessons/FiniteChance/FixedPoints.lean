import Mathlib
import Arche.Lessons.FiniteChance.Space

noncomputable section
namespace Arche.Lessons.FiniteChance.FixedPoints
open Finset Arche.Lessons.FiniteChance.Space

open Equiv Nat
variable {n : ℕ}
abbrev Shuffle (n : ℕ) := Perm (Fin n)
def I (i : Fin n) (s : Shuffle n) : ℝ := if s i = i then 1 else 0
def count (s : Shuffle n) := ∑ i, I i s

lemma fixed (t : Finset (Fin n)) :
    E (uniform (Shuffle n)) (fun s => if ∀ i ∈ t, s i = i then 1 else 0) =
      ((n - t.card).factorial : ℝ) / n.factorial := by
  have eq : univ.filter (fun s : Shuffle n => ∀ i ∈ t, s i = i) =
      permsOfFinset tᶜ := by
    ext s
    simp only [mem_filter,mem_univ,true_and,mem_perms_of_finset_iff,mem_compl]
    constructor
    · exact fun h _ hn ht => hn (h _ ht)
    · exact fun h i ht => by_contra fun hn => h hn ht
  rw [uniformE,← sum_filter,eq]
  simp [Shuffle,card_perms_of_finset,card_compl,Fintype.card_perm]

lemma ratio (h : 0 < n) :
    ((n-1).factorial : ℝ) / n.factorial = 1 / (n:ℝ) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [factorial_succ]
    push_cast
    have := factorial_pos k
    field_simp

lemma single (i : Fin n) :
    E (uniform (Shuffle n)) (I i) = 1 / (n:ℝ) := by
  unfold I
  simpa [ratio (Nat.zero_lt_of_lt i.isLt)] using fixed {i}

lemma pair (hn : 2 ≤ n) (i j : Fin n) (h : j ≠ i) :
    E (uniform (Shuffle n)) (fun s => I i s * I j s) =
      1 / ((n:ℝ)*(n-1:ℝ)) := by
  have f := fixed ({i,j} : Finset (Fin n))
  simp [h.symm] at f
  have eq : ((n-2).factorial : ℝ) / n.factorial = 1 / ((n:ℝ)*(n-1:ℝ)) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm,show k+2-2=k by omega, factorial_succ, factorial_succ k]
    push_cast
    have := factorial_pos k
    ring_nf
    field_simp
  rw [← eq,← f]
  congr 1
  funext s
  unfold I
  split_ifs <;> simp_all

/-- prob.finite.fixed-points.proof, summing indicators then ordered pairs. -/
theorem moments (hn : 1 ≤ n) :
    E (uniform (Shuffle n)) count = 1 ∧
    (2 ≤ n → variance (uniform (Shuffle n)) count = 1) := by
  have mean : E (uniform (Shuffle n)) count = 1 := by
    unfold count
    rw [sums _ univ I]
    simp [single,show n ≠ 0 by omega]
  refine ⟨mean,fun h => ?_⟩
  let p := uniform (Shuffle n)
  have row (i : Fin n) : (∑ j, E p (fun s => I i s * I j s)) = 2 / (n:ℝ) := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have diag : (fun s => I i s * I i s) = I i := by
      funext s
      unfold I
      split <;> simp
    rw [diag,single,sum_congr (s₂ := univ.erase i) rfl
      (fun j hj => pair h i j (mem_erase.mp hj).1)]
    simp only [sum_const,card_erase_of_mem (mem_univ i),Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hn,Nat.cast_one]
    have hn' : 1 < (n:ℝ) := by exact_mod_cast h
    have := sub_pos.mpr hn'
    field_simp
    ring
  have second : E p (fun s => count s ^ 2) = 2 := by
    calc
      _ = ∑ i, ∑ j, E p (fun s => I i s * I j s) := by
        simp_rw [← sums,count,sq,sum_mul,mul_sum]
      _ = 2 := by simp [row,show n ≠ 0 by omega, mul_div_cancel₀]
  rw [varIdentity,mean,second]
  norm_num
end Arche.Lessons.FiniteChance.FixedPoints

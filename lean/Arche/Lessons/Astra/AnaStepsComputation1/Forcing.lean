import Arche.Lessons.Astra.AnaStepsComputation1.Shared
import Arche.Lessons.Astra.AnaStepsComputation1.Recursion

namespace Arche.Lessons.Astra.AnaStepsComputation1.Forcing
open Shared Finset
noncomputable section

variable {m : ℕ} {a : ℕ → ℝ} {K : ℝ}

def Control (m : ℕ) (a : ℕ → ℝ) (K : ℝ) :=
  ∀ x : ℕ → ℝ, (∀ k, lhs m a x k = 0) →
    ∀ B : ℝ, 0 ≤ B → (∀ j < m, ‖x j‖ ≤ B) → ∀ k, ‖x k‖ ≤ K * B

lemma same (ha : a m = 1) (x y : ℕ → ℝ) (k : ℕ)
    (before : ∀ i < k+m, x i = y i) :
    x (k+m) - y (k+m) = lhs m a x k - lhs m a y k := by
  have eq : (∑ j ∈ range m, a j • x (k+j)) = ∑ j ∈ range m, a j • y (k+j) :=
    sum_congr rfl fun j hj => by rw [before _ (Nat.add_lt_add_left (mem_range.mp hj) k)]
  simp only [lhs, sum_range_succ, ha, one_smul,eq]
  abel

lemma prefix_eq (ha : a m = 1) (x y : ℕ → ℝ) (n : ℕ)
    (init : ∀ i < m, x i = y i) (forcing : ∀ i < n, lhs m a x i = lhs m a y i) :
    ∀ i < n+m, x i = y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases small : i < m
    · exact init i small
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt small)
    apply sub_eq_zero.mp
    rw [same ha x y k (fun j hj => ih j hj (hj.trans hi)),forcing k (by omega),sub_self]

/-- Insert the defects one by one. The difference after inserting g n is a
homogeneous solution starting at n+1 with only its last initial value nonzero. -/
lemma scalar (hm : 0 < m) (ha : a m = 1) (ctrl : Control m a K) (x : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (start : ∀ j < m, ‖x j‖ ≤ B) (n k : ℕ) (hk : k < n+m) :
    ‖x k‖ ≤ K * (B + ∑ i ∈ range n, ‖lhs m a x i‖) := by
  let g (r i : ℕ) := if i < r then lhs m a x i else 0
  let z (r : ℕ) := solve m a x (g r)
  have init (r i : ℕ) (hi : i < m) : z r i = x i := initial m a x _ hi
  have eq (r i : ℕ) : lhs m a (z r) i = g r i := equation m a x _ ha i
  have pref (r : ℕ) : ∀ i < r+m, z r i = x i :=
    prefix_eq ha _ _ r (init r) (fun i hi => by rw [eq];simp [g,hi])
  rw [← pref n k hk]
  clear hk
  induction n with
  | zero =>
    simp only [range_zero,sum_empty,add_zero]
    exact ctrl (z 0) (by intro i;rw [eq];simp [g]) B hB
      (fun i hi => by rw [init _ i hi]; exact start i hi) k
  | succ n ih =>
    have early (i : ℕ) (hi : i < n+m) : z (n+1) i = z n i := by
      rw [pref _ i (by omega),pref n i hi]
    have last : z (n+1) (n+m) - z n (n+m) = lhs m a x n := by
      rw [same ha _ _ _ early,eq,eq];simp [g]
    let u (i : ℕ) := z (n+1) (n+1+i) - z n (n+1+i)
    have hom (i : ℕ) : lhs m a u i = 0 := by
      have split : lhs m a u i = lhs m a (z (n+1)) (n+1+i) - lhs m a (z n) (n+1+i) := by
        simp only [lhs,u,smul_sub,sum_sub_distrib,Nat.add_assoc]
      rw [split,eq,eq]; simp [g,show ¬ n+1+i < n+1 by omega,show ¬ n+1+i < n by omega]
    have bound (i : ℕ) (hi : i < m) : ‖u i‖ ≤ ‖lhs m a x n‖ := by
      unfold u
      by_cases h : n+1+i = n+m
      · rw [h,last]
      rw [early _ (by omega),sub_self,norm_zero]
      exact norm_nonneg _
    have diff : ‖z (n+1) k - z n k‖ ≤ K * ‖lhs m a x n‖ := by
      by_cases h : k < n+1
      · rw [early k (by omega),sub_self,norm_zero]
        exact (norm_nonneg _).trans (ctrl u hom _ (norm_nonneg _) bound 0)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      exact ctrl u hom _ (norm_nonneg _) bound i
    rw [sum_range_succ,← add_assoc, mul_add K (B + _)]
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add ih diff)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma forced (hm : 0 < m) (ha : a m = 1) (hK : 0 ≤ K) (ctrl : Control m a K)
    (x : ℕ → V) (B : ℝ) (hB : 0 ≤ B) (start : ∀ j < m, ‖x j‖ ≤ B)
    (n k : ℕ) (hk : k < n+m) :
    ‖x k‖ ≤ K * (B + ∑ i ∈ range n, ‖lhs m a x i‖) := by
  obtain ⟨l,hl,e⟩ := exists_dual_vector'' ℝ (x k)
  have short (v : V) : ‖l v‖ ≤ ‖v‖ :=
    (l.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hl)
  have h := scalar hm ha ctrl (fun i => l (x i)) B hB
    (fun j hj => (short _).trans (start j hj)) n k hk
  change l (x k) = ‖x k‖ at e
  rw [e,Real.norm_of_nonneg (norm_nonneg _)] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_le_sum ?_)) hK)
  intro i _
  simpa only [lhs,map_sum,map_smul] using short (lhs m a x i)

end
end Arche.Lessons.Astra.AnaStepsComputation1.Forcing

import Arche.Lessons.Next.LinCanonical.Square

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros2.Zeros
open Module
open Arche.Lessons.Next.LinCanonical.Square
open Arche.Lessons.Operator.Chains
noncomputable section

/-- The main chain is indexed by none, the k extra singleton chains by some. -/
def sizes (n k : ℕ) : Option (Fin k) → ℕ
  | none => n
  | some _ => 1

abbrev I (n k : ℕ) := Idx (sizes n k)
abbrev V (n k : ℕ) := I n k → ℂ
abbrev M (n k : ℕ) := Matrix (I n k) (I n k) ℂ

variable (n k : ℕ)
def b := Pi.basisFun ℂ (I n k)

def T : End ℂ (V n k) := (b n k).constr ℂ fun x =>
  if h : x.2.val + 1 < sizes n k x.1 then b n k ⟨x.1, ⟨x.2.val + 1,h⟩⟩ else 0

def J : M n k := LinearMap.toMatrix (b n k) (b n k) (T n k)

lemma step (i : Option (Fin k)) (j : Fin (sizes n k i)) :
    T n k (b n k ⟨i,j⟩) =
      if h : j.val + 1 < sizes n k i then b n k ⟨i, ⟨j.val + 1,h⟩⟩ else 0 :=
  (b n k).constr_basis ℂ _ _

lemma matrix_root : (∃ S : M n k, J n k = S ^ 2) ↔ ∃ R : End ℂ (V n k), T n k = R ^ 2 := by
  constructor
  · rintro ⟨S,h⟩
    refine ⟨Matrix.toLin (b n k) (b n k) S, ?_⟩
    rw [← Matrix.toLin_pow, ← h, J, Matrix.toLin_toMatrix]
  · rintro ⟨R,h⟩
    exact ⟨LinearMap.toMatrix (b n k) (b n k) R, by rw [J, h, LinearMap.toMatrix_pow]⟩

lemma falls (hn : 0 < n) (j : ℕ) (hj : 1 ≤ j) :
    fall (T n k) j = (if j ≤ n then 1 else 0) + (if j = 1 then k else 0) := by
  have pos (i) : 0 < sizes n k i := by cases i <;> simp [sizes,hn]
  let v (i) := b n k ⟨i,⟨0,pos i⟩⟩
  have key (i) (r : ℕ) :
      (T n k ^ r) (v i) = if h : r < sizes n k i then b n k ⟨i,⟨r,h⟩⟩ else 0 := by
    induction r with
    | zero => simp [v, pos i]
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      by_cases h : r < sizes n k i
      · rw [dite_eq_left h, step]
      · rw [dite_eq_right h, map_zero, dite_eq_right (by omega)]
  have kill (i) : (T n k ^ sizes n k i) (v i) = 0 := by rw [key, dite_eq_right (lt_irrefl _)]
  have hb (i) (r : Fin (sizes n k i)) : b n k ⟨i,r⟩ = (T n k ^ r.val) (v i) := by
    rw [key, dite_eq_left r.isLt]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hj
  have e := (lengths (T n k) (sizes n k) v kill (b n k) hb r).1
  unfold fall rk
  rw [Nat.add_sub_cancel, ← e, count, Fintype.sum_option]
  cases r <;> simp [sizes]

/-- If the chain counts meet the square criterion, every five has a
different partner among lengths four, five and six. -/
lemma partner {α : Type*} [Fintype α] (m : α → ℕ)
    (h : ∀ j, 1 ≤ j → count m j = count m (j + 1) → Even (count m j))
    (i : α) (hi : m i = 5) : ∃ t, t ≠ i ∧ 4 ≤ m t ∧ m t ≤ 6 := by
  classical
  by_contra! no
  let c := ∑ t ∈ Finset.univ.erase i, if 7 ≤ m t then 1 else 0
  have eq (r : ℕ) (lo : 4 ≤ r) (up : r ≤ 7) :
      count m r = (if r ≤ 5 then 1 else 0) + c := by
    unfold count
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have := no t (Finset.mem_erase.mp ht).1
    split_ifs <;> omega
  have a := h 4 (by decide) (by rw [eq 4 (by decide) (by decide), eq 5 (by decide) (by decide)]; rfl)
  have d := h 6 (by decide) (by rw [eq 6 (by decide) (by decide), eq 7 (by decide) (by decide)]; rfl)
  rw [eq 4 (by decide) (by decide)] at a
  rw [eq 6 (by decide) (by decide)] at d
  norm_num [Even] at a d
  omega

lemma noRoot (k : ℕ) : ¬ ∃ S : M 5 k, J 5 k = S ^ 2 := by
  rw [matrix_root]
  rintro ⟨S,h⟩
  have cond : CondC (T 5 k) := h.symm ▸ necessary S
  have odd := cond 2 (by decide) (by
    rw [falls _ _ (by decide) 2 (by decide), falls _ _ (by decide) 3 (by decide)]
    rfl)
  rw [falls _ _ (by decide) 2 (by decide)] at odd
  exact (by decide : ¬ Even 1) odd

lemma two (k : ℕ) : (∃ S : M 2 k, J 2 k = S ^ 2) ↔ 0 < k := by
  rw [matrix_root]
  constructor
  · rintro ⟨S,h⟩
    have cond : CondC (T 2 k) := h.symm ▸ necessary S
    by_contra! hk
    obtain rfl : k = 0 := by omega
    have odd := cond 1 (by decide) (by
      rw [falls _ _ (by decide) 1 (by decide), falls _ _ (by decide) 2 (by decide)]
      rfl)
    rw [falls _ _ (by decide) 1 (by decide)] at odd
    exact (by decide : ¬ Even 1) odd
  · intro hk
    apply complex_root
    intro j hj eq
    rw [falls _ _ (by decide) j hj, falls _ _ (by decide) (j+1) (by omega)] at eq
    rw [falls _ _ (by decide) j hj]
    have high : 2 < j := by split_ifs at eq <;> omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨0,rfl⟩

theorem least_zeros :
    {k : ℕ | k ≤ 100 ∧ ∃ S : M 5 k, J 5 k = S ^ 2}.ncard = 0 ∧
    (∀ k, (∀ j, 1 ≤ j → fall (T 5 k) j =
      (if j ≤ 5 then 1 else 0) + (if j = 1 then k else 0)) ∧
      (¬ ∃ S : M 5 k, J 5 k = S ^ 2) ∧ ((∃ S : M 2 k, J 2 k = S ^ 2) ↔ 0 < k)) ∧
    ∀ {α : Type*} [Fintype α] (m : α → ℕ),
      (∀ j, 1 ≤ j → count m j = count m (j + 1) → Even (count m j)) →
      ∀ i, m i = 5 → ∃ t, t ≠ i ∧ 4 ≤ m t ∧ m t ≤ 6 := by
  refine ⟨?_, fun k => ⟨falls _ _ (by decide), noRoot k, two k⟩, fun m => partner m⟩
  have empty : {k : ℕ | k ≤ 100 ∧ ∃ S : M 5 k, J 5 k = S ^ 2} = ∅ :=
    Set.eq_empty_of_forall_notMem fun k h => noRoot k h.2
  rw [empty, Set.ncard_empty]

end
end Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros2.Zeros

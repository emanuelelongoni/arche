import Mathlib

namespace Arche.Lessons.MarkovChains.Metropolis

open Matrix Finset
variable {S : Type} [Fintype S] [DecidableEq S]

def Stoch (P : Matrix S S ℝ) :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

lemma powers {P : Matrix S S ℝ} (h : Stoch P) (n : ℕ) : Stoch (P^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    constructor
    · intro i j
      rw [Matrix.one_apply]
      split <;> norm_num
    · intro i
      simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    constructor
    · intro i j
      exact sum_nonneg fun k _ => mul_nonneg (ih.1 i k) (h.1 k j)
    · intro i
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      simp only [← mul_sum, h.2, mul_one, ih.2]

lemma joinPos {P : Matrix S S ℝ} (h : Stoch P) {m n : ℕ} {a b c : S}
    (u : 0 < (P^m) a b) (v : 0 < (P^n) b c) : 0 < (P^(m+n)) a c := by
  rw [pow_add, Matrix.mul_apply]
  exact sum_pos' (fun i _ => mul_nonneg ((powers h m).1 a i) ((powers h n).1 i c))
    ⟨b,mem_univ _,mul_pos u v⟩
omit [DecidableEq S] in
lemma posTerm {f : S → ℝ} (h : 0 < ∑ i, f i) : ∃ i, 0 < f i := by
  by_contra! hn
  exact h.not_ge (sum_nonpos fun i _ => hn i)


def Irred (P : Matrix S S ℝ) := ∀ i j, ∃ n : ℕ, 0 < (P^n) i j

-- Uniqueness clause of Kac, proved here by subtracting a maximal multiple.
lemma unique [Nonempty S] {P : Matrix S S ℝ} (h : Stoch P) (irr : Irred P)
    {p u : S → ℝ} (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (su : ∑ i, u i = 1)
    (ep : p ᵥ* P = p) (eu : u ᵥ* P = u) : u = p := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun i => u i / p i) univ_nonempty
  let c := u a / p a
  let v : S → ℝ := u - c • p
  have nn (i) : 0 ≤ v i := sub_nonneg.mpr ((le_div_iff₀ (hp i)).mp (ha i (mem_univ i)))
  have zero : v a = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hp a).ne').symm
  have fix : v ᵥ* P = v := by simp [v,sub_vecMul,smul_vecMul,eu,ep]
  have iter (n : ℕ) : v ᵥ* (P^n) = v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← vecMul_vecMul,ih,fix]
  have eq (i) : u i = c * p i := by
    apply sub_eq_zero.mp
    change v i = 0
    by_contra e
    obtain ⟨n,hn⟩ := irr i a
    have pos : 0 < (v ᵥ* (P^n)) a := sum_pos'
      (fun j _ => mul_nonneg (nn j) ((powers h n).1 j a))
      ⟨i,mem_univ _,mul_pos (lt_of_le_of_ne (nn i) (Ne.symm e)) hn⟩
    rw [iter,zero] at pos
    exact lt_irrefl _ pos
  simp only [eq,← mul_sum,sp,mul_one] at su
  funext i
  rw [eq,su,one_mul]

/-- prob.chains.metropolis.proof -/
theorem metropolis [Nonempty S] (p : S → ℝ) (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (Q P : Matrix S S ℝ) (h : Stoch Q) (sym : ∀ i j, Q i j = Q j i)
    (off : ∀ i j, i ≠ j → P i j = Q i j * min 1 (p j / p i))
    (diag : ∀ i, P i i = 1 - ∑ j ∈ univ.erase i, P i j) :
    Stoch P ∧ p ᵥ* P = p ∧ (Irred Q → Irred P ∧
      ∀ u : S → ℝ, (∀ i, 0 ≤ u i) → ∑ i, u i = 1 → u ᵥ* P = u → u = p) := by
  have acc (i j) : 0 < min 1 (p j / p i) := lt_min one_pos (div_pos (hp j) (hp i))
  have bound (i j) (ne : i ≠ j) : P i j ≤ Q i j := by
    rw [off i j ne]
    exact mul_le_of_le_one_right (h.1 i j) (min_le_left _ _)
  have st : Stoch P := by
    constructor
    · intro i j
      by_cases ne : i = j
      · subst j
        rw [diag]
        apply sub_nonneg.mpr
        calc
          _ ≤ ∑ j ∈ univ.erase i, Q i j := sum_le_sum fun j hj =>
            bound i j (ne_of_mem_erase hj).symm
          _ ≤ ∑ j, Q i j := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            (fun j _ _ => h.1 i j)
          _ = 1 := h.2 i
      rw [off i j ne]
      exact mul_nonneg (h.1 i j) (acc i j).le
    · intro i
      rw [← add_sum_erase _ _ (mem_univ i),diag]
      ring
  have flow (i j) (ne : i ≠ j) : p i * P i j = Q i j * min (p i) (p j) := by
    rw [off i j ne,mul_left_comm, mul_min_of_nonneg _ _ (hp i).le,
      mul_one,mul_div_cancel₀ _ (hp i).ne']
  have bal (i j) : p i * P i j = p j * P j i := by
    by_cases ne : i = j
    · rw [ne]
    rw [flow i j ne,flow j i (Ne.symm ne),sym i j,min_comm]
  have stat : p ᵥ* P = p := by
    funext j
    change ∑ i, p i * P i j = p j
    simp only [fun i => bal i j,← mul_sum,st.2,mul_one]
  refine ⟨st,stat,fun irr => ?_⟩
  have same (i j) (ne : i ≠ j) : 0 < P i j ↔ 0 < Q i j := by
    rw [off i j ne,mul_pos_iff_of_pos_right (acc i j)]
  have transfer (n : ℕ) (i j) (e : 0 < (Q^n) i j) : ∃ t : ℕ, 0 < (P^t) i j := by
    induction n generalizing j with
    | zero => exact ⟨0,by simpa using e⟩
    | succ n ih =>
      rw [pow_succ,Matrix.mul_apply] at e
      obtain ⟨k,hk⟩ := posTerm e
      obtain ⟨l,r⟩ := (mul_pos_iff.mp hk).resolve_right (fun z =>
        (h.1 k j).not_gt z.2)
      obtain ⟨t,ht⟩ := ih k l
      by_cases ne : k = j
      · subst j; exact ⟨t,ht⟩
      exact ⟨t+1,joinPos st ht (by simpa using (same k j ne).mpr r : 0 < (P^1) k j)⟩
  have ip : Irred P := fun i j => (irr i j).elim fun n e => transfer n i j e
  exact ⟨ip,fun _ _ su eu => unique st ip hp sp su stat eu⟩

end Arche.Lessons.MarkovChains.Metropolis

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Matrix Finset Module
namespace Arche.Lessons.CombSecondProofs.Tournament

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- Each two different players meet once and one of them wins; nobody beats himself. -/
def IsTournament (r : V → V → Prop) : Prop :=
  (∀ i, ¬ r i i) ∧ ∀ i j, i ≠ j → (r i j ∧ ¬ r j i) ∨ (r j i ∧ ¬ r i j)

open scoped Classical in
/-- The matrix with the entry 1 where the player of the row has beaten the player of the column. -/
noncomputable def beatsMatrix (r : V → V → Prop) : Matrix V V ℝ := fun i j => if r i j then 1 else 0

omit [Fintype V] in
/-- The matrix and its transpose add up to ones outside the diagonal. -/
lemma add_swap {r : V → V → Prop} (h : IsTournament r) (i j : V) :
    beatsMatrix r i j + beatsMatrix r j i = 1 - if j = i then 1 else 0 := by
  by_cases e : j = i
  · subst e; simp [beatsMatrix, h.1 j]
  · rcases h.2 i j (Ne.symm e) with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [beatsMatrix, a, b, e]

/-- Step 1, the identity for the quadratic form. -/
lemma quadratic {r : V → V → Prop} (h : IsTournament r) (x : V → ℝ) :
    2 * (x ⬝ᵥ (beatsMatrix r *ᵥ x)) = (∑ i, x i)^2 - ∑ i, x i ^ 2 := by
  have form : x ⬝ᵥ (beatsMatrix r *ᵥ x) = ∑ i, ∑ j, x i * x j * beatsMatrix r i j := by
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have turn : x ⬝ᵥ (beatsMatrix r *ᵥ x) = ∑ i, ∑ j, x i * x j * beatsMatrix r j i := by
    rw [form, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  calc 2 * (x ⬝ᵥ (beatsMatrix r *ᵥ x))
      = ∑ i, ∑ j, x i * x j * (beatsMatrix r i j + beatsMatrix r j i) := by
        rw [two_mul]
        nth_rw 1 [form]
        rw [turn]
        simp only [mul_add, sum_add_distrib]
    _ = ∑ i, (x i * ∑ j, x j - x i ^ 2) := by
        refine sum_congr rfl fun i _ => ?_
        simp only [add_swap h, mul_sub, sum_sub_distrib, mul_one, mul_ite, mul_zero,
          sum_ite_eq', mem_univ, ite_true, mul_sum]
        ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, sq]

/-- Step 1, the kernel meets the columns with sum zero only in zero. -/
lemma kernel {r : V → V → Prop} (h : IsTournament r) (x : V → ℝ)
    (hx : beatsMatrix r *ᵥ x = 0) (hs : ∑ i, x i = 0) : x = 0 := by
  have q := quadratic h x
  rw [hx, hs, dotProduct_zero] at q
  have z : ∑ i, x i ^ 2 = 0 := by linarith
  funext i
  exact pow_eq_zero_iff (two_ne_zero) |>.mp
    ((sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).mp z i (mem_univ i))

/-- Step 1, the kernel has dimension at most one, because the coordinate sum is injective on it. -/
lemma rank_ge {r : V → V → Prop} (h : IsTournament r) :
    Fintype.card V - 1 ≤ (beatsMatrix r).rank := by
  let K := LinearMap.ker (beatsMatrix r).mulVecLin
  let total : (V → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have inj : Function.Injective (total.domRestrict K) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ hz
    apply Subtype.ext
    apply kernel h x
    · simpa [K] using hx
    · simpa [total] using hz
  have small : finrank ℝ K ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  have sum := (beatsMatrix r).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at sum
  have rk : (beatsMatrix r).rank = finrank ℝ (LinearMap.range (beatsMatrix r).mulVecLin) :=
    (finrank_range_mulVecLin _).symm
  change _ + finrank ℝ K = _ at sum
  omega

/-- Step 2, the first player beats the others and the second one beats the third. -/
def transitive (i j : Fin 3) : Prop := i < j

/-- Step 2, each player beats the next one in a circle. -/
def circular (i j : Fin 3) : Prop := j = i + 1

lemma transitive_rank : IsTournament transitive ∧ (beatsMatrix transitive).rank = 2 := by
  have t : IsTournament transitive := by unfold IsTournament transitive; decide
  have m : beatsMatrix transitive = !![0,1,1; 0,0,1; 0,0,0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [beatsMatrix, transitive]
  have f : beatsMatrix transitive = (!![1,0; 0,1; 0,0] : Matrix (Fin 3) (Fin 2) ℝ) *
      (!![0,1,1; 0,0,1] : Matrix (Fin 2) (Fin 3) ℝ) := by
    rw [m]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨t, le_antisymm ?_ (by simpa using rank_ge t)⟩
  rw [f]
  exact (rank_mul_le_right _ _).trans (rank_le_height _)

lemma circular_rank : IsTournament circular ∧ (beatsMatrix circular).rank = 3 := by
  have t : IsTournament circular := by unfold IsTournament circular; decide
  have m : beatsMatrix circular = !![0,1,0; 0,0,1; 1,0,0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [beatsMatrix, circular]
  refine ⟨t, ?_⟩
  have d : (beatsMatrix circular).det = 1 := by rw [m, det_fin_three]; simp
  exact rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (by rw [d]; exact isUnit_one))

omit [DecidableEq V] [Fintype I] in
/-- The rank of a sum is at most the sum of the ranks. -/
lemma rank_sum_le (s : Finset I) (R : I → Matrix V V ℝ) :
    (∑ k ∈ s, R k).rank ≤ ∑ k ∈ s, (R k).rank := by
  have h := LinearMap.rank_finsetSum_le s fun k => (R k).mulVecLin
  have e : ∑ k ∈ s, (R k).mulVecLin = (∑ k ∈ s, R k).mulVecLin := by
    ext; simp
  rw [e] at h
  simp only [LinearMap.rank, ← finrank_eq_rank, finrank_range_mulVecLin] at h
  exact_mod_cast h

/-- Step 3. The pieces give a tournament whose matrix is a sum of matrices of rank at most 1. -/
lemma split (A B : I → Finset V) (dis : ∀ k, Disjoint (A k) (B k))
    (cover : ∀ i j, i ≠ j → ∃! k, (i ∈ A k ∧ j ∈ B k) ∨ (j ∈ A k ∧ i ∈ B k)) :
    Fintype.card V - 1 ≤ Fintype.card I := by
  classical
  let r (i j : V) : Prop := ∃ k, i ∈ A k ∧ j ∈ B k
  have irr (i : V) : ¬ r i i := fun ⟨k, a, b⟩ => disjoint_left.mp (dis k) a b
  have t : IsTournament r := by
    refine ⟨irr, fun i j ne => ?_⟩
    obtain ⟨k, hk, hu⟩ := cover i j ne
    rcases hk with hk | hk
    · refine .inl ⟨⟨k, hk⟩, fun ⟨l, hl⟩ => ?_⟩
      obtain rfl := hu l (.inr hl)
      exact disjoint_left.mp (dis l) hk.1 hl.2
    · refine .inr ⟨⟨k, hk⟩, fun ⟨l, hl⟩ => ?_⟩
      obtain rfl := hu l (.inl hl)
      exact disjoint_left.mp (dis l) hk.1 hl.2
  let R (k : I) : Matrix V V ℝ :=
    vecMulVec (fun i => if i ∈ A k then 1 else 0) (fun j => if j ∈ B k then 1 else 0)
  have Rap (k i j) : R k i j = if i ∈ A k ∧ j ∈ B k then 1 else 0 := by
    by_cases a : i ∈ A k <;> by_cases b : j ∈ B k <;> simp [R, vecMulVec_apply, a, b]
  have sum : beatsMatrix r = ∑ k, R k := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [Rap]
    by_cases h : r i j
    · have ne : i ≠ j := fun e => irr j (e ▸ h)
      obtain ⟨k, hk⟩ := h
      rw [sum_eq_single k, ite_eq_left hk]
      · exact ite_eq_left ⟨k, hk⟩
      · intro l _ lk
        exact ite_eq_right fun hl => lk ((cover i j ne).unique (.inl hl) (.inl hk))
      · simp
    · rw [sum_eq_zero fun k _ => ite_eq_right fun hk => h ⟨k, hk⟩]
      exact ite_eq_right h
  calc Fintype.card V - 1 ≤ (beatsMatrix r).rank := rank_ge t
    _ ≤ ∑ k, (R k).rank := by rw [sum]; exact rank_sum_le _ _
    _ ≤ ∑ _k : I, 1 := sum_le_sum fun k _ => rank_vecMulVec_le _ _
    _ = Fintype.card I := by simp

/-- x.comb.second-proofs.tournament.solution. (a) the kernel and the rank, (b) both ranks for
three players, (c) the theorem of Graham and Pollak. -/
theorem tournament :
    (∀ n : ℕ, 1 ≤ n → ∀ r : Fin n → Fin n → Prop, IsTournament r →
      (∀ x : Fin n → ℝ, beatsMatrix r *ᵥ x = 0 → ∑ i, x i = 0 → x = 0) ∧
      n - 1 ≤ (beatsMatrix r).rank) ∧
    ((∃ r : Fin 3 → Fin 3 → Prop, IsTournament r ∧ (beatsMatrix r).rank = 2) ∧
      ∃ r : Fin 3 → Fin 3 → Prop, IsTournament r ∧ (beatsMatrix r).rank = 3) ∧
    ∀ n m : ℕ, 1 ≤ n → ∀ A B : Fin m → Finset (Fin n), (∀ k, Disjoint (A k) (B k)) →
      (∀ i j, i ≠ j → ∃! k, (i ∈ A k ∧ j ∈ B k) ∨ (j ∈ A k ∧ i ∈ B k)) → n - 1 ≤ m := by
  refine ⟨fun n _ r h => ⟨kernel h, by simpa using rank_ge h⟩,
    ⟨⟨_, transitive_rank⟩, ⟨_, circular_rank⟩⟩, fun n m _ A B dis cover => ?_⟩
  simpa using split A B dis cover

end Arche.Lessons.CombSecondProofs.Tournament

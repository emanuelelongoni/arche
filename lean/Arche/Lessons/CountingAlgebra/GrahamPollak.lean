import Mathlib

open Matrix Finset Module
namespace Arche.Lessons.CountingAlgebra.GrahamPollak

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
  (A B : I → Finset V)

private def cross (x : V → ℝ) (k : I) (i j : V) :=
  if i ∈ A k then (if j ∈ B k then x i * x j else 0) else 0

omit [Fintype I] in
private lemma rectangle (x : V → ℝ) (k : I) :
    ∑ i, ∑ j, cross A B x k i j = (∑ i ∈ A k, x i) * ∑ j ∈ B k, x j := by
  rw [sum_mul]
  have h (s : Finset V) (f : V → ℝ) : ∑ i ∈ s, f i = ∑ i, if i ∈ s then f i else 0 := by
    rw [← sum_filter]; simp
  rw [h (A k)]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ A k
  · simp [cross, hi, mul_sum]
  simp [cross,hi]

private lemma identitySquares (dis : ∀ k, Disjoint (A k) (B k))
    (cover : ∀ i j, i ≠ j → ∃! k, (i ∈ A k ∧ j ∈ B k) ∨ (j ∈ A k ∧ i ∈ B k))
    (x : V → ℝ) :
    (∑ i, x i)^2 = ∑ i, x i ^ 2 +
      2 * ∑ k, (∑ i ∈ A k, x i) * ∑ j ∈ B k, x j := by
  classical
  let c := cross A B x
  have pair (i j) : x i * x j = (if j = i then x i ^ 2 else 0) +
      ∑ k, (c k i j + c k j i) := by
    by_cases h : i = j
    · subst j
      have zero (k) : c k i i = 0 := by
        by_cases hi : i ∈ A k
        · simp [c,cross,hi,disjoint_left.mp (dis k) hi]
        simp [c,cross,hi]
      simp [zero,sq]
    obtain ⟨k,hk,hu⟩ := cover i j h
    simp only [Ne.symm h, ite_false, zero_add]
    rw [sum_eq_single k]
    · rcases hk with ⟨a,b⟩ | ⟨a,b⟩
      · simp [c,cross,a,b,disjoint_left.mp (dis k).symm b]
      simp [c,cross,a,b,disjoint_left.mp (dis k).symm b,mul_comm]
    · intro l _ hl
      have ha (a : i ∈ A l) (b : j ∈ B l) := hl (hu l (.inl ⟨a,b⟩))
      have hb (a : j ∈ A l) (b : i ∈ B l) := hl (hu l (.inr ⟨a,b⟩))
      unfold c cross
      split_ifs <;> first | exact add_zero 0 | exfalso; solve_by_elim
    · simp
  have swap (i) : ∑ j, ∑ k, (c k i j + c k j i) =
      ∑ k, ∑ j, (c k i j + c k j i) := sum_comm
  rw [sq, sum_mul]
  have row (i) : x i * ∑ j, x j = x i ^ 2 + ∑ k, ∑ j, (c k i j + c k j i) := by
    rw [mul_sum]
    simp_rw [pair i]
    rw [sum_add_distrib,swap]
    simp
  simp only [row, sum_add_distrib]
  congr 1
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun i k => ∑ j, c k j i), two_mul]
  congr 1
  · exact sum_congr rfl fun k _ => rectangle A B x k
  exact sum_congr rfl fun k _ => sum_comm.trans (rectangle A B x k)

/-- comb.algebraic.graham-pollak.proof — annihilate the total and the left sums. -/
theorem bound (_hn : 1 ≤ Fintype.card V) (dis : ∀ k, Disjoint (A k) (B k))
    (cover : ∀ i j, i ≠ j → ∃! k, (i ∈ A k ∧ j ∈ B k) ∨ (j ∈ A k ∧ i ∈ B k)) :
    Fintype.card V - 1 ≤ Fintype.card I := by
  classical
  have eqn := identitySquares A B dis cover
  by_contra! h
  let S : Option I → Finset V := fun k => k.elim univ A
  let L : (V → ℝ) →ₗ[ℝ] (Option I → ℝ) :=
    { toFun := fun x k => ∑ i ∈ S k, x i
      map_add' := by intros; ext; simp [sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum] }
  have hn : ¬ Function.Injective L := by
    intro hi
    have := LinearMap.finrank_le_finrank_of_injective hi
    simp at this
    omega
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨x,hx,ne⟩ := hn
  have total : ∑ i, x i = 0 := congrFun hx none
  have left (k) : ∑ i ∈ A k, x i = 0 := congrFun hx (some k)
  have hz := eqn x
  simp [total,left] at hz
  apply ne
  funext i
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (x j))).mp hz.symm i (mem_univ i))

/-- comb.algebraic.graham-pollak.proof — sharpness by the smaller endpoint. -/
theorem sharp (n : ℕ) (_hn : 1 ≤ n) :
    ∃ A B : Fin (n-1) → Finset (Fin n), (∀ k, Disjoint (A k) (B k)) ∧
      ∀ i j, i ≠ j → ∃! k, (i ∈ A k ∧ j ∈ B k) ∨ (j ∈ A k ∧ i ∈ B k) := by
  refine ⟨fun k => univ.filter (fun i => i.val = k.val),
    fun k => univ.filter (fun i => k.val < i.val), ?_, ?_⟩
  · intro k
    rw [disjoint_left]
    simp
    intros; omega
  intro i j h
  simp only [mem_filter, mem_univ, true_and]
  rcases lt_or_gt_of_ne h with a|a
  · exact ⟨⟨i.val,by omega⟩, Or.inl ⟨rfl,a⟩, fun k hk => Fin.ext (by dsimp; omega)⟩
  exact ⟨⟨j.val,by omega⟩, Or.inr ⟨rfl,a⟩, fun k hk => Fin.ext (by dsimp; omega)⟩

end Arche.Lessons.CountingAlgebra.GrahamPollak

import Arche.Lessons.Sparse.Greedy
import Arche.Lessons.Sparse.Welch

/-! `ana.sparse.eg-three-directions`: three unit vectors with equal angles in the plane. -/

namespace Arche.Lessons.Sparse.ThreeDirections

open Finset Matrix Shared

/-- The matrix with the columns `(1, 0)`, `(-1/2, √3/2)` and `(-1/2, -√3/2)`. -/
noncomputable def A : Matrix (Fin 2) (Fin 3) ℝ := !![1, -1 / 2, -1 / 2; 0, √3 / 2, -(√3 / 2)]

lemma r3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma unitColumns : UnitColumns A := by
  have := r3
  intro j
  fin_cases j <;> simp [A, Fin.sum_univ_two] <;> nlinarith

/-- The products of two different columns are all `-1/2`. -/
lemma products {i j : Fin 3} (h : i ≠ j) : Shared.col A i j = -1 / 2 := by
  have := r3
  fin_cases i <;> fin_cases j <;> simp [A, Shared.col, Fin.sum_univ_two] at h ⊢ <;> nlinarith

lemma coherence : IsCoherence A (1 / 2) := by
  have h : ∀ i j : Fin 3, i ≠ j → |Shared.col A i j| = 1 / 2 := fun i j hij => by
    rw [products hij]
    norm_num [abs_of_neg]
  exact ⟨⟨0, 1, by decide, (h 0 1 (by decide)).symm⟩, by
    rintro _ ⟨i, j, hij, rfl⟩; exact (h i j hij).le⟩

/-- Welch's bound for `m = 2` and `n = 3`. -/
lemma bound : √(((3 : ℕ) - (2 : ℕ) : ℝ) / ((2 : ℕ) * ((3 : ℕ) - 1))) = 1 / 2 := by
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

lemma tight : A * Aᵀ = (3 / 2 : ℝ) • 1 := by
  have := r3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith

/-- The measurements of a vector. -/
lemma mulVec_eq (x : Fin 3 → ℝ) :
    A *ᵥ x = ![x 0 - x 1 / 2 - x 2 / 2, √3 / 2 * (x 1 - x 2)] := by
  funext i
  fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The kernel consists of the multiples of `(1,1,1)`. -/
lemma kernel (v : Fin 3 → ℝ) : A *ᵥ v = 0 ↔ ∃ t : ℝ, v = t • ![1, 1, 1] := by
  rw [mulVec_eq]
  constructor
  · intro h
    have h0 : v 0 - v 1 / 2 - v 2 / 2 = 0 := by simpa using congrFun h 0
    have h1 : √3 / 2 * (v 1 - v 2) = 0 := by simpa using congrFun h 1
    have h2 : v 1 - v 2 = 0 := (mul_eq_zero.mp h1).resolve_left (by positivity)
    refine ⟨v 0, funext fun i => ?_⟩
    fin_cases i <;> simp <;> linarith
  · rintro ⟨t, rfl⟩
    funext i
    fin_cases i <;> simp; ring

/-- Every vector with at most one entry different from zero is recovered. -/
lemma recovered {x : Fin 3 → ℝ} (hx : IsSparse 1 x) : Recovered A x := by
  refine (NullSpace.nullSpace A 1).mpr (fun v hv hA S hS => ?_) x hx
  obtain ⟨t, rfl⟩ := (kernel v).mp hA
  have ht : 0 < |t| := abs_pos.mpr fun h => hv (by simp [h])
  have entry : ∀ i, |(t • ![1, 1, 1] : Fin 3 → ℝ) i| = |t| := fun i => by fin_cases i <;> simp
  rw [RestrictedIsometry.l1_part, RestrictedIsometry.l1_part]
  simp only [entry, sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul]
  refine mul_lt_mul_of_pos_right ?_ ht
  exact_mod_cast (by omega : S.card < 3 - S.card)

/-- The square of the length of the measurements. -/
lemma form (x : Fin 3 → ℝ) : Shared.sq (A *ᵥ x) =
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - x 0 * x 1 - x 0 * x 2 - x 1 * x 2 := by
  rw [mulVec_eq]
  simp only [Shared.sq, Fin.sum_univ_two, cons_val_zero, cons_val_one, mul_pow, div_pow, r3]
  ring

/-- For a vector that is zero outside `{i, j}`. -/
lemma form_two {i j : Fin 3} (hij : i ≠ j) {x : Fin 3 → ℝ} (h : ∀ k, k ≠ i → k ≠ j → x k = 0) :
    Shared.sq (A *ᵥ x) = x i ^ 2 + x j ^ 2 - x i * x j ∧ Shared.sq x = x i ^ 2 + x j ^ 2 := by
  rw [form, Shared.sq, Fin.sum_univ_three]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases i <;> fin_cases j <;> simp at hij h0 h1 h2 ⊢ <;> simp [*] <;>
    constructor <;> ring

lemma between {i j : Fin 3} (hij : i ≠ j) {x : Fin 3 → ℝ} (h : ∀ k, k ≠ i → k ≠ j → x k = 0) :
    1 / 2 * Shared.sq x ≤ Shared.sq (A *ᵥ x) ∧ Shared.sq (A *ᵥ x) ≤ 3 / 2 * Shared.sq x := by
  obtain ⟨e, f⟩ := form_two hij h
  rw [e, f]
  constructor <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]

lemma sparse_two {x : Fin 3 → ℝ} (hx : IsSparse 2 x) :
    ∃ i j : Fin 3, i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → x k = 0 := by
  obtain ⟨l, hl⟩ : ∃ l, l ∉ supp x := by
    by_contra! h
    have h1 := card_le_card (fun l _ => h l : (univ : Finset (Fin 3)) ⊆ supp x)
    have h2 : (supp x).card ≤ 2 := hx
    simp at h1
    omega
  have hl0 : x l = 0 := by simpa [mem_supp] using hl
  have key : ∀ l : Fin 3, ∃ i j, i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → k = l := by decide
  obtain ⟨i, j, hij, h⟩ := key l
  exact ⟨i, j, hij, fun k hi hj => by rw [h k hi hj, hl0]⟩

/-- Both bounds are reached, by `(1,1,0)` and `(1,-1,0)`. -/
lemma reached : Shared.sq (A *ᵥ ![1, 1, 0]) = 1 / 2 * Shared.sq ![(1 : ℝ), 1, 0] ∧
    Shared.sq (A *ᵥ ![1, -1, 0]) = 3 / 2 * Shared.sq ![(1 : ℝ), -1, 0] := by
  rw [form, form]
  constructor <;> simp [Shared.sq, Fin.sum_univ_three] <;> norm_num

lemma sparse_110 : IsSparse 2 ![(1 : ℝ), 1, 0] := by
  have : supp ![(1 : ℝ), 1, 0] ⊆ {0, 1} := by
    intro i hi
    rw [mem_supp] at hi
    fin_cases i <;> simp at hi ⊢
  exact (card_le_card this).trans (by decide)

lemma constant : IsIsometryConstant A 2 (1 / 2) := by
  refine ⟨⟨by norm_num, fun x hx => ?_⟩, fun δ hδ => ?_⟩
  · obtain ⟨i, j, hij, h⟩ := sparse_two hx
    have := between hij h
    constructor <;> linarith [this.1, this.2]
  · have h := (hδ.2 _ sparse_110).1
    rw [reached.1] at h
    simp [Shared.sq, Fin.sum_univ_three] at h
    linarith

lemma half_gt : √2 - 1 < (1 / 2 : ℝ) := by
  have : √(2 : ℝ) < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- `(5,0,0)`: its measurements, the three products, and the only possible first choice. -/
lemma five : A *ᵥ ![5, 0, 0] = (5 : ℝ) • Greedy.column A 0 ∧
    Greedy.column A 0 ⬝ᵥ (A *ᵥ ![5, 0, 0]) = 5 ∧
    Greedy.column A 1 ⬝ᵥ (A *ᵥ ![5, 0, 0]) = -5 / 2 ∧
    Greedy.column A 2 ⬝ᵥ (A *ᵥ ![5, 0, 0]) = -5 / 2 ∧
    ∀ j, Greedy.Largest A (A *ᵥ ![5, 0, 0]) j ↔ j = 0 := by
  have p0 : Greedy.column A 0 ⬝ᵥ (A *ᵥ ![5, 0, 0]) = 5 := by
    simp [Greedy.column, A, dotProduct, Fin.sum_univ_two]
  have p1 : Greedy.column A 1 ⬝ᵥ (A *ᵥ ![5, 0, 0]) = -5 / 2 := by
    simp [Greedy.column, A, dotProduct, Fin.sum_univ_two]; norm_num
  have p2 : Greedy.column A 2 ⬝ᵥ (A *ᵥ ![5, 0, 0]) = -5 / 2 := by
    simp [Greedy.column, A, dotProduct, Fin.sum_univ_two]; norm_num
  have a : |(-5 / 2 : ℝ)| = 5 / 2 := by norm_num [abs_of_neg]
  have b : |(5 : ℝ)| = 5 := by norm_num
  refine ⟨?_, p0, p1, p2, fun j => ⟨fun h => ?_, ?_⟩⟩
  · rw [mulVec_eq]
    funext i
    fin_cases i <;> simp [Greedy.column, A]
  · have h0 := h 0
    fin_cases j
    · rfl
    · exact absurd h0 (by simp only [Fin.mk_one, p0, p1, a, b]; norm_num)
    · exact absurd h0 (by simp only [Fin.reduceFinMk, p0, p2, a, b]; norm_num)
  · rintro rfl i
    fin_cases i
    · exact le_rfl
    · simp only [Fin.mk_one, p0, p1, a, b]; norm_num
    · simp only [Fin.reduceFinMk, p0, p2, a, b]; norm_num

/-- The greedy method finds every vector with one entry different from zero in one round. -/
lemma greedy_one {x : Fin 3 → ℝ} (hx : (supp x).card = 1) :
    (∃ S r, Greedy.Run A (A *ᵥ x) 1 S r) ∧
    ∀ S r, Greedy.Run A (A *ᵥ x) 1 S r → r 1 = 0 ∧ S 1 = supp x := by
  obtain ⟨all, _, ⟨S, r, h, _⟩, _⟩ :=
    Greedy.greedy (by norm_num) A unitColumns coherence x 1 hx (by norm_num)
  exact ⟨⟨S, r, h⟩, fun S r h => ⟨(all 1 S r h).2.1.mpr rfl, (all 1 S r h).2.2 rfl⟩⟩

/-- `(1,1,0)` and `(0,0,-1)` have the same measurements, and the second has the smaller sum. -/
lemma two_entries : A *ᵥ ![1, 1, 0] = A *ᵥ ![0, 0, -1] ∧
    l1 ![(1 : ℝ), 1, 0] = 2 ∧ l1 ![(0 : ℝ), 0, -1] = 1 ∧ ¬ Recovered A ![1, 1, 0] := by
  have e : A *ᵥ ![1, 1, 0] = A *ᵥ ![0, 0, -1] := by
    rw [mulVec_eq, mulVec_eq]
    funext i
    fin_cases i <;> simp
    norm_num
  have l : l1 ![(1 : ℝ), 1, 0] = 2 := by simp [l1, Fin.sum_univ_three]; norm_num
  have l' : l1 ![(0 : ℝ), 0, -1] = 1 := by simp [l1, Fin.sum_univ_three]
  refine ⟨e, l, l', fun h => ?_⟩
  have := h _ (fun h => by simpa using congrFun h 0) e.symm
  rw [l, l'] at this
  norm_num at this

/-- `ana.sparse.eg-three-directions`. All claims of the example. -/
theorem threeDirections :
    -- the coherence
    (UnitColumns A ∧ (∀ i j, i ≠ j → Shared.col A i j = -1 / 2) ∧ IsCoherence A (1 / 2) ∧
      √(((3 : ℕ) - (2 : ℕ) : ℝ) / ((2 : ℕ) * ((3 : ℕ) - 1))) = 1 / 2 ∧
      (∀ (B : Matrix (Fin 2) (Fin 3) ℝ) ν, UnitColumns B → IsCoherence B ν → 1 / 2 ≤ ν) ∧
      A * Aᵀ = (3 / 2 : ℝ) • 1) ∧
    -- vectors with one nonzero entry
    ((∀ v, A *ᵥ v = 0 ↔ ∃ t : ℝ, v = t • ![1, 1, 1]) ∧ (∀ x, IsSparse 1 x → Recovered A x) ∧
      (∀ x, (supp x).card = 1 → (∃ S r, Greedy.Run A (A *ᵥ x) 1 S r) ∧
        ∀ S r, Greedy.Run A (A *ᵥ x) 1 S r → r 1 = 0 ∧ S 1 = supp x) ∧
      A *ᵥ ![5, 0, 0] = (5 : ℝ) • Greedy.column A 0 ∧
      Greedy.column A 0 ⬝ᵥ (A *ᵥ ![5, 0, 0]) = 5 ∧
      Greedy.column A 1 ⬝ᵥ (A *ᵥ ![5, 0, 0]) = -5 / 2 ∧
      Greedy.column A 2 ⬝ᵥ (A *ᵥ ![5, 0, 0]) = -5 / 2 ∧
      ∀ j, Greedy.Largest A (A *ᵥ ![5, 0, 0]) j ↔ j = 0) ∧
    -- vectors with two nonzero entries
    (A *ᵥ ![1, 1, 0] = A *ᵥ ![0, 0, -1] ∧ l1 ![(1 : ℝ), 1, 0] = 2 ∧ l1 ![(0 : ℝ), 0, -1] = 1 ∧
      ¬ Recovered A ![1, 1, 0]) ∧
    -- the restricted isometry constant
    ((∀ i j, i ≠ j → ∀ x : Fin 3 → ℝ, (∀ k, k ≠ i → k ≠ j → x k = 0) →
        Shared.sq (A *ᵥ x) = x i ^ 2 + x j ^ 2 - x i * x j ∧
        1 / 2 * Shared.sq x ≤ Shared.sq (A *ᵥ x) ∧ Shared.sq (A *ᵥ x) ≤ 3 / 2 * Shared.sq x) ∧
      Shared.sq (A *ᵥ ![1, 1, 0]) = 1 / 2 * Shared.sq ![(1 : ℝ), 1, 0] ∧
      Shared.sq (A *ᵥ ![1, -1, 0]) = 3 / 2 * Shared.sq ![(1 : ℝ), -1, 0] ∧
      IsIsometryConstant A 2 (1 / 2) ∧ √2 - 1 < (1 / 2 : ℝ)) := by
  refine ⟨⟨unitColumns, fun _ _ => products, coherence, bound, fun B ν hB hν => ?_, tight⟩,
    ⟨kernel, fun _ => recovered, fun _ => greedy_one, five⟩, two_entries,
    ⟨fun i j hij x h => ⟨(form_two hij h).1, between hij h⟩, reached.1, reached.2, constant,
      half_gt⟩⟩
  rw [← bound]
  exact (Welch.welch (by norm_num) (by norm_num) (by norm_num) B hB hν).1

end Arche.Lessons.Sparse.ThreeDirections

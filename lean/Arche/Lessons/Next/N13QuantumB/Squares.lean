import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! The matrices that keep the sum of the absolute values, or of the fourth powers. -/

open Matrix

namespace Arche.Lessons.Next.N13QuantumB.Squares

variable {n : ℕ}

/-- `∑ |(Bv)_i|^p = ∑ |v_i|^p` for all `v`. -/
def Keeps (p : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ v : Fin n → ℝ, ∑ i, |(B *ᵥ v) i| ^ p = ∑ i, |v i| ^ p

/-- Step 1, first half: each column has the sum `1`. -/
theorem column {p : ℕ} (hp : p ≠ 0) {B : Matrix (Fin n) (Fin n) ℝ} (h : Keeps p B) (j : Fin n) :
    ∑ i, |B i j| ^ p = 1 := by
  have := h (Pi.single j 1)
  simp only [mulVec_single_one, col_apply] at this
  rw [this, Finset.sum_eq_single j (fun b _ hb => by simp [hb, hp]) (by simp)]
  simp

/-- The sum of `|v_i|^p` for `v = e_j + s e_k`, `s = ±1`. -/
theorem two {p : ℕ} (hp : p ≠ 0) {j k : Fin n} (hjk : j ≠ k) {s : ℝ} (hs : |s| = 1) :
    ∑ i, |(Pi.single j (1 : ℝ) + s • Pi.single k (1 : ℝ) : Fin n → ℝ) i| ^ p = 2 := by
  have e (i : Fin n) : |(Pi.single j (1 : ℝ) + s • Pi.single k (1 : ℝ) : Fin n → ℝ) i| ^ p =
      (if i = j then 1 else 0) + if i = k then 1 else 0 := by
    by_cases h1 : i = j
    · subst h1; simp [hjk]
    · by_cases h2 : i = k
      · subst h2; simp [h1, hs]
      · simp [h1, h2, hp]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

/-- Step 1, second half: the equations for `e_j + e_k` and `e_j - e_k`, added. -/
theorem added {p : ℕ} (hp : p ≠ 0) {B : Matrix (Fin n) (Fin n) ℝ} (h : Keeps p B) {j k : Fin n}
    (hjk : j ≠ k) : ∑ i, (|B i j + B i k| ^ p + |B i j - B i k| ^ p) = 4 := by
  have plus := h (Pi.single j 1 + (1 : ℝ) • Pi.single k 1)
  have minus := h (Pi.single j 1 + (-1 : ℝ) • Pi.single k 1)
  rw [two hp hjk (by simp)] at plus minus
  simp only [mulVec_add, mulVec_smul, mulVec_single_one, Pi.add_apply, Pi.smul_apply, col_apply,
    smul_eq_mul, one_mul, neg_mul, ← sub_eq_add_neg] at plus minus
  rw [Finset.sum_add_distrib, plus, minus]
  norm_num

/-- Step 2: for `p = 1` two columns have no common place. -/
theorem apart_one {B : Matrix (Fin n) (Fin n) ℝ} (h : Keeps 1 B) {j k : Fin n} (hjk : j ≠ k)
    (i : Fin n) : B i j = 0 ∨ B i k = 0 := by
  have key (s t : ℝ) : |s + t| ^ 1 + |s - t| ^ 1 = 2 * |s| ^ 1 + 2 * |t| ^ 1 - 2 * min |s| |t| := by
    have : |s + t| + |s - t| = 2 * max |s| |t| := by
      rcases abs_cases (s + t) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (s - t) with ⟨b, _⟩ | ⟨b, _⟩ <;>
      rcases abs_cases s with ⟨c, _⟩ | ⟨c, _⟩ <;> rcases abs_cases t with ⟨d, _⟩ | ⟨d, _⟩ <;>
      rcases max_cases |s| |t| with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [a, b, e] <;> linarith
    rw [pow_one, pow_one, pow_one, pow_one, this]
    linarith [min_add_max |s| |t|]
  have four := added one_ne_zero h hjk
  simp only [key, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    column one_ne_zero h] at four
  have zero : ∑ i, min |B i j| |B i k| = 0 := by linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg
    fun i _ => le_min (abs_nonneg (B i j)) (abs_nonneg (B i k))).1 zero i (Finset.mem_univ i)
  rcases min_choice |B i j| |B i k| with e | e <;> rw [e] at this
  · exact Or.inl (abs_eq_zero.1 this)
  · exact Or.inr (abs_eq_zero.1 this)

/-- Step 3: the same for `p = 4`. -/
theorem apart_four {B : Matrix (Fin n) (Fin n) ℝ} (h : Keeps 4 B) {j k : Fin n} (hjk : j ≠ k)
    (i : Fin n) : B i j = 0 ∨ B i k = 0 := by
  have even (s : ℝ) : |s| ^ 4 = s ^ 4 := Even.pow_abs (by decide) s
  have key (s t : ℝ) : |s + t| ^ 4 + |s - t| ^ 4 = 2 * |s| ^ 4 + 12 * (s * t) ^ 2 + 2 * |t| ^ 4 := by
    simp only [even]; ring
  have four := added (by norm_num) h hjk
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, column four_ne_zero h] at four
  have zero : ∑ i, (B i j * B i k) ^ 2 = 0 := by linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (B i j * B i k)).1 zero i
    (Finset.mem_univ i)
  exact mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- ana.quantum.why-squares.proof. -/
theorem why_squares :
    (∀ (n p : ℕ), 1 ≤ n → (p = 1 ∨ p = 4) → ∀ B : Matrix (Fin n) (Fin n) ℝ, Keeps p B →
      (∀ i, ∃! j, B i j ≠ 0) ∧ (∀ j, ∃! i, B i j ≠ 0) ∧
      ∀ i j, B i j ≠ 0 → B i j = 1 ∨ B i j = -1) ∧
    ∀ (α : ℝ) (v : Fin 2 → ℝ),
      (!![Real.cos α, -Real.sin α; Real.sin α, Real.cos α] *ᵥ v) 0 ^ 2 +
        (!![Real.cos α, -Real.sin α; Real.sin α, Real.cos α] *ᵥ v) 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  constructor
  · intro n p _ hp B h
    have p0 : p ≠ 0 := by rcases hp with rfl | rfl <;> norm_num
    have apart {j k : Fin n} (hjk : j ≠ k) (i : Fin n) : B i j = 0 ∨ B i k = 0 := by
      rcases hp with rfl | rfl
      · exact apart_one h hjk i
      · exact apart_four h hjk i
    -- Step 4: a row for each column; different columns have different rows.
    have ex (j : Fin n) : ∃ i, B i j ≠ 0 := by
      by_contra none
      push Not at none
      have := column p0 h j
      simp [none, p0] at this
    choose r hr using ex
    have rows {i j k : Fin n} (a : B i j ≠ 0) (b : B i k ≠ 0) : j = k := by
      by_contra ne
      exact (apart ne i).elim a b
    have inj : Function.Injective r := fun j k e => rows (hr j) (e ▸ hr k)
    have sur : Function.Surjective r := Finite.injective_iff_surjective.1 inj
    have cols {i j : Fin n} (a : B i j ≠ 0) : i = r j := by
      obtain ⟨k, rfl⟩ := sur i
      rw [rows a (hr k)]
    refine ⟨fun i => ?_, fun j => ⟨r j, hr j, fun i a => cols a⟩, fun i j a => ?_⟩
    · obtain ⟨j, rfl⟩ := sur i
      exact ⟨j, hr j, fun k a => rows a (hr j)⟩
    · have one := column p0 h j
      rw [Finset.sum_eq_single i (fun b _ hb => ?_) (by simp)] at one
      · exact eq_or_eq_neg_of_abs_eq ((pow_eq_one_iff_of_nonneg (abs_nonneg _) p0).1 one)
      · by_contra nz
        have : B b j ≠ 0 := fun z => nz (by simp [z, p0])
        exact hb ((cols this).trans (cols a).symm)
  · intro α v
    simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq α

end Arche.Lessons.Next.N13QuantumB.Squares

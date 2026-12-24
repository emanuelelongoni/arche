import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# The perceptron makes few mistakes

`prob.learning.perceptron.proof`. The times are counted from `0`.
-/

namespace Arche.Lessons.Learning.Perceptron

open Finset
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Classical in
/-- The vectors of the perceptron: it starts with `0` and adds `y_t x_t` after a mistake. -/
noncomputable def weight (x : ℕ → V) (y : ℕ → ℝ) : ℕ → V
  | 0 => 0
  | t + 1 => if y t * ⟪weight x y t, x t⟫ ≤ 0 then weight x y t + y t • x t else weight x y t

/-- The perceptron makes a mistake at time `t`. -/
def Mistake (x : ℕ → V) (y : ℕ → ℝ) (t : ℕ) : Prop := y t * ⟪weight x y t, x t⟫ ≤ 0

open Classical in
/-- The number of mistakes before the time `t`. -/
noncomputable def mistakes (x : ℕ → V) (y : ℕ → ℝ) (t : ℕ) : ℕ := #{s ∈ range t | Mistake x y s}

variable {x : ℕ → V} {y : ℕ → ℝ}

theorem weight_mistake {t : ℕ} (h : Mistake x y t) :
    weight x y (t + 1) = weight x y t + y t • x t := by
  rw [weight]
  exact ite_eq_left h

theorem weight_right {t : ℕ} (h : ¬ Mistake x y t) : weight x y (t + 1) = weight x y t := by
  rw [weight]
  exact ite_eq_right h

theorem mistakes_mistake {t : ℕ} (h : Mistake x y t) :
    mistakes x y (t + 1) = mistakes x y t + 1 := by
  classical
  rw [mistakes, range_add_one, filter_insert, ite_eq_left h, card_insert_of_notMem (by simp)]
  rfl

theorem mistakes_right {t : ℕ} (h : ¬ Mistake x y t) :
    mistakes x y (t + 1) = mistakes x y t := by
  classical
  rw [mistakes, range_add_one, filter_insert, ite_eq_right h]
  rfl

/-- Step 1: each mistake adds at least `γ` to the component along `u`. -/
theorem component {u : V} {γ : ℝ} (N : ℕ) (hu : ∀ t < N, γ ≤ y t * ⟪u, x t⟫) :
    ∀ t ≤ N, mistakes x y t * γ ≤ ⟪weight x y t, u⟫ := by
  intro t
  induction t with
  | zero => intro _; simp [mistakes, weight]
  | succ t ih =>
    intro ht
    have i := ih (by omega)
    by_cases h : Mistake x y t
    · rw [mistakes_mistake h, weight_mistake h, inner_add_left, real_inner_smul_left,
        real_inner_comm u (x t)]
      have := hu t (by omega)
      push_cast
      linarith
    · rw [mistakes_right h, weight_right h]
      exact i

/-- Step 2: each mistake adds at most `R ^ 2` to the square of the length. -/
theorem length {R : ℝ} (N : ℕ) (hy : ∀ t < N, y t = 1 ∨ y t = -1) (hR : ∀ t < N, ‖x t‖ ≤ R) :
    ∀ t ≤ N, ‖weight x y t‖ ^ 2 ≤ mistakes x y t * R ^ 2 := by
  intro t
  induction t with
  | zero => intro _; simp [mistakes, weight]
  | succ t ih =>
    intro ht
    have i := ih (by omega)
    by_cases h : Mistake x y t
    · have h1 : ‖y t • x t‖ = ‖x t‖ := by
        rcases hy t (by omega) with e | e <;> simp [e]
      have h2 : ‖x t‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR t (by omega)) 2
      have h3 : y t * ⟪weight x y t, x t⟫ ≤ 0 := h
      rw [mistakes_mistake h, weight_mistake h, norm_add_sq_real, h1, real_inner_smul_right]
      push_cast
      linarith
    · rw [mistakes_right h, weight_right h]
      exact i

/-- Step 3, for the mistakes before the time `N`. -/
theorem mistakes_le {u : V} {R γ : ℝ} (N : ℕ) (hγ : 0 < γ) (hR : 0 < R) (hu : ‖u‖ = 1)
    (hy : ∀ t < N, y t = 1 ∨ y t = -1) (hx : ∀ t < N, ‖x t‖ ≤ R)
    (hm : ∀ t < N, γ ≤ y t * ⟪u, x t⟫) : (mistakes x y N : ℝ) ≤ (R / γ) ^ 2 := by
  set k : ℝ := (mistakes x y N : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have h1 : k * γ ≤ √k * R := by
    calc k * γ ≤ ⟪weight x y N, u⟫ := component N hm N le_rfl
      _ ≤ ‖weight x y N‖ * ‖u‖ := real_inner_le_norm _ _
      _ = ‖weight x y N‖ := by rw [hu, mul_one]
      _ ≤ √(k * R ^ 2) := Real.le_sqrt_of_sq_le (length N hy hx N le_rfl)
      _ = √k * R := by rw [Real.sqrt_mul hk, Real.sqrt_sq hR.le]
  rcases hk.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have hs : 0 < √k := Real.sqrt_pos.2 h0
    have h2 : √k * γ ≤ R := by
      refine le_of_mul_le_mul_left ?_ hs
      rw [← mul_assoc, Real.mul_self_sqrt hk]
      exact h1
    have h3 : √k ≤ R / γ := (le_div_iff₀ hγ).2 h2
    calc k = √k ^ 2 := (Real.sq_sqrt hk).symm
      _ ≤ (R / γ) ^ 2 := pow_le_pow_left₀ hs.le h3 2

/-- `prob.learning.perceptron.proof`. Finite sequences: only the examples before the time `N` have
to satisfy the hypotheses, and they alone determine the mistakes that are counted. Infinite
sequences: the set of all mistakes is finite and has at most `(R / γ) ^ 2` elements. -/
theorem perceptron (x : ℕ → V) (y : ℕ → ℝ) (u : V) (R γ : ℝ) (hR : 0 < R) (hγ : 0 < γ)
    (hu : ‖u‖ = 1) :
    (∀ N : ℕ, (∀ t < N, (y t = 1 ∨ y t = -1) ∧ ‖x t‖ ≤ R ∧ γ ≤ y t * ⟪u, x t⟫) →
      ({t | t < N ∧ Mistake x y t}.ncard : ℝ) ≤ (R / γ) ^ 2) ∧
    ((∀ t, (y t = 1 ∨ y t = -1) ∧ ‖x t‖ ≤ R ∧ γ ≤ y t * ⟪u, x t⟫) →
      {t | Mistake x y t}.Finite ∧ ({t | Mistake x y t}.ncard : ℝ) ≤ (R / γ) ^ 2) := by
  classical
  have fin : ∀ N : ℕ, (∀ t < N, (y t = 1 ∨ y t = -1) ∧ ‖x t‖ ≤ R ∧ γ ≤ y t * ⟪u, x t⟫) →
      (mistakes x y N : ℝ) ≤ (R / γ) ^ 2 := fun N h =>
    mistakes_le N hγ hR hu (fun t ht => (h t ht).1) (fun t ht => (h t ht).2.1)
      fun t ht => (h t ht).2.2
  refine ⟨fun N h => ?_, fun h => ?_⟩
  · have e : {t | t < N ∧ Mistake x y t} = ({s ∈ range N | Mistake x y s} : Finset ℕ) := by
      ext t; simp
    rw [e, Set.ncard_coe_finset]
    exact fin N h
  · -- every finite set of mistakes lies before some time
    have bound : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ {t | Mistake x y t} → (#F : ℝ) ≤ (R / γ) ^ 2 := by
      intro F hF
      obtain ⟨N, hN⟩ := F.exists_nat_subset_range
      refine le_trans ?_ (fin N fun t _ => h t)
      exact Nat.cast_le.2 (card_le_card fun t ht => mem_filter.2 ⟨hN ht, hF ht⟩)
    have hfin : {t | Mistake x y t}.Finite := by
      by_contra hinf
      obtain ⟨F, hF, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊(R / γ) ^ 2⌋₊ + 1)
      have := bound F hF
      rw [hc] at this
      push_cast at this
      exact absurd (Nat.lt_floor_add_one ((R / γ) ^ 2)) (not_lt.2 this)
    refine ⟨hfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact bound _ (by simp)

end Arche.Lessons.Learning.Perceptron

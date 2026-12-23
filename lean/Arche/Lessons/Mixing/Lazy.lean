import Arche.Lessons.Mixing.Conductance
import Arche.Lessons.Mixing.Spectral

/-! Lazy reversible chains: the conductance alone bounds the distance `d(t)`. -/

open Matrix Finset
open Arche.Lessons.Positive.Stationary Arche.Lessons.MarkovChains.Reversible
open Arche.Lessons.Mixing.Shared Arche.Lessons.Mixing.Eigenvalues
open Arche.Lessons.Mixing.Conductance Arche.Lessons.Mixing.Spectral
noncomputable section
namespace Arche.Lessons.Mixing.Lazy
variable {S : Type} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {p : S → ℝ}

/-- The chain `R = 2P - I`. -/
def double (P : Matrix S S ℝ) : Matrix S S ℝ := (2 : ℝ) • P - 1

lemma double_rev (h : Rev P p) (lazy : ∀ x, 1 / 2 ≤ P x x) : Rev (double P) p := by
  refine ⟨⟨fun x y => ?_, fun x => ?_⟩, h.pos, h.one, fun x y => ?_⟩
  · by_cases e : x = y
    · subst e; simp [double]; linarith [lazy x]
    · simp [double, e, h.chain.1 x y]
  · simp [double, Matrix.one_apply, sum_sub_distrib, ← mul_sum, h.chain.2 x]; norm_num
  · by_cases e : x = y
    · subst e; rfl
    · simp [double, e, Ne.symm e]
      linear_combination 2 * h.bal x y

/-- Every eigenvalue of a reversible chain is one of the `λ_j`, so it is at least `-1`. -/
lemma eigen_ge [Nonempty S] {R : Matrix S S ℝ} (h : Rev R p) (l : ℝ) (f : S → ℝ) (nf : f ≠ 0)
    (ef : R *ᵥ f = l • f) : -1 ≤ l := by
  obtain ⟨B, b1, -, -⟩ := h.frame
  obtain ⟨j, hj⟩ : ∃ j, innerW p f (B.f j) ≠ 0 := by
    by_contra! c
    exact nf (funext fun x => by rw [B.expand f x]; simp [c])
  have sym : innerW p (R *ᵥ f) (B.f j) = innerW p f (R *ᵥ B.f j) := by
    simp only [innerW, mulVec, dotProduct, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
      linear_combination f y * B.f j x * h.bal x y
  have e : l * innerW p f (B.f j) = B.l j * innerW p f (B.f j) := by
    rw [ef, B.eigen] at sym
    simp only [innerW, Pi.smul_apply, smul_eq_mul, mul_sum] at sym ⊢
    convert sym using 1 <;> exact sum_congr rfl fun x _ => by ring
  rw [mul_right_cancel₀ hj e]
  exact (abs_le.mp (b1 j)).1

/-- Step 1, for every real eigenvalue with an eigenfunction. -/
lemma nonneg [Nonempty S] (h : Rev P p) (lazy : ∀ x, 1 / 2 ≤ P x x) (l : ℝ) (f : S → ℝ)
    (nf : f ≠ 0) (ef : P *ᵥ f = l • f) : 0 ≤ l := by
  have e : double P *ᵥ f = (2 * l - 1) • f := by
    rw [double, sub_mulVec, smul_mulVec, ef, one_mulVec, smul_smul, sub_smul, one_smul]
  linarith [eigen_ge (double_rev h lazy) _ f nf e]

/-- x.prob.mixing.lazy.solution. Part (a) is stated for the eigenvalues with eigenfunctions and
for the whole list of the `n` eigenvalues with multiplicity. -/
theorem lazy [Nonempty S] (h : Rev P p) (n2 : 2 ≤ Fintype.card S)
    (hl : ∀ x, 1 / 2 ≤ P x x) :
    (∀ (l : ℝ) (f : S → ℝ), f ≠ 0 → P *ᵥ f = l • f → 0 ≤ l) ∧
    ((eigs P).length = Fintype.card S ∧ ∀ l ∈ eigs P, 0 ≤ l) ∧
    (0 < conductance P p → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ t : ℕ,
      2 / conductance P p ^ 2 * Real.log (1 / (ε * pmin p)) ≤ t → d P p t ≤ ε) := by
  obtain ⟨B, b1, -, -⟩ := h.frame
  have nf (j) : B.f j ≠ 0 := by
    intro e
    have := B.orth j j
    simp [e, innerW] at this
  have pos (j) : 0 ≤ B.l j := nonneg h hl _ _ (nf j) (B.eigen j)
  refine ⟨nonneg h hl, ⟨length_eigs B, fun l hl => ?_⟩, fun cp ε e0 e1 t ht => ?_⟩
  · rw [eigs, Multiset.mem_sort, roots_eq B] at hl
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hl
    exact pos j
  -- the largest `|λ_j|` with `j ≥ 2` is `λ₂`
  have same : lamStar P = lam2 P := by
    obtain ⟨⟨i, hi, ei⟩, mi⟩ := lamStar_spec B b1 n2
    obtain ⟨⟨j, hj, ej⟩, mj⟩ := lam2_spec B b1 n2
    apply le_antisymm
    · rw [← ei, abs_of_nonneg (pos i)]; exact mj i hi
    · rw [← ej]; exact (le_abs_self _).trans (mi j hj)
  have low := (conductance_gap h n2).2.1
  rw [← same] at low
  have sq : 0 < conductance P p ^ 2 / 2 := by positivity
  have rel : trel P ≤ 2 / conductance P p ^ 2 := by
    refine (one_div_le_one_div_of_le sq low).trans (le_of_eq ?_)
    rw [one_div_div]
  have m := pmin_pos h
  have m1 : pmin p ≤ 1 := by
    obtain ⟨x⟩ := ‹Nonempty S›
    exact (pmin_le p x).trans (h.one ▸ single_le_sum (fun y _ => (h.pos y).le) (mem_univ x))
  have lg : 0 ≤ Real.log (1 / (ε * pmin p)) :=
    Real.log_nonneg ((one_le_div (mul_pos e0 m)).mpr (by nlinarith))
  exact (spectral h n2 (by linarith) ε e0 e1 t).1
    ((mul_le_mul_of_nonneg_right rel lg).trans ht)

end Arche.Lessons.Mixing.Lazy

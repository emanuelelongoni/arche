import Mathlib
import Arche.Lessons.Positive.Convergence

/-!
Common definitions for the cluster prob-mixing: finite chains, total variation, joint
distributions, and the distances `d` and `dbar` to equilibrium.

`Chain P` (stochastic matrix), `simplex S` (distributions), `Joint w μ ν` (joint distributions)
and `mass z` (sum of absolute values) come from the certificates of the cluster lin-positive.
A stationary distribution is `π ∈ simplex S` with `π ᵥ* P = π`. The row of `P ^ t` for the
state `x` is `(P ^ t) x`.
-/

open Matrix Finset
open Arche.Lessons.Positive.Stationary Arche.Lessons.Positive.Convergence
noncomputable section
namespace Arche.Lessons.Mixing.Shared
variable {S : Type*} [Fintype S]

/-- The probability `μ(A)` of an event. -/
def event (μ : S → ℝ) (A : Finset S) : ℝ := ∑ x ∈ A, μ x

/-- Total variation distance: the maximum of `|μ(A) - ν(A)|` over all events `A`. -/
def tv (μ ν : S → ℝ) : ℝ :=
  (univ : Finset (Finset S)).sup' univ_nonempty fun A => |event μ A - event ν A|

lemma event_le_tv (μ ν : S → ℝ) (A : Finset S) : |event μ A - event ν A| ≤ tv μ ν :=
  le_sup' (fun A => |event μ A - event ν A|) (mem_univ A)

lemma tv_le {μ ν : S → ℝ} {c : ℝ} (h : ∀ A, |event μ A - event ν A| ≤ c) : tv μ ν ≤ c :=
  sup'_le _ _ fun A _ => h A

lemma tv_attained (μ ν : S → ℝ) : ∃ A, tv μ ν = |event μ A - event ν A| := by
  obtain ⟨A, _, h⟩ := exists_mem_eq_sup' (univ_nonempty (α := Finset S))
    fun A => |event μ A - event ν A|
  exact ⟨A, h⟩

lemma tv_nonneg (μ ν : S → ℝ) : 0 ≤ tv μ ν := (abs_nonneg _).trans (event_le_tv μ ν ∅)

lemma tv_comm (μ ν : S → ℝ) : tv μ ν = tv ν μ := by simp only [tv, abs_sub_comm]

lemma tv_self (μ : S → ℝ) : tv μ μ = 0 :=
  le_antisymm (tv_le fun A => by simp) (tv_nonneg _ _)

variable [DecidableEq S]

/-- The probability that the two coordinates of a table differ. -/
def apart (w : S → S → ℝ) : ℝ := ∑ x, ∑ y, if x = y then 0 else w x y

variable [Nonempty S]

/-- `d(t)`: the greatest distance of a row of `P ^ t` from `π`. -/
def d (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun x => tv ((P ^ t) x) π

/-- `d̄(t)`: the greatest distance of two rows of `P ^ t`. -/
def dbar (P : Matrix S S ℝ) (t : ℕ) : ℝ :=
  univ.sup' univ_nonempty fun p : S × S => tv ((P ^ t) p.1) ((P ^ t) p.2)

lemma row_le_d (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) (x : S) : tv ((P ^ t) x) π ≤ d P π t :=
  le_sup' (fun x => tv ((P ^ t) x) π) (mem_univ x)

lemma d_le {P : Matrix S S ℝ} {π : S → ℝ} {t : ℕ} {c : ℝ} (h : ∀ x, tv ((P ^ t) x) π ≤ c) :
    d P π t ≤ c := sup'_le _ _ fun x _ => h x

lemma d_attained (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) : ∃ x, d P π t = tv ((P ^ t) x) π := by
  obtain ⟨x, _, h⟩ := exists_mem_eq_sup' (univ_nonempty (α := S)) fun x => tv ((P ^ t) x) π
  exact ⟨x, h⟩

lemma rows_le_dbar (P : Matrix S S ℝ) (t : ℕ) (x y : S) :
    tv ((P ^ t) x) ((P ^ t) y) ≤ dbar P t :=
  le_sup' (fun p : S × S => tv ((P ^ t) p.1) ((P ^ t) p.2)) (mem_univ (x, y))

lemma dbar_le {P : Matrix S S ℝ} {t : ℕ} {c : ℝ}
    (h : ∀ x y, tv ((P ^ t) x) ((P ^ t) y) ≤ c) : dbar P t ≤ c :=
  sup'_le _ _ fun p _ => h p.1 p.2

lemma d_nonneg (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) : 0 ≤ d P π t := by
  obtain ⟨x, h⟩ := d_attained P π t
  exact h ▸ tv_nonneg _ _

lemma dbar_nonneg (P : Matrix S S ℝ) (t : ℕ) : 0 ≤ dbar P t := by
  obtain ⟨x⟩ := ‹Nonempty S›
  exact (tv_nonneg _ _).trans (rows_le_dbar P t x x)

omit [DecidableEq S] [Nonempty S] in
/-- A row of a stochastic matrix is a distribution. -/
lemma row_mem {P : Matrix S S ℝ} (h : Chain P) (x : S) : P x ∈ simplex S := ⟨h.1 x, h.2 x⟩

omit [Nonempty S] in
/-- The distribution after `t` steps is a distribution. -/
lemma pow_row_mem {P : Matrix S S ℝ} (h : Chain P) (t : ℕ) (x : S) : (P ^ t) x ∈ simplex S :=
  row_mem (powers h t) x

end Arche.Lessons.Mixing.Shared

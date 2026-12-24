import Mathlib.Algebra.Order.Round
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! The distance to the nearest integer and Bohr sets in the integers modulo N. -/

noncomputable section
open Finset
namespace Arche.Lessons.Sumsets.Shared

/-- The distance of t from the nearest integer. -/
def near (t : ℝ) : ℝ := |t - round t|

lemma near_add_int (t : ℝ) (n : ℤ) : near (t + n) = near t := by
  unfold near; rw [round_add_intCast]; push_cast; congr 1; ring

/-- It is the smallest distance from an integer. -/
lemma near_le (t : ℝ) (n : ℤ) : near t ≤ |t - n| := round_le t n

lemma near_nonneg (t : ℝ) : 0 ≤ near t := abs_nonneg _

lemma near_int_mul (j : ℤ) (t : ℝ) : near (j * t) ≤ |(j : ℝ)| * near t := by
  refine (near_le _ (j * round t)).trans (le_of_eq ?_)
  rw [near, ← abs_mul]; push_cast; congr 1; ring

/-- Integers that agree modulo N have the same distance after division by N. -/
lemma near_congr {N : ℕ} [NeZero N] {a b : ℤ} (h : (a : ZMod N) = b) :
    near ((a : ℝ) / N) = near ((b : ℝ) / N) := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b a N).mp h.symm
  have nz : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have e : (a : ℝ) = b + N * c := by
    have : a = b + N * c := by omega
    exact_mod_cast this
  rw [e, add_div, mul_div_cancel_left₀ _ nz, near_add_int]

/-- The number ‖ξx/N‖, computed with the representatives in {0,…,N-1}. -/
def size {N : ℕ} (ξ x : ZMod N) : ℝ := near ((ξ.val : ℝ) * x.val / N)

/-- It may be computed with any representatives. -/
lemma size_eq {N : ℕ} [NeZero N] (a b : ℤ) :
    size (a : ZMod N) (b : ZMod N) = near ((a : ℝ) * b / N) := by
  have := near_congr (N := N) (a := ((a : ZMod N).val : ℤ) * ((b : ZMod N).val : ℤ))
    (b := a * b) (by push_cast; simp)
  unfold size; push_cast at this; exact this

/-- The Bohr set B(Γ,ϱ). -/
def bohr {N : ℕ} [NeZero N] (Γ : Finset (ZMod N)) (ϱ : ℝ) : Finset (ZMod N) :=
  open Classical in {x | ∀ ξ ∈ Γ, size ξ x ≤ ϱ}

lemma mem_bohr {N : ℕ} [NeZero N] {Γ : Finset (ZMod N)} {ϱ : ℝ} {x : ZMod N} :
    x ∈ bohr Γ ϱ ↔ ∀ ξ ∈ Γ, size ξ x ≤ ϱ := by simp [bohr]
end Arche.Lessons.Sumsets.Shared

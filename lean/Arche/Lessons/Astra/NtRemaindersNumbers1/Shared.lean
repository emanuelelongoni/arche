import Mathlib

namespace Arche.Lessons.Astra.NtRemaindersNumbers1.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal


/-- The six free real coefficients, in the normalization of Step 1. -/
structure Form where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

def Form.Q (P : Form) (x y : ℝ) := (P.a*x^2 + 2*P.b*x*y + P.c*y^2)/2
def Form.L (P : Form) (x y : ℝ) := P.d*x + P.e*y
def Form.val (P : Form) (x y : ℝ) := P.Q x y + P.L x y + P.f

abbrev Grid := ℕ × ℕ
abbrev Numbering := Grid ≃ ℕ
def Fits (P : Form) (g : Numbering) := ∀ x y : ℕ, (g (x,y) : ℝ) = P.val x y
def Pairs (P : Form) := ∃ g : Numbering, Fits P g

variable {P : Form} {g : Numbering}

def Form.swap (P : Form) : Form := ⟨P.c,P.b,P.a,P.e,P.d,P.f⟩

theorem Form.swap_val (P : Form) (x y : ℝ) : P.swap.val x y = P.val y x := by
  simp only [Form.val,Form.Q,Form.L,Form.swap]
  ring

theorem Fits.swap (h : Fits P g) : Fits P.swap ((Equiv.prodComm _ _).trans g) := by
  intro x y
  rw [Form.swap_val]
  exact h y x

/-- Integer second and first differences at the origin. -/
structure Data (P : Form) where
  A : ℤ
  B : ℤ
  C : ℤ
  U : ℤ
  V : ℤ
  F : ℕ
  a : (A : ℝ) = P.a
  b : (B : ℝ) = P.b
  c : (C : ℝ) = P.c
  u : (U : ℝ) = P.a/2 + P.d
  v : (V : ℝ) = P.c/2 + P.e
  f : (F : ℝ) = P.f

def Fits.data (h : Fits P g) : Data P where
  A := (g (2,0) : ℤ) - 2*g (1,0) + g (0,0)
  B := (g (1,1) : ℤ) - g (1,0) - g (0,1) + g (0,0)
  C := (g (0,2) : ℤ) - 2*g (0,1) + g (0,0)
  U := (g (1,0) : ℤ) - g (0,0)
  V := (g (0,1) : ℤ) - g (0,0)
  F := g (0,0)
  a := by push_cast; unfold Fits at h; simp [h,Form.val,Form.Q,Form.L]; ring
  b := by push_cast; unfold Fits at h; simp [h,Form.val,Form.Q,Form.L]; ring
  c := by push_cast; unfold Fits at h; simp [h,Form.val,Form.Q,Form.L]; ring
  u := by push_cast; unfold Fits at h; simp [h,Form.val,Form.Q,Form.L]
  v := by push_cast; unfold Fits at h; simp [h,Form.val,Form.Q,Form.L]
  f := by unfold Fits at h; simp [h,Form.val,Form.Q,Form.L]

theorem Fits.zero (h : Fits P g) : (g (0,0) : ℝ) = P.f := h.data.f
theorem Fits.nonneg (h : Fits P g) : 0 ≤ P.f := by rw [← h.zero]; positivity

def Data.D (s : Data P) := 2*s.U-s.A
def Data.E (s : Data P) := 2*s.V-s.C

theorem Data.d (s : Data P) : (s.D : ℝ) = 2*P.d := by
  unfold D
  push_cast
  rw [s.u,s.a]
  ring

theorem Data.e (s : Data P) : (s.E : ℝ) = 2*P.e := by
  unfold E
  push_cast
  rw [s.v,s.c]
  ring

theorem twice (s : Data P) (h : Fits P g) (x y : ℕ) :
    2*(g (x,y) : ℤ) = s.A*x^2 + 2*s.B*x*y + s.C*y^2 + s.D*x + s.E*y + 2*s.F := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [s.a,s.b,s.c,s.d,s.e,s.f,h x y]
  unfold Form.val Form.Q Form.L
  ring

theorem ray (P : Form) (t x y : ℝ) :
    P.val (t*x) (t*y) = P.Q x y * t^2 + P.L x y * t + P.f := by
  unfold Form.val Form.Q Form.L
  ring

def Positive (P : Form) := ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < x+y → 0 < P.Q x y

theorem Positive.a (h : Positive P) : 0 < P.a := by
  have t := h 1 0 (by norm_num) (by norm_num) (by norm_num)
  simpa [Form.Q] using t

theorem Positive.c (h : Positive P) : 0 < P.c := by
  have t := h 0 1 (by norm_num) (by norm_num) (by norm_num)
  simpa [Form.Q] using t
end
end Arche.Lessons.Astra.NtRemaindersNumbers1.Shared


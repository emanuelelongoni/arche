import Mathlib

noncomputable section
namespace Arche.ColumnFinite
open Finsupp

abbrev V := ℕ →₀ ℝ
abbrev Mat := Module.End ℝ V
local instance (priority := 5000) matRing : Ring Mat := inferInstance
def e (j : ℕ) : V := single j 1
def col (A : Mat) (j : ℕ) := A (e j)
def build : (ℕ → V) ≃+ Mat := Finsupp.lift V ℝ ℕ

@[simp] theorem column (f : ℕ → V) (j : ℕ) : col (build f) j = f j := by
  simp [col, build, e, Finsupp.lift_apply]

theorem recover (A : Mat) : build (col A) = A := by
  obtain ⟨f, rfl⟩ := build.surjective A
  simp only [show col (build f) = f from funext (column f)]

theorem laws (A B C : Mat) :
    (∀ f, col (build f) = f) ∧ build (col A) = A ∧
    (∀ j, col (A + B) j = col A j + col B j ∧ col (-A) j = -col A j ∧
      col 1 j = e j ∧ col 0 j = 0 ∧ col (A * B) j =
        (col B j).sum (fun k r => r • col A k)) ∧
    (A * B) * C = A * (B * C) ∧ A * (B + C) = A * B + A * C ∧
    (A + B) * C = A * C + B * C ∧ 1 * A = A ∧ A * 1 = A ∧
    ¬ Summable (fun _ : ℕ => (1 : ℝ) * 1) := by
  refine ⟨fun f => funext (column f), recover A, ?_, mul_assoc .., mul_add .., add_mul ..,
    one_mul _, mul_one _, ?_⟩
  · intro j
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    change A (col B j) = _
    exact (congrArg (fun T : Mat => T (col B j)) (recover A)).symm.trans
      (Finsupp.lift_apply V ℝ ℕ (col A) (col B j))
  · intro h
    exact one_ne_zero (show (1 : ℝ) = 0 by simpa using
      (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero))

def E : Mat := build (fun j => Nat.casesOn j 0 e)
def F : Mat := build (fun j => e (j+1))

theorem shifts : E * F = 1 ∧ ∀ X : Mat, X * E ≠ 1 := by
  constructor
  · apply (show Function.Injective col from Function.LeftInverse.injective recover)
    funext j
    change E (col F j) = e j
    rw [F, column]
    exact column _ _
  · intro X h
    have q : X (col E 0) = e 0 := congrArg (fun T : Mat => col T 0) h
    rw [E, column] at q
    change X 0 = e 0 at q
    have bad := congrArg (fun v : V => v 0) q
    simp [e] at bad

theorem drop (x : V) (i : ℕ) : E x i = x (i+1) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single j r =>
    cases j with
    | zero => simp [E, build, Finsupp.lift_apply]
    | succ j => simp [E, build, Finsupp.lift_apply, e, single_apply, eq_comm]

def row (v : ℕ → ℝ) : Mat := build (fun j => single 0 (v j))

theorem allInverses (X : Mat) :
    (E * X = 1 ↔ ∀ i j, col (X - F) j (i+1) = 0) ∧
    (E * X = 1 ↔ ∃ v, X = F + row v) ∧
    Set.Infinite {Y : Mat | E * Y = 1} := by
  have inj : Function.Injective col := Function.LeftInverse.injective recover
  have test (Y : Mat) : E * Y = 1 ↔ ∀ i j, col (Y - F) j (i+1) = 0 := by
    have h : E * Y = 1 ↔ E * (Y - F) = 0 := by rw [mul_sub, shifts.1, sub_eq_zero]
    rw [h]
    constructor
    · intro he i j
      rw [← drop]
      exact congrArg (fun T : Mat => col T j i) he
    · intro he
      apply inj
      funext j
      ext i
      exact (drop (col (Y - F) j) i).trans (he i j)
  have suff (v : ℕ → ℝ) : E * (F + row v) = 1 := by
    apply (test _).mpr
    intro i j
    simp [row]
  refine ⟨test X, ⟨fun h => ?_, ?_⟩, ?_⟩
  · refine ⟨fun j => col (X - F) j 0, ?_⟩
    rw [add_comm, ← sub_eq_iff_eq_add]
    apply inj
    funext j
    rw [row, column]
    ext i
    cases i with
    | zero => simp
    | succ i => simp [(test X).mp h i j]
  · rintro ⟨v, rfl⟩
    exact suff v
  · have hi : Function.Injective (fun r : ℝ => F + row (fun _ => r)) := by
      intro r s h
      have q := congrArg (fun T : Mat => col T 0 0) (add_left_cancel h)
      simpa [row] using q
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨r, rfl⟩
    exact suff _
end Arche.ColumnFinite

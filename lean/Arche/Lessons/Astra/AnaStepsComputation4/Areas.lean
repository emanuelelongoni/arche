import Mathlib
import Arche.Lessons.Triangles.TriangleArea

namespace Arche.Lessons.Astra.AnaStepsComputation4.Areas

open Arche.Lessons.Triangles.TriangleArea Complex
noncomputable section

/-- Identify the plane with ℂ. Only positive radii are used away from the sun. -/
def A (q p : ℂ) : ℝ := q.re * p.im - q.im * p.re

lemma push (q p : ℂ) (c : ℝ) : A q (p + c • q) = A q p := by
  simp [A,Complex.real_smul]
  ring

lemma drift (q p : ℂ) (h : ℝ) : A (q + h • p) p = A q p := by
  simp [A,Complex.real_smul]
  ring

lemma swept (q p : ℂ) (h : ℝ) : area 0 q (q + h • p) = |h| / 2 * |A q p| := by
  have eq : Arche.Lessons.Triangles.Centres.det 0 q (q + h • p) = h * A q p := by
    simp [Arche.Lessons.Triangles.Centres.det, A, Complex.real_smul]
    ring
  rw [area_eq,eq,abs_mul]
  ring

def Mixed (g : ℝ → ℝ) (h : ℝ) (q p : ℕ → ℂ) : Prop :=
  ∀ k, p (k+1) = p k + (h * g ‖q k‖) • q k ∧ q (k+1) = q k + h • p (k+1)

def Euler (g : ℝ → ℝ) (h : ℝ) (q p : ℕ → ℂ) : Prop :=
  ∀ k, p (k+1) = p k + (h * g ‖q k‖) • q k ∧ q (k+1) = q k + h • p k

theorem equal (g : ℝ → ℝ) (h : ℝ) (q p : ℕ → ℂ) (run : Mixed g h q p) (k : ℕ) :
    A (q k) (p k) = A (q 0) (p 0) ∧ area 0 (q k) (q (k+1)) = |h|/2 * |A (q 0) (p 0)| := by
  have inv : A (q k) (p k) = A (q 0) (p 0) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [(run k).2,drift,(run k).1,push,ih]
  exact ⟨inv,by rw [(run k).2,swept,(run k).1,push,inv]⟩

lemma euler_factor (q p : ℂ) (h c : ℝ) :
    A (q + h • p) (p + (h*c) • q) = (1-h^2*c) * A q p := by
  simp [A,Complex.real_smul]
  ring

theorem growth (g : ℝ → ℝ) (h : ℝ) (q p : ℕ → ℂ) (run : Euler g h q p) (k : ℕ)
    (hg : g ‖q k‖ < 0) (hh : h ≠ 0) (ha : A (q k) (p k) ≠ 0) :
    area 0 (q k) (q (k+1)) < area 0 (q (k+1)) (q (k+2)) := by
  have ht : 1 < 1-h^2*g ‖q k‖ := by linarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hh) hg]
  rw [(run (k+1)).2,swept,(run k).2,swept,(run k).1,euler_factor,abs_mul,
    abs_of_pos (zero_lt_one.trans ht)]
  exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (abs_pos.mpr ha) ht)
    (half_pos (abs_pos.mpr hh))

/-- The attracting force g = −1 at step size one gives a noncolliding
Euler orbit with unequal areas already in the first two triangles. -/
theorem example_orbit :
    ∃ q p : ℕ → ℂ, Euler (fun _ => -1) 1 q p ∧ (∀ k, q k ≠ 0) ∧
      area 0 (q 0) (q 1) < area 0 (q 1) (q 2) := by
  let q (k : ℕ) := (1+I)^k
  let p (k : ℕ) := I * q k
  have run : Euler (fun _ => -1) 1 q p := by
    intro k
    simp only [p,q,pow_succ,mul_neg_one,neg_smul,one_smul]
    constructor
    · linear_combination (1+I)^k * I_sq
    · ring
  refine ⟨q,p,run,fun k => pow_ne_zero k ?_,growth _ _ _ _ run 0 (by norm_num)
    one_ne_zero (by simp [A,p,q])⟩
  intro he
  simpa using congrArg Complex.re he

theorem areas :
    (∀ (g : ℝ → ℝ) (h : ℝ) (q p : ℂ),
      let u := p + (h * g ‖q‖) • q
      A (q + h • u) u = A q p) ∧
    (∀ g h q p, Mixed g h q p → ∀ k,
      A (q k) (p k) = A (q 0) (p 0) ∧ area 0 (q k) (q (k+1)) = |h|/2 * |A (q 0) (p 0)|) ∧
    (∀ (q p : ℂ) (h c : ℝ), A (q + h • p) (p + (h*c) • q) = (1-h^2*c) * A q p) ∧
    (∀ g h q p, Euler g h q p → ∀ k, g ‖q k‖ < 0 → h ≠ 0 → A (q k) (p k) ≠ 0 →
      area 0 (q k) (q (k+1)) < area 0 (q (k+1)) (q (k+2))) ∧
    (∃ q p : ℕ → ℂ, Euler (fun _ => -1) 1 q p ∧ (∀ k, q k ≠ 0) ∧
      area 0 (q 0) (q 1) < area 0 (q 1) (q 2)) :=
  ⟨fun _ _ _ _ => (drift _ _ _).trans (push _ _ _),equal,euler_factor,growth,example_orbit⟩

end
end Arche.Lessons.Astra.AnaStepsComputation4.Areas

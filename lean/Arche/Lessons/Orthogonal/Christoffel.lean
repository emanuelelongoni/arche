import Mathlib
import Arche.Lessons.Orthogonal.Recurrence
noncomputable section
open Polynomial MeasureTheory Filter Topology
namespace Arche.Lessons.Orthogonal.Christoffel

open Recurrence
variable (d : Data) (n : ℕ) (y : ℝ)
def K := ∑ i ∈ Finset.range (n+1), (eval y (d.p i) / d.h i) • d.p i
lemma value (x : ℝ) : eval x (K d n y) =
    ∑ i ∈ Finset.range (n+1), eval x (d.p i)*eval y (d.p i)/d.h i := by
  simp only [K, eval_finsetSum, smul_eq_C_mul, eval_mul, eval_C]
  apply Finset.sum_congr rfl
  intros; ring
lemma pos : 0 < eval y (K d n y) := by
  rw [value]
  apply Finset.sum_pos' (fun i _ => div_nonneg (mul_self_nonneg _) (d.pos i).le)
  exact ⟨0, by simp, by rw [d.first, eval_one]; exact div_pos (by norm_num) (d.pos _)⟩
lemma deg : (K d n y).degree ≤ (n : WithBot ℕ) := by
  apply mem_degreeLE.mp
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (mem_degreeLE.mpr (by
    rw [d.p.degree_eq]; exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
def D (x : ℝ) := eval x (d.p (n+1))*eval y (d.p n) - eval x (d.p n)*eval y (d.p (n+1))
lemma telescope (x : ℝ) : D d n y x / d.h n = (x-y)*eval x (K d n y) := by
  rw [value]
  induction n with
  | zero => simp [D, d.second, d.first]; ring
  | succ n ih =>
    have step : D d (n+1) y x = (x-y)*eval x (d.p (n+1))*eval y (d.p (n+1)) +
        d.h (n+1)/d.h n * D d n y x := by
      simp only [D, (d.recurrence n).1, eval_sub, eval_mul, eval_C, eval_X]
      ring
    rw [step, Finset.sum_range_succ, mul_add, ← ih]
    have hn := (d.pos (n+1)).ne'
    field_simp
    ring
/-- ana.orthogonal.christoffel.proof, off the diagonal. -/
theorem off (x : ℝ) (hne : x ≠ y) : eval x (K d n y) = 1/d.h n * (D d n y x / (x-y)) := by
  rw [show 1/d.h n * (D d n y x / (x-y)) = D d n y x/d.h n/(x-y) by ring,
    telescope, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
/-- ana.orthogonal.christoffel.proof, diagonal via the derivative at y. -/
theorem diagonal : eval y (K d n y) = 1/d.h n *
    (eval y (derivative (d.p (n+1)))*eval y (d.p n) -
     eval y (derivative (d.p n))*eval y (d.p (n+1))) := by
  have A := ((((d.p (n+1)).hasDerivAt y).mul_const (eval y (d.p n))).sub
    (((d.p n).hasDerivAt y).mul_const (eval y (d.p (n+1))))).div_const (d.h n)
  have B := ((hasDerivAt_id' y).sub_const y).mul ((K d n y).hasDerivAt y)
  have H := (A.congr_of_eventuallyEq (Eventually.of_forall fun x => (telescope d n y x).symm)).unique B
  simp only [sub_self, zero_mul, one_mul, add_zero] at H
  rw [← H]; ring

lemma sumB (s : Finset ℕ) (g : ℕ → ℝ[X]) (f : ℝ[X]) :
    d.B (∑ i ∈ s, g i) f = ∑ i ∈ s, d.B (g i) f := by
  induction s using Finset.induction_on with
  | empty => simp [Data.B]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, d.add, ih]
/-- ana.orthogonal.christoffel.proof, reproduction. -/
theorem reproduce (f : ℝ[X]) (hf : f.degree ≤ (n : WithBot ℕ)) :
    d.B f (K d n y) = eval y f := by
  refine d.basisInd (P := fun f => d.B f (K d n y) = eval y f) f hf ?_ ?_ ?_ ?_
  · intro i hi
    rw [d.sym, K, sumB, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
    · simp [d.scale, d.diag, (d.pos i).ne']
    intro j _ hj
    simp [d.scale, d.diag, hj]
  · simp [Data.B]
  · intro f g a b; rw [d.add, a, b, eval_add]
  · intro c f a; rw [d.scale, a, smul_eq_C_mul, eval_mul, eval_C]
/-- ana.orthogonal.christoffel.proof, sharp minimum. -/
theorem minimum : IsLeast {z | ∃ f : ℝ[X], f.degree ≤ (n : WithBot ℕ) ∧
    eval y f = 1 ∧ d.B f f = z} (eval y (K d n y))⁻¹ := by
  let k := K d n y
  have hp : 0 < eval y k := pos d n y
  have hk : d.B k k = eval y k := reproduce d n y _ (deg d n y)
  constructor
  · refine ⟨(eval y k)⁻¹ • k, mem_degreeLE.mp (Submodule.smul_mem _ _
      (mem_degreeLE.mpr (deg d n y))), ?_, ?_⟩
    · rw [smul_eq_C_mul, eval_mul, eval_C, inv_mul_cancel₀ hp.ne']
    rw [d.scale, d.sym, d.scale, hk, inv_mul_cancel₀ hp.ne', mul_one]
  · rintro z ⟨f,hf,hy,rfl⟩
    have H : d.B f k = 1 := (reproduce d n y f hf).trans hy
    have cs : 0 ≤ d.B (eval y k • f - k) (eval y k • f - k) :=
      integral_nonneg fun x => mul_self_nonneg _
    rw [d.sub, d.scale, d.sym f, d.sub, d.scale, d.sym k f, H,
      d.sym k, d.sub, d.scale, H, hk] at cs
    change (eval y k)⁻¹ ≤ _
    rw [inv_le_iff_one_le_mul₀ hp]
    apply le_of_mul_le_mul_left _ hp
    nlinarith

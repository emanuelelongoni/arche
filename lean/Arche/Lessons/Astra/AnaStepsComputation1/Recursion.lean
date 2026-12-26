import Mathlib

/-! The characteristic polynomial applied to the shift. A boundary pole can be
split off as a geometric sequence. An interior pole, even if repeated, can
instead be restored by a stable first order solve. -/
namespace Arche.Lessons.Astra.AnaStepsComputation1.Recursion

open Polynomial Finset
noncomputable section

def rho (m : ℕ) (a : ℕ → ℂ) : ℂ[X] := ∑ j ∈ range (m+1), C (a j) * X ^ j

def Root (p : ℂ[X]) : Prop :=
  ∀ w : ℂ, p.eval w = 0 → ‖w‖ ≤ 1 ∧ (‖w‖ = 1 → p.derivative.eval w ≠ 0)

def shift : Module.End ℂ (ℕ → ℂ) where
  toFun x k := x (k+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shift_pow (x : ℕ → ℂ) (j k : ℕ) : (shift ^ j) x k = x (k+j) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (shift ^ j) x (k+1) = _
    rw [ih, show k+1+j = k+(j+1) by omega]

lemma applyRho (m : ℕ) (a x : ℕ → ℂ) (k : ℕ) :
    aeval shift (rho m a) x k = ∑ j ∈ range (m+1), a j * x (k+j) := by
  simp only [rho, map_sum, map_mul, aeval_C, aeval_X_pow, LinearMap.sum_apply,
    Finset.sum_apply, Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply,
    smul_eq_mul, shift_pow]

lemma degreeRho {m : ℕ} {a : ℕ → ℂ} (ha : a m = 1) :
    rho m a ≠ 0 ∧ (rho m a).natDegree ≤ m := by
  have coeff (n : ℕ) : (rho m a).coeff n = if n < m+1 then a n else 0 := by
    simp [rho, finsetSum_coeff, coeff_C_mul_X_pow]
  constructor
  · intro h
    have := coeff m
    simp [h, ha] at this
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro N h
    rw [coeff, if_neg (by omega)]

lemma eigBound {w : ℂ} (hw : ‖w‖ ≤ 1) {y : ℕ → ℂ} (hy : shift y = w • y)
    (k : ℕ) : ‖y k‖ ≤ ‖y 0‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change ‖shift y k‖ ≤ _
    rw [hy, Pi.smul_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans ih

def Estimate (m : ℕ) (p : ℂ[X]) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℕ → ℂ, aeval shift p x = 0 →
    ∀ B : ℝ, 0 ≤ B → (∀ j < m, ‖x j‖ ≤ B) → ∀ k, ‖x k‖ ≤ K * B

lemma interior {q : ℂ[X]} {m : ℕ} (ih : Estimate m q) {w : ℂ} (hw : ‖w‖ < 1) :
    Estimate (m+1) ((X - C w)*q) := by
  obtain ⟨K,hK,h⟩ := ih
  have hd : 0 < 1 - ‖w‖ := by linarith
  let L := 2*K / (1 - ‖w‖)
  have hL : 1 ≤ L := by
    apply (le_div_iff₀ hd).mpr
    linarith [norm_nonneg w]
  refine ⟨L,hL,?_⟩
  intro x hx B hB hi k
  let y := shift x - w • x
  have hy : aeval shift q y = 0 := by
    rw [mul_comm, map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C,
      LinearMap.sub_apply, Module.algebraMap_end_apply] at hx
    exact hx
  have hiy : ∀ j < m, ‖y j‖ ≤ 2 * B := by
    intro j hj
    change ‖x (j+1) - w * x j‖ ≤ _
    apply (norm_sub_le _ _).trans
    rw [norm_mul, two_mul]
    exact add_le_add (hi _ (by omega))
      ((mul_le_of_le_one_left (norm_nonneg _) hw.le).trans (hi _ (by omega)))
  have hb := h y hy _ (by positivity) hiy
  induction k with
  | zero => exact (hi 0 (by omega)).trans (le_mul_of_one_le_left hB hL)
  | succ k hk =>
    have he : x (k+1) = y k + w * x k := (sub_add_cancel _ _).symm
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    apply (add_le_add (hb k) (mul_le_mul_of_nonneg_left hk (norm_nonneg w))).trans
    have heL : L * (1 - ‖w‖) = 2*K := div_mul_cancel₀ _ hd.ne'
    linarith [congrArg (fun z : ℝ => z * B) heL]

lemma boundary {q : ℂ[X]} {m : ℕ} (ih : Estimate m q) (hq : q.natDegree ≤ m)
    {w : ℂ} (hw : ‖w‖ = 1) (hne : q.eval w ≠ 0) :
    Estimate (m+1) ((X - C w)*q) := by
  obtain ⟨K,hK,h⟩ := ih
  let D := ∑ i ∈ range (m+1), ‖q.coeff i‖
  let L := ‖(q.eval w)⁻¹‖ * D
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨K*(1+L)+L, by nlinarith, ?_⟩
  intro x hx B hB hi k
  let y := aeval shift q x
  have hy : shift y = w • y := by
    rw [map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C,
      LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at hx
    exact hx
  have h0 : ‖y 0‖ ≤ D * B := by
    change ‖aeval shift q x 0‖ ≤ D * B
    have hq' : q = rho m q.coeff := q.as_sum_range_C_mul_X_pow' (by omega)
    rw [hq', applyRho]
    unfold D
    rw [Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi'
    rw [norm_mul, zero_add]
    exact mul_le_mul_of_nonneg_left (hi i (mem_range.mp hi')) (norm_nonneg _)
  let z := (q.eval w)⁻¹ • y
  have hz : ∀ n, ‖z n‖ ≤ L * B := by
    intro n
    unfold z L
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((eigBound hw.le hy n).trans h0) (norm_nonneg _)
  have hxz : aeval shift q (x-z) = 0 := by
    unfold z
    rw [map_sub, map_smul, Module.End.aeval_apply_of_mem_apply_eq_smul hy,
      inv_smul_smul₀ hne]
    exact sub_self y
  have hi' : ∀ j < m, ‖(x-z) j‖ ≤ (1+L)*B := by
    intro j hj
    rw [Pi.sub_apply, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hi j (by omega)) (hz j))
  have hb := h (x-z) hxz _ (by positivity) hi' k
  rw [← sub_add_cancel (x k) (z k), add_mul, mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add hb (hz k))

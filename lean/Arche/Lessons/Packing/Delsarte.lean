import Mathlib
namespace Arche.Lessons.Packing.Delsarte
open Finset
open scoped InnerProductSpace
noncomputable section
variable {N : ℕ}

-- Separate the constant term from the finite expansion.
def total (A : Fin N → Fin N → ℝ) := ∑ i, ∑ j, A i j

lemma lower {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (hc : ∀ k, 0 ≤ c k)
    (d : Fin m → ℕ) (e : ∀ k, Fin (d k) → Fin N → ℝ) :
    a*N^2 ≤ total (fun i j => a + ∑ k, c k * ∑ r, e k r i * e k r j) := by
  have pos (k : Fin m) : 0 ≤ ∑ i, ∑ j, c k * ∑ r, e k r i * e k r j := by
    simp_rw [← mul_sum]
    apply mul_nonneg (hc k)
    have swap (i : Fin N) : (∑ j, ∑ r, e k r i * e k r j) =
        ∑ r, ∑ j, e k r i * e k r j := sum_comm
    simp_rw [swap]
    rw [sum_comm]
    apply sum_nonneg
    intro r _
    simp_rw [← mul_sum,← sum_mul]
    exact mul_self_nonneg _
  have swap (i : Fin N) : (∑ j, ∑ k, c k * ∑ r, e k r i * e k r j) =
      ∑ k, ∑ j, c k * ∑ r, e k r i * e k r j := sum_comm
  simp only [total,sum_add_distrib,swap,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sum_comm (f := fun i k => ∑ j, c k * ∑ r, e k r i * e k r j)]
  exact le_add_of_le_of_nonneg (by apply le_of_eq; ring) (sum_nonneg fun k _ => pos k)

lemma diagonal (A : Fin N → Fin N → ℝ) (v : ℝ) (diag : ∀ i, A i i = v)
    (off : ∀ i j, i ≠ j → A i j ≤ 0) : total A ≤ N*v := by
  calc
    total A ≤ ∑ _i : Fin N, v := by
      apply sum_le_sum
      intro i _
      rw [← diag i]
      rw [← add_sum_erase _ (A i) (mem_univ i)]
      exact add_le_of_nonpos_right (sum_nonpos fun j h => off _ _ (mem_erase.mp h).1.symm)
    _ = _ := by simp

/-- geo.packing.delsarte.proof, step 1 for the sum-of-products kernel
representation, with the positive normalizations absorbed into c. -/
theorem kernelBound {m : ℕ} (a : ℝ) (ha : 0 < a) (c : Fin m → ℝ)
    (hc : ∀ k, 0 ≤ c k) (d : Fin m → ℕ) (e : ∀ k, Fin (d k) → Fin N → ℝ)
    (v : ℝ) (hv : 0 ≤ v)
    (diag : ∀ i, a + ∑ k, c k * ∑ r, e k r i * e k r i = v)
    (off : ∀ i j, i ≠ j → a + ∑ k, c k * ∑ r, e k r i * e k r j ≤ 0) :
    (N : ℝ) ≤ v/a := by
  have h := (lower a c hc d e).trans (diagonal _ v diag off)
  rcases Nat.eq_zero_or_pos N with n|n
  · rw [n,Nat.cast_zero]; exact div_nonneg hv ha.le
  apply (le_div_iff₀ ha).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast n)
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma angle (x y : E) (hx : ‖x‖ = 2) (hy : ‖y‖ = 2) (sep : 2 ≤ ‖x-y‖) :
    ⟪(1/2:ℝ) • x,(1/2:ℝ) • y⟫_ℝ ≤ 1/2 := by
  have h := norm_sub_sq_real x y
  rw [hx,hy] at h
  rw [real_inner_smul_left,real_inner_smul_right]
  nlinarith

def f (t : ℝ) := (t+1)*(t+1/2)^2*t^2*(t-1/2)

lemma sign (t : ℝ) (h : -1 ≤ t) (s : t ≤ 1/2) : f t ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)) (by linarith)

-- Normalized Gegenbauer recurrence in dimension eight.
def P (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | k+2 => ((2*(k:ℝ)+8)*t*P t (k+1) - (k+1 : ℝ)*P t k)/(k+7 : ℝ)

/-- geo.packing.delsarte.proof, step 2 polynomial arithmetic. -/
theorem expansion (t : ℝ) :
    f t = 3/320*P t 0 + 3/40*P t 1 + 15/64*P t 2 + 39/80*P t 3 +
      399/640*P t 4 + 9/16*P t 5 + 33/128*P t 6 ∧ f 1 / (3/320) = 240 := by
  constructor
  · norm_num [f,P]
    ring
  · norm_num [f]

lemma rootAngle (x y : E) (hx : ‖x‖^2 = 2) (hy : ‖y‖^2 = 2)
    (ne : x ≠ y) (a : ℤ) (ha : ⟪x,y⟫_ℝ = a) : ⟪x,y⟫_ℝ ≤ 1 := by
  have p := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))
  rw [norm_sub_sq_real,hx,hy,ha] at p
  have l : (a:ℝ) < 2 := by linarith
  have z : a < 2 := by exact_mod_cast l
  rw [ha]
  exact_mod_cast (show a ≤ 1 by omega)
end
end Arche.Lessons.Packing.Delsarte

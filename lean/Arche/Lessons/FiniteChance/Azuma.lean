import Mathlib
import Arche.Lessons.FiniteChance.Hoeffding
import Arche.Lessons.FiniteChance.Martingale
noncomputable section
open Finset Real
namespace Arche.Lessons.FiniteChance.Azuma
open scoped Classical
variable {Ω : Type} [Fintype Ω] (P : Space.Law Ω)

open Martingale Hoeffding

lemma conditional (A : Finset Ω) (D : Ω → ℝ) (s b : ℝ)
    (bounds : ∀ x, |D x| ≤ b) (mean : ∑ x ∈ A, P.w x * D x = 0) :
    ∑ x ∈ A, P.w x * exp (s*D x) ≤ mass P A * exp (s^2*b^2/2) := by
  by_cases hp : 0 < mass P A
  · let Q : Space.Law Ω := {
      w := fun x => if x ∈ A then P.w x / mass P A else 0
      pos := fun x => by split <;> [exact div_nonneg (P.pos x) hp.le; exact le_rfl]
      total := by rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_div]; exact div_self hp.ne' }
    have e (F : Ω → ℝ) : avg Q F = (∑ x ∈ A, P.w x * F x) / mass P A := by
      simp only [avg,Q,ite_mul,zero_mul,div_mul_eq_mul_div,← sum_filter,
        filter_mem_eq_inter,univ_inter,sum_div]
    have h := Hoeffding.one Q D (-b) b (fun x => abs_le.mp (bounds x))
      (by rw [e,mean,zero_div]) s
    rw [e,div_le_iff₀ hp,mul_comm _ (mass P A),show s^2*(b - -b)^2/8 = s^2*b^2/2 by ring] at h
    exact h
  · have zero (x) (hx : x ∈ A) : P.w x = 0 :=
      le_antisymm ((single_le_sum (fun y _ => P.pos y) hx).trans (not_lt.mp hp)) (P.pos x)
    rw [sum_eq_zero (fun x hx => by rw [zero x hx,zero_mul])]
    exact mul_nonneg (sum_nonneg fun x _ => P.pos x) (exp_pos _).le

variable {I : Type*} (H : ℕ → Ω → I) (M : ℕ → Ω → ℝ) (b : ℕ → ℝ) {n : ℕ}

def mg (s : ℝ) (t : ℕ) := avg P fun x => exp (s*(M t x - M 0 x))

lemma step (fair : Fair P H M n)
    (past : ∀ t < n, ∀ x y, H t x = H t y → M t x - M 0 x = M t y - M 0 y)
    (bd : ∀ t < n, ∀ x, |M (t+1) x - M t x| ≤ b t)
    (s : ℝ) (t : ℕ) (ht : t < n) :
    mg P M s (t+1) ≤ exp (s^2*b t^2/2) * mg P M s t := by
  unfold mg avg
  rw [← split_sum H t, ← split_sum H t (fun x => P.w x * exp (s*(M t x - M 0 x))),mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨y,_,rfl⟩ := mem_image.mp hi
  let A := cell H t (H t y)
  let K := exp (s*(M t y - M 0 y))
  have e (x) (hx : x ∈ A) := past t ht x y (mem_filter.mp hx).2
  have h := conditional P A (fun x => M (t+1) x - M t x) s (b t) (bd t ht)
    (gain P H M fair ht _)
  calc
    _ = (∑ x ∈ A, P.w x * exp (s*(M (t+1) x - M t x))) * K := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      unfold K
      rw [mul_assoc, ← exp_add, ← e x hx]
      ring_nf
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_comm (mass P A),mul_assoc]
      congr 1
      rw [mass,sum_mul]
      exact sum_congr rfl fun x hx => by rw [e x hx]

/-- prob.finite.azuma.proof. Iterate the conditional bound and optimize Markov. -/
theorem azuma (fair : Fair P H M n)
    (past : ∀ t < n, ∀ x y, H t x = H t y → M t x - M 0 x = M t y - M 0 y)
    (bd : ∀ t < n, ∀ x, |M (t+1) x - M t x| ≤ b t)
    (c : ℝ) (hc : c = ∑ t ∈ range n, b t^2) (hp : 0 < c) (r : ℝ) (hr : 0 ≤ r) :
    mass P (univ.filter fun x => r ≤ M n x - M 0 x) ≤ exp (-r^2/(2*c)) := by
  let s := r/c
  have it (k : ℕ) (hk : k ≤ n) :
      mg P M s k ≤ exp (s^2*(∑ t ∈ range k, b t^2)/2) := by
    induction k with
    | zero => simp [mg,avg,P.total]
    | succ k ih =>
      refine (step P H M b fair past bd s k hk).trans ?_
      refine (mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le).trans ?_
      rw [← exp_add,sum_range_succ]
      exact le_of_eq (congrArg exp (by ring))
  refine (markov P (fun x => M n x - M 0 x) s r (div_nonneg hr hp.le)).trans ?_
  refine (mul_le_mul_of_nonneg_left (it n le_rfl) (exp_pos _).le).trans ?_
  rw [← exp_add,← hc]
  apply le_of_eq
  congr 1
  unfold s
  field_simp
  ring

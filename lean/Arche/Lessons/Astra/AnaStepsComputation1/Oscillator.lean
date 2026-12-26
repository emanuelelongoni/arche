import Mathlib

namespace Arche.Lessons.Astra.AnaStepsComputation1.Oscillator

open Set
theorem exact_motion {a b : ℝ} (hab : a ≤ b) (q p : ℝ → ℝ)
    (hq : ∀ t ∈ Icc a b, HasDerivWithinAt q (p t) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (-q t) (Icc a b) t) :
    q b ^ 2 + p b ^ 2 = q a ^ 2 + p a ^ 2 := by
  have d (t) (ht : t ∈ Icc a b) : HasDerivWithinAt (fun s => q s^2 + p s^2) 0 (Icc a b) t := by
    convert ((hq t ht).pow 2).add ((hp t ht).pow 2) using 1
    ring
  have e := norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
    d (fun _ _ => le_of_eq norm_zero) b (right_mem_Icc.mpr hab)
  simpa [sub_eq_zero] using e

def Mixed (h : ℝ) (q p : ℕ → ℝ) : Prop :=
  ∀ k, p (k+1) = p k - h*q k ∧ q (k+1) = q k + h*p (k+1)

theorem euler (h q p : ℝ) :
    (q+h*p)^2 + (p-h*q)^2 = (1+h^2)*(q^2+p^2) ∧
    ∀ x y, x = q+h*y → y = p-h*x → x^2+y^2 = (q^2+p^2)/(1+h^2) := by
  refine ⟨by ring,?_⟩
  intro x y hx hy
  rw [eq_div_iff (by positivity)]
  rw [show p = y+h*x by linarith, show q = x-h*y by linarith]
  ring

theorem ellipse (h q p x y : ℝ) (hy : y = p-h*q) (hx : x = q+h*y) :
    x^2+y^2-h*x*y = q^2+p^2-h*q*p := by
  rw [hx,hy]
  ring

lemma sandwich (h q p : ℝ) (hh : 0 < h) :
    (2-h)*(q^2+p^2) ≤ 2*(q^2+p^2-h*q*p) ∧
    2*(q^2+p^2-h*q*p) ≤ (2+h)*(q^2+p^2) := by
  constructor
  · linarith [mul_nonneg hh.le (sq_nonneg (q-p))]
  · linarith [mul_nonneg hh.le (sq_nonneg (q+p))]

theorem bounded {h : ℝ} (hh : 0 < h) (hs : h < 2)
    (q p : ℕ → ℝ) (hm : Mixed h q p) (k : ℕ) :
    (2-h)/(2+h)*(q 0^2+p 0^2) ≤ q k^2+p k^2 ∧
    q k^2+p k^2 ≤ (2+h)/(2-h)*(q 0^2+p 0^2) := by
  have eq : q k^2+p k^2-h*q k*p k = q 0^2+p 0^2-h*q 0*p 0 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ellipse _ _ _ _ _ (hm k).1 (hm k).2).trans ih
  obtain ⟨l,r⟩ := sandwich h (q k) (p k) hh
  rw [eq] at l r
  obtain ⟨a,b⟩ := sandwich h (q 0) (p 0) hh
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (q k^2+p k^2)]
    exact a.trans r
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith),mul_comm (q k^2+p k^2)]
    exact l.trans b

/-- At the double eigenvalue −1 the orbit from (1,0) has a linear factor.
Above the threshold we start on the expanding eigendirection. -/
theorem unbounded {h : ℝ} (hh : 2 ≤ h) :
    ∃ q p : ℕ → ℝ, Mixed h q p ∧ ∀ C : ℝ, ∃ k, C < q k^2 + p k^2 := by
  rcases hh.eq_or_lt with rfl|hs
  · refine ⟨fun n => (-1:ℝ)^n*(1+2*n),fun n => (-1:ℝ)^n*(2*n),?_,?_⟩
    · intro k
      push_cast
      rw [pow_succ]
      constructor <;> ring
    · intro C
      obtain ⟨n,hn⟩ := exists_nat_gt C
      refine ⟨n,?_⟩
      rw [mul_pow,mul_pow,← pow_mul, Nat.mul_comm n 2,pow_mul]
      norm_num
      nlinarith
  · let d := h^2-2
    have hd : 2 < d := by unfold d; nlinarith
    let r := Real.sqrt (d^2-4)
    have hr : r^2 = d^2-4 := Real.sq_sqrt (by nlinarith)
    let t := -(d+r)/2
    have ht : t < -1 := by unfold t; linarith [show 0 ≤ r from Real.sqrt_nonneg _]
    have root : t^2+(h^2-2)*t+1 = 0 := by
      change t^2+d*t+1 = 0
      unfold t
      linear_combination hr / 4
    have hn : h ≠ 0 := by linarith
    refine ⟨fun n => t^n*((1-t)/h),fun n => t^n,?_,?_⟩
    · intro n
      dsimp only
      rw [pow_succ]
      constructor
      · field_simp
        ring
      · field_simp
        linear_combination -t^n * root
    · intro C
      obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (show 1 < t^2 by nlinarith)
      rw [← pow_mul,Nat.mul_comm, pow_mul] at hk
      exact ⟨k,lt_add_of_nonneg_of_lt (sq_nonneg _) hk⟩

/-- The continuous conservation law and the three discrete methods. -/
theorem oscillator :
    (∀ a b : ℝ, a ≤ b → ∀ q p : ℝ → ℝ,
      (∀ t ∈ Icc a b, HasDerivWithinAt q (p t) (Icc a b) t) →
      (∀ t ∈ Icc a b, HasDerivWithinAt p (-q t) (Icc a b) t) →
      q b^2 + p b^2 = q a^2 + p a^2) ∧
    ∀ h : ℝ, 0 < h →
    (∀ q p : ℝ, (q+h*p)^2 + (p-h*q)^2 = (1+h^2)*(q^2+p^2) ∧
      ∀ x y, x = q+h*y → y = p-h*x → x^2+y^2 = (q^2+p^2)/(1+h^2)) ∧
    (∀ q p x y, y = p-h*q → x = q+h*y → x^2+y^2-h*x*y = q^2+p^2-h*q*p) ∧
    (h < 2 → ∀ q p, Mixed h q p → ∀ k : ℕ,
      (2-h)/(2+h)*(q 0^2+p 0^2) ≤ q k^2+p k^2 ∧
      q k^2+p k^2 ≤ (2+h)/(2-h)*(q 0^2+p 0^2)) ∧
    (2 ≤ h → ∃ q p, Mixed h q p ∧ ∀ C : ℝ, ∃ k, C < q k^2 + p k^2) :=
  ⟨fun _ _ => exact_motion,fun h hh => ⟨euler h, ellipse h, bounded hh, unbounded⟩⟩

end Arche.Lessons.Astra.AnaStepsComputation1.Oscillator

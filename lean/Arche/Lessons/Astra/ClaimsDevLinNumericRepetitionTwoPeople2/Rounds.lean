import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople2.Rounds

open Filter Topology

theorem one_round :
    (∀ x y : ℝ, (2*x + 0 = 8 ∧ 0 + 2*y = 10) ↔ x = 4 ∧ y = 5) ∧
    (∀ x y : ℝ, (2*x + 0 = 8 ∧ x + 2*y = 10) ↔ x = 4 ∧ y = 3) ∧
    (∀ x y : ℝ, (2*x + y = 8 ∧ x + 2*y = 10) ↔ x = 2 ∧ y = 4) := by
  refine ⟨?_,?_,?_⟩ <;> intro x y <;> constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

def dominant (a b c d : ℝ) := |b| < |a| ∧ |c| < |d|

/-- Arguments give the two rows in order. With arbitrary right sides
and starts, the simultaneous updates tend to an exact solution. -/
def jacobi (a b c d : ℝ) : Prop :=
  ∀ p r : ℝ, ∃ u v : ℝ, a*u + b*v = p ∧ c*u + d*v = r ∧
    ∀ x y : ℕ → ℝ, (∀ n, x (n+1) = (p - b*y n)/a) →
      (∀ n, y (n+1) = (r - c*x n)/d) →
      Tendsto x atTop (𝓝 u) ∧ Tendsto y atTop (𝓝 v)

lemma two_steps {x : ℕ → ℝ} {u q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1)
    (step : ∀ n, x (n+2) - u = q * (x n - u)) : Tendsto x atTop (𝓝 u) := by
  have sub (j : ℕ) : Tendsto (fun n => x (2*n+j)) atTop (𝓝 u) := by
    have form (n : ℕ) : x (2*n+j) = q^n * (x j-u) + u := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2*(n+1)+j = 2*n+j+2 by omega,pow_succ']
        rw [← sub_add_cancel (x (2*n+j+2)) u,step,ih]
        ring
    simp_rw [form]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (x j-u)).add_const u
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp (sub 0) ε he
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp (sub 1) ε he
  refine ⟨2*(m+k),fun n hn => ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · convert hm (n/2) (by omega) using 3; omega
  · convert hk (n/2) (by omega) using 3; omega

lemma converge (a b c d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0)
    (det : a*d-b*c ≠ 0) (h0 : 0 ≤ b/a * (c/d)) (h1 : b/a * (c/d) < 1) :
    jacobi a b c d := by
  intro p r
  let u := (p*d-b*r)/(a*d-b*c)
  let v := (a*r-c*p)/(a*d-b*c)
  have f : a*u+b*v = p := by unfold u v; field_simp; ring
  have g : c*u+d*v = r := by unfold u v; rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff det]; ring
  refine ⟨u,v,f,g,?_⟩
  intro x y ex ey
  have dx (n) : x (n+1)-u = -(b/a)*(y n-v) := by
    rw [ex,← f]
    field_simp
    ring
  have dy (n) : y (n+1)-v = -(c/d)*(x n-u) := by
    rw [ey,← g]
    field_simp
    ring
  exact ⟨two_steps h0 h1 (by intro n; rw [dx (n+1),dy]; ring),
    two_steps h0 h1 (by intro n; rw [dy (n+1),dx]; ring)⟩

theorem row_test :
    dominant 3 1 2 4 ∧ ¬ dominant 2 2 1 3 ∧ ¬ dominant 1 5 (1/10) 1 ∧
    dominant (-4) 3 1 (-2) ∧
    jacobi 3 1 2 4 ∧ jacobi 2 2 1 3 ∧ jacobi 1 5 (1/10) 1 ∧ jacobi (-4) 3 1 (-2) := by
  refine ⟨by norm_num [dominant],by norm_num [dominant],by norm_num [dominant],
    by norm_num [dominant],?_,?_,?_,?_⟩ <;> apply converge <;> norm_num

end Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople2.Rounds

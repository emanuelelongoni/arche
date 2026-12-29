import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople2.Limit

def asymptoticBound (q b : ℝ) : Prop :=
  ∀ d : ℕ → ℝ, (∀ n, 0 ≤ d n) → (∀ n, d (n+1) ≤ q*d n + 1/1000) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, d n < b/1000 + ε

theorem sharp (q : ℝ) (hq : 0 ≤ q) (hl : q < 1) :
    IsLeast {b | asymptoticBound q b} (1/(1-q)) ∧
    ∃ d : ℕ → ℝ, d 0 = 0 ∧ (∀ n, 0 ≤ d n) ∧ (∀ n, d (n+1) = q*d n + 1/1000) ∧
      Tendsto d atTop (𝓝 (1/(1-q)/1000)) := by
  let L := 1/(1-q)/1000
  have fix : q*L + 1/1000 = L := by
    unfold L
    have := sub_pos.mpr hl
    field_simp
    ring
  let u := fun (x : ℝ) (n : ℕ) => L + q^n*(x-L)
  have init (x : ℝ) : u x 0 = x := by simp [u]
  have step (x : ℝ) (n : ℕ) : u x (n+1) = q*u x n + 1/1000 := by
    unfold u
    rw [pow_succ]
    linarith
  have lim (x : ℝ) : Tendsto (u x) atTop (𝓝 L) := by
    simpa [u] using (tendsto_const_nhds (x := L)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hl).mul_const (x-L))
  have pos (n : ℕ) : 0 ≤ u 0 n := by
    induction n with
    | zero => rw [init]
    | succ n ih => rw [step]; positivity
  refine ⟨⟨?_,?_⟩,u 0,init 0,pos,step 0,lim 0⟩
  · intro d _ hd ε he
    have ub (n : ℕ) : d n ≤ u (d 0) n := by
      induction n with
      | zero => rw [init]
      | succ n ih =>
        rw [step]
        exact (hd n).trans (add_le_add_left (mul_le_mul_of_nonneg_left ih hq) _)
    exact ((lim (d 0)).eventually (gt_mem_nhds (lt_add_of_pos_right L he))).mono
      fun n hn => (ub n).trans_lt hn
  · intro b hb
    change asymptoticBound q b at hb
    by_contra! h
    have lt : 0 < (L-b/1000)/2 := by unfold L; linarith
    have H := hb (u 0) pos (fun n => (step 0 n).le) _ lt
    obtain ⟨n,h₁,h₂⟩ := (H.and ((lim 0).eventually
      (lt_mem_nhds (show b/1000 + (L-b/1000)/2 < L by linarith)))).exists
    exact (not_lt.mpr h₁.le) h₂

theorem limit_of_errors :
    (∀ q : ℝ, 0 ≤ q → q < 1 → ∃ d : ℕ → ℝ, d 0 = 0 ∧ (∀ n, 0 ≤ d n) ∧
      (∀ n, d (n+1) = q*d n + 1/1000) ∧ (∀ n, d n = (1/1000) * ∑ i ∈ Finset.range n, q^i) ∧
      Tendsto d atTop (𝓝 (1/(1-q)/1000))) ∧
    IsLeast {b | asymptoticBound (1/2) b} 2 ∧
    IsLeast {b | asymptoticBound (9/10) b} 10 ∧
    IsLeast {b | asymptoticBound (99/100) b} 100 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q hq hl
    obtain ⟨d,h0,hp,hs,ht⟩ := (sharp q hq hl).2
    refine ⟨d,h0,hp,hs,?_,ht⟩
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hs,ih,Finset.sum_range_succ']
      simp only [pow_succ', ← Finset.mul_sum, pow_zero]
      ring
  · convert (sharp (1/2) (by norm_num) (by norm_num)).1 using 1; norm_num
  · convert (sharp (9/10) (by norm_num) (by norm_num)).1 using 1; norm_num
  · convert (sharp (99/100) (by norm_num) (by norm_num)).1 using 1; norm_num

theorem opposite :
    ∃ x : ℕ → ℝ, x 0 = 0 ∧ (∀ n, x (n+1) = -(1/2)*x n + 1/1000) ∧
      ∀ n, |x n| ≤ 1/1000 := by
  let x : ℕ → ℝ := Nat.rec 0 (fun _ z => -(1/2)*z + 1/1000)
  have step (n : ℕ) : x (n+1) = -(1/2)*x n + 1/1000 := rfl
  refine ⟨x,rfl,step,fun n => ?_⟩
  have B : 0 ≤ x n ∧ x n ≤ 1/1000 := by
    induction n with
    | zero => change (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1/1000; norm_num
    | succ n ih => rw [step]; constructor <;> linarith
  rw [abs_of_nonneg B.1]; exact B.2

end Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople2.Limit

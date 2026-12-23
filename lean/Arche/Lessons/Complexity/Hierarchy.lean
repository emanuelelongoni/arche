import Mathlib

namespace Arche.Lessons.Complexity.Hierarchy

open Filter Topology
-- Inputs on the diagonal are a description number and a padding length.
abbrev Input := ℕ × ℕ
def len (x : Input) := x.1 + 1 + x.2

-- Charge c(T+1) for a sweep at time T.
def sweeps (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | T+1 => sweeps c T + c*(T+1)

lemma quadratic (c T : ℕ) : sweeps c T ≤ c*T^2 := by
  induction T with
  | zero => simp [sweeps]
  | succ T ih => rw [sweeps]; nlinarith [Nat.zero_le (c*T)]

variable (r t : ℕ → ℕ)
lemma room (lower : ∀ n, n ≤ t n)
    (gap : Tendsto (fun n => (r n : ℝ)^2 / t n) atTop (𝓝 0)) (c i : ℕ) :
    ∃ j, c * r (len (i,j)) ^ 2 < t (len (i,j)) := by
  have h := gap.const_mul (c : ℝ)
  rw [mul_zero] at h
  obtain ⟨n,hn,hi⟩ := ((h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).and
    (eventually_ge_atTop (i+1))).exists
  have pos : (0 : ℝ) < t n := by exact_mod_cast (show 0 < t n by specialize lower n; omega)
  change (c : ℝ) * ((r n : ℝ)^2 / t n) < 1 at hn
  rw [← mul_div_assoc,div_lt_iff₀ pos,one_mul] at hn
  refine ⟨n-(i+1),?_⟩
  rw [show len (i,n-(i+1)) = n by unfold len; omega]
  exact_mod_cast hn

-- A trace gives the first stopping time and answer, or divergence.
abbrev Trace := ℕ → Input → Option (ℕ × Bool)
def diagonal (c : ℕ → ℕ) (tr : Trace) (x : Input) : Bool :=
  match tr x.1 x with
  | none => false
  | some (T,b) => if sweeps (c x.1) T < t (len x) then !b else false

/-- logic.complexity.hierarchy.proof. Padded diagonal argument for timed traces. -/
theorem separates (lower : ∀ n, n ≤ t n)
    (gap : Tendsto (fun n => (r n : ℝ)^2 / t n) atTop (𝓝 0))
    (c : ℕ → ℕ) (tr : Trace) (i : ℕ) :
    ¬ ∀ x, ∃ T ≤ r (len x), tr i x = some (T,diagonal t c tr x) := by
  intro agrees
  obtain ⟨j,hj⟩ := room r t lower gap (c i) i
  obtain ⟨T,ht,e⟩ := agrees (i,j)
  have intime := lt_of_le_of_lt ((quadratic (c i) T).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))) hj
  have flip : diagonal t c tr (i,j) = !diagonal t c tr (i,j) := by
    conv => lhs; unfold diagonal; simp only [e,intime,↓reduceIte]
  cases h : diagonal t c tr (i,j) <;> simp [h] at flip

/-- logic.complexity.hierarchy.proof. The exponential clocks have a vanishing ratio. -/
theorem clocks : Tendsto (fun n : ℕ =>
    (((2^n+n+1 : ℕ) : ℝ)^2 / ((8^(n+1) : ℕ) : ℝ))) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => by positivity) (fun n => ?_)
  push_cast
  have le : (n : ℝ)+1 ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2*2^n : ℝ)^2 * 2^n := by gcongr; linarith
    _ = 4 * (8:ℝ)^n := by rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,mul_comm 3 n,pow_mul]; ring
    _ ≤ _ := by rw [pow_succ]; linarith [show (0:ℝ) ≤ 8^n by positivity]


/-- logic.complexity.hierarchy.proof. Every fixed polynomial eventually fits. -/
theorem dominates (C k : ℕ) : ∀ᶠ n : ℕ in atTop, C*(n+1)^k ≤ 2^n+n+1 := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)).const_mul
    (2*(C : ℝ))
  rw [mul_zero] at h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have e := hN (n+1) (by omega)
  change 2*(C:ℝ)*(((n+1 : ℕ):ℝ)^k / 2^(n+1)) < 1 at e
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,pow_succ] at e
  have u : (C:ℝ)*((n+1 : ℕ):ℝ)^k < 2^n := by linarith
  have w : C*(n+1)^k < 2^n := by exact_mod_cast u
  omega

end Arche.Lessons.Complexity.Hierarchy

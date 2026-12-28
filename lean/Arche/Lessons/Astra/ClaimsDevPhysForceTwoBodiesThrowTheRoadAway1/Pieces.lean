import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway1.Pieces
open Filter Finset Real
open scoped Topology

def den (f : ℝ) (n k : ℕ) : ℝ := n - k*f
def part (f : ℝ) (n k : ℕ) := f / den f n k
def total (f : ℝ) (n : ℕ) := ∑ k ∈ range n, part f n k

variable {f : ℝ} {n k : ℕ}

lemma den_pos (hf : 0 < f) (h : f < 1) (hn : 0 < n) (hk : k ≤ n) :
    0 < den f n k := by
  unfold den
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast hk
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_right hkn hf.le).trans_lt
    (mul_lt_of_lt_one_right (by positivity) h))

/-- Distribute the next grid's terms between their two neighbours.
The excess on the common denominator reduces to f²(n-k). -/
lemma increase (hf : 0 < f) (h : f < 1) (hn : 0 < n) :
    total f n < total f (n+1) := by
  let a (k : ℕ) := k / (n:ℝ) * part f (n+1) k
  have step (k : ℕ) (hk : k ∈ range n) :
      part f n k < part f (n+1) k + (a (k+1) - a k) := by
    have lt := mem_range.mp hk
    have x := den_pos hf h hn lt.le
    have y := den_pos hf h (Nat.succ_pos n) (Nat.le_succ_of_le lt.le)
    have z := den_pos hf h (Nat.succ_pos n) (Nat.succ_le_succ lt.le)
    have hn' : (0:ℝ) < n := by positivity
    have lt' : (k:ℝ) < n := by exact_mod_cast lt
    unfold a part
    field_simp
    unfold den
    push_cast
    linarith only [mul_pos hf (sub_pos.mpr lt')]
  have s := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne') step
  rw [sum_add_distrib,sum_range_sub] at s
  have an : a n = part f (n+1) n := by simp [a, hn.ne']
  unfold total
  rw [sum_range_succ]
  simpa [an, show a 0 = 0 by simp [a]] using s

lemma bounds (hf : 0 < f) (h : f < 1) (hn : 0 < n) :
    -log (1-f) - (f/(1-f))/n ≤ total f n ∧ total f n ≤ -log (1-f) := by
  let L (k : ℕ) := -log (den f n k)
  have step (k : ℕ) (hk : k ∈ range n) :
      part f n k ≤ L (k+1) - L k ∧
      L (k+1) - L k ≤ part f n k + (part f n (k+1) - part f n k) := by
    have x := den_pos hf h hn (mem_range.mp hk).le
    have y := den_pos hf h hn (Nat.succ_le_of_lt (mem_range.mp hk))
    have eq : L (k+1) - L k = log (den f n k / den f n (k+1)) := by
      rw [log_div x.ne' y.ne']; unfold L; ring
    rw [eq,add_sub_cancel]
    have d : den f n k - den f n (k+1) = f := by unfold den; push_cast; ring
    have q := div_pos x y
    unfold part
    constructor
    · apply le_trans _ (one_sub_inv_le_log_of_pos q)
      rw [inv_div]
      field_simp
      linarith
    · apply le_trans (log_le_sub_one_of_pos q)
      field_simp
      linarith
  have lower := sum_le_sum (s := range n) (fun k hk => (step k hk).1)
  have upper := sum_le_sum (s := range n) (fun k hk => (step k hk).2)
  rw [sum_range_sub] at lower
  rw [sum_range_sub,sum_add_distrib,sum_range_sub] at upper
  have np : (0:ℝ) < n := by positivity
  have h1 := sub_pos.mpr h
  have l : L n - L 0 = -log (1-f) := by
    have eq : den f n n = (n:ℝ) * (1-f) := by unfold den; ring
    unfold L
    rw [eq,log_mul np.ne' h1.ne']
    simp [den]
  have p : part f n n = (f/(1-f))/n := by
    unfold part den
    rw [show (n:ℝ) - n * f = n * (1-f) by ring]
    field_simp
  have p0 : 0 ≤ part f n 0 := by simp [part, den]; positivity
  rw [l] at lower upper
  rw [p] at upper
  unfold total
  exact ⟨by linarith,lower⟩

lemma limit (hf : 0 < f) (h : f < 1) :
    Tendsto (total f) atTop (𝓝 (-log (1-f))) := by
  have left := (tendsto_const_nhds (x := -log (1-f))).sub
    (tendsto_const_nhds.div_atTop (a := f/(1-f)) tendsto_natCast_atTop_atTop)
  rw [sub_zero] at left
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' left tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun _ hn => (bounds hf h hn).1)
    ((eventually_gt_atTop 0).mono fun _ hn => (bounds hf h hn).2)

def gain (f u : ℝ) (n : ℕ) := u * total f n

lemma increment (u : ℝ) (hf : 0 < f) (h : f < 1) (hn : 0 < n)
    (v : ℕ → ℝ)
    (momentum : ∀ k < n, (1-k*f/n)*v k =
        (1-k*f/n-f/n)*v (k+1) + (f/n)*(v (k+1)-u)) :
    v n - v 0 = gain f u n := by
  rw [← sum_range_sub v, gain, total, mul_sum]
  apply sum_congr rfl
  intro k hk
  have lt := mem_range.mp hk
  have eq := momentum k lt
  have np : (0:ℝ) < n := by positivity
  have dp := den_pos hf h hn lt.le
  field_simp at eq
  unfold part
  field_simp
  unfold den
  linarith

theorem certificate (f u : ℝ) (hf : 0 < f) (h : f < 1) (hu : 0 < u) :
    (∀ n : ℕ, 0 < n →
      gain f u n = u * ∑ k ∈ range n, (f/n)/(1-k*f/n) ∧
      ∀ v : ℕ → ℝ, (∀ k < n, (1-k*f/n)*v k =
        (1-k*f/n-f/n)*v (k+1) + (f/n)*(v (k+1)-u)) →
        v n - v 0 = gain f u n) ∧
    StrictMono (gain f u) ∧
    Tendsto (gain f u) atTop (𝓝 (-u * log (1-f))) ∧
    gain (1/2) u 1 = u/2 ∧ gain (1/2) u 2 = 7*u/12 := by
  refine ⟨fun n hn => ⟨?_,increment u hf h hn⟩,?_,?_,?_,?_⟩
  · unfold gain total
    congr 1
    apply sum_congr rfl
    intro k _
    rw [show (1:ℝ)-k*f/n = den f n k/n by
      unfold den; rw [sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]]
    exact (div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0) _ _).symm
  · apply strictMono_nat_of_lt_succ
    intro n
    apply mul_lt_mul_of_pos_left _ hu
    by_cases hn : n = 0
    · subst n
      simpa [total,part,den] using hf
    exact increase hf h (Nat.pos_of_ne_zero hn)
  · simpa [gain, Function.comp_def] using! (limit hf h).const_mul u
  · norm_num [gain,total,part,den]
    <;> ring
  · norm_num [gain,total,part,den,sum_range_succ]
    <;> ring

end Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway1.Pieces

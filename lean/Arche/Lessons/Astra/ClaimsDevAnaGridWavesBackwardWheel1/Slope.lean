import Mathlib

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Slope
open Real Finset

def N (n : ℕ) := 2*n+1
def h (n : ℕ) : ℝ := 2*π / N n
def w (n r : ℕ) : ℝ := (-2/(N n : ℝ)) *
  ∑ j ∈ range n, ((j:ℝ)+1) * sin (2*π*(((j+1)*r % N n : ℕ):ℝ)/N n)

def kernel (n : ℕ) (x : ℝ) : ℝ :=
  1 + 2 * ∑ j ∈ range n, cos (((j:ℝ)+1)*x)

def wave (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ l ∈ range (N n), f (l*h n) * (kernel n (x-l*h n) / N n)

def target (x : ℝ) := exp (sin x)
theorem target_slope (x : ℝ) : HasDerivAt target (exp (sin x)*cos x) x :=
  (hasDerivAt_sin x).exp

lemma positive (n : ℕ) : (0:ℝ) < N n := by unfold N; positivity

lemma reduce (n k : ℕ) :
    sin (k * h n) = sin (2*π*((k % N n : ℕ):ℝ)/N n) := by
  have eq : (k : ℝ) = ↑(k % N n) + (N n:ℝ) * ↑(k / N n) := by
    exact_mod_cast (Nat.mod_add_div k (N n)).symm
  have := positive n
  conv_rhs => rw [← sin_add_nat_mul_two_pi _ (k / N n)]
  congr 1
  unfold h
  field_simp
  linear_combination eq

lemma arg (n i l k : ℕ) (hl : l < N n) :
    sin ((k:ℝ) * (i * h n - l * h n)) =
      sin (2*π*((k * ((i+N n-l)%N n) % N n : ℕ):ℝ)/N n) := by
  rw [Nat.mul_mod_mod, ← reduce]
  have hn := positive n
  rw [← sin_add_nat_mul_two_pi _ k]
  congr 1
  unfold h
  rw [Nat.cast_mul, Nat.cast_sub (by omega : l ≤ i+N n), Nat.cast_add]
  field_simp
  ring

theorem slope (n : ℕ) (f : ℝ → ℝ) (i : ℕ) :
    HasDerivAt (wave n f) (∑ l ∈ range (N n), f (l*h n)*w n ((i+N n-l)%N n)) (i*h n) := by
  unfold wave
  apply HasDerivAt.fun_sum
  intro l hl
  apply HasDerivAt.const_mul
  have e : w n ((i+N n-l)%N n) = (2 * ∑ j ∈ range n,
      -sin (((j:ℝ)+1)*(i*h n-l*h n)) * (((j:ℝ)+1)*1)) / N n := by
    unfold w
    rw [mul_sum, mul_sum,sum_div]
    apply sum_congr rfl
    intro j _
    have he := arg n i l (j+1) (mem_range.mp hl)
    rw [Nat.cast_add,Nat.cast_one] at he
    rw [he]
    ring
  rw [e]
  unfold kernel
  apply HasDerivAt.div_const
  apply HasDerivAt.const_add
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  exact (((hasDerivAt_id' _).sub_const _).const_mul _).cos

lemma dirichlet (n : ℕ) (x : ℝ) :
    kernel n x * sin (x/2) = sin ((N n:ℝ)*x/2) := by
  induction n with
  | zero => simp [N,kernel]
  | succ n ih =>
    have e : kernel (n+1) x = kernel n x + 2*cos (((n:ℝ)+1)*x) := by
      unfold kernel
      rw [sum_range_succ]
      ring
    have a : (N (n+1):ℝ)*x/2 = ((n:ℝ)+1)*x + x/2 := by unfold N; push_cast; ring
    have b : (N n:ℝ)*x/2 = ((n:ℝ)+1)*x - x/2 := by unfold N; push_cast; ring
    rw [e,add_mul,ih,a,b,sin_add,sin_sub]
    ring

lemma off (n i l : ℕ) (hi : i < N n) (hl : l < N n) (ne : i ≠ l) :
    kernel n (i*h n-l*h n) = 0 := by
  have hn := positive n
  have e : (i*h n-l*h n)/2 = ((i:ℝ)-l)*π/N n := by unfold h; ring
  have z : sin ((i*h n-l*h n)/2) ≠ 0 := by
    rw [e]
    intro h0
    obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp h0
    have hd : (k : ℝ)*N n = (i:ℝ)-l := by
      apply mul_right_cancel₀ pi_pos.ne'
      rw [mul_right_comm, (eq_div_iff hn.ne').mp hk]
    have hd' : (k:ℤ)*N n = (i:ℤ)-l := by exact_mod_cast hd
    rcases lt_trichotomy k 0 with neg|rfl|pos
    · have := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (Int.natCast_nonneg (N n))
      omega
    · simp at hd'; omega
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.natCast_nonneg (N n))
      omega
  apply (mul_eq_zero.mp ((dirichlet n (i*h n-l*h n)).trans ?_)).resolve_right z
  rw [mul_div_assoc,e,mul_div_cancel₀ _ hn.ne',sub_mul,sin_sub,
    sin_nat_mul_pi,sin_nat_mul_pi,zero_mul,mul_zero,sub_zero]

theorem interpolates (n : ℕ) (f : ℝ → ℝ) (i : ℕ) (hi : i < N n) :
    wave n f (i*h n) = f (i*h n) := by
  unfold wave
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · have hz : kernel n 0 = N n := by simp [kernel,N]; ring
    rw [sub_self,hz,div_self (positive n).ne',mul_one]
  · intro l hl hne
    rw [off n i l hi (mem_range.mp hl) (Ne.symm hne),zero_div,mul_zero]

end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Slope

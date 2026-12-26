import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone1.Walk
open Real Filter Topology
noncomputable section

variable {N : ℕ} [NeZero N]

/-- Weight s for staying, weight one for either neighbour. -/
def law (s : ℝ) : ℕ → ZMod N → ℝ
  | 0, j => if j = 0 then 1 else 0
  | t+1, j => (s*law s t j + law s t (j-1) + law s t (j+1)) / (s+2)

def angle (k : ZMod N) : ℝ := 2 * π * k.val / N
def rate (s : ℝ) (k : ZMod N) := (s+2*cos (angle k))/(s+2)
def wave (k j : ZMod N) : ℂ := ZMod.stdAddChar (k*j)

lemma explicit_wave (k j : ZMod N) :
    wave k j = Complex.exp (2 * π * Complex.I * k.val * j.val / N) := by
  have e := ZMod.stdAddChar_coe (N := N) ((k.val:ℤ)*j.val)
  push_cast at e
  simpa [wave,mul_assoc] using e

lemma waves (k j : ZMod N) :
    wave k (j-1) + wave k (j+1) = 2*(cos (angle k) : ℂ) * wave k j := by
  have plus : ZMod.stdAddChar k = Complex.exp ((angle k:ℂ)*Complex.I) := by
    have e := ZMod.stdAddChar_coe (N := N) (k.val : ℤ)
    push_cast at e
    rw [ZMod.natCast_zmod_val] at e
    rw [e,angle]
    push_cast
    congr 1
    ring
  have minus : ZMod.stdAddChar (-k) = Complex.exp (-(angle k:ℂ)*Complex.I) := by
    rw [AddChar.map_neg_eq_inv,plus,neg_mul,Complex.exp_neg]
  unfold wave
  rw [sub_eq_add_neg,mul_add,mul_add,mul_neg,mul_one,AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul,plus,minus,Complex.ofReal_cos,Complex.two_cos]
  ring

theorem formula (s : ℝ) (t : ℕ) (j : ZMod N) :
    (law s t j : ℂ) = 1/(N:ℂ) * ∑ k : ZMod N, (rate s k : ℂ)^t * wave k j := by
  induction t generalizing j with
  | zero =>
    simp only [law,pow_zero,one_mul,wave,AddChar.sum_mulShift j (ZMod.isPrimitive_stdAddChar N),
      ZMod.card]
    split <;> simp [NeZero.ne N]
  | succ t ih =>
    rw [law]
    push_cast
    rw [ih j,ih (j-1),ih (j+1)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    have h := waves k j
    rw [show wave k (j-1) = 2*(cos (angle k) : ℂ) * wave k j - wave k (j+1) by
      exact eq_sub_of_add_eq h, pow_succ]
    generalize (rate s k : ℂ)^t = z
    unfold rate
    push_cast
    ring

lemma nonzero_angle {k : ZMod N} (hk : k ≠ 0) :
    0 < angle k ∧ angle k < 2 * π := by
  have hn : 0 < N := NeZero.pos _
  have hp : 0 < k.val := Nat.pos_of_ne_zero (by simpa using hk)
  unfold angle
  refine ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  exact mul_lt_mul_of_pos_left (by exact_mod_cast k.val_lt) (by positivity)

lemma lazy {k : ZMod N} (hk : k ≠ 0) : |rate 1 k| < 1 := by
  obtain ⟨a,b⟩ := nonzero_angle hk
  have m := (cos_le_one (angle k)).lt_of_ne (fun e =>
    a.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) b).mp e))
  rw [abs_lt,rate]
  constructor <;> linarith [neg_one_le_cos (angle k)]

lemma moving (hn : Odd N) {k : ZMod N} (hk : k ≠ 0) : |rate 0 k| < 1 := by
  obtain ⟨a,b⟩ := nonzero_angle hk
  have sn : sin (angle k) ≠ 0 := by
    intro z
    obtain ⟨i,hi⟩ := sin_eq_zero_iff.mp z
    have l : (0:ℝ) < i := (mul_pos_iff_of_pos_right pi_pos).mp (by linarith)
    have u : (i:ℝ) < 2 := (mul_lt_mul_iff_left₀ pi_pos).mp (by linarith)
    have il : 0 < i := by exact_mod_cast l
    have iu : i < 2 := by exact_mod_cast u
    rw [show i = 1 by omega,Int.cast_one,one_mul,angle] at hi
    have e : (N:ℝ) = 2*k.val := mul_left_cancel₀ pi_pos.ne' (by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne _))] at hi
      linarith)
    have eq : N = 2*k.val := by exact_mod_cast e
    obtain ⟨j,hj⟩ := hn
    omega
  rw [show rate 0 k = cos (angle k) by unfold rate; ring]
  rw [← sq_lt_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
  nlinarith [sin_sq_add_cos_sq (angle k),sq_pos_of_ne_zero sn]

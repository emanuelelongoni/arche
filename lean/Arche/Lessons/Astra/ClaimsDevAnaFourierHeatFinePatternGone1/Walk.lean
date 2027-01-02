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

def Mixes (s : ℝ) (N : ℕ) [NeZero N] :=
  ∀ j : ZMod N, Tendsto (fun t => law s t j) atTop (𝓝 (1 / (N : ℝ)))

lemma mixes (s : ℝ) (h : rate s (0 : ZMod N) = 1)
    (decay : ∀ k : ZMod N, k ≠ 0 → |rate s k| < 1) : Mixes s N := by
  intro j
  have term (k : ZMod N) : Tendsto (fun t : ℕ => (rate s k : ℂ)^t * wave k j)
      atTop (𝓝 (if k = 0 then (1:ℂ) else 0)) := by
    by_cases hk : k = 0
    · subst k
      simp [h,wave,AddChar.map_zero_eq_one]
    · have lim := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (decay k hk)
      have z := (Complex.continuous_ofReal.continuousAt.tendsto.comp lim).mul_const (wave k j)
      simpa [Function.comp_def,hk] using z
  have sum := (tendsto_finsetSum Finset.univ (fun k _ => term k)).const_mul (1/(N:ℂ))
  rw [← Filter.tendsto_ofReal_iff]
  simpa [formula] using sum

lemma slow (hn : 3 ≤ N) (he : Even N) :
    ∃ k : ZMod N, k ≠ 0 ∧ rate 0 k = -1 := by
  obtain ⟨m,hm⟩ := he
  let k := (m : ZMod N)
  have val : k.val = m := ZMod.val_natCast_of_lt (by omega)
  have hp : k ≠ 0 := (ZMod.val_eq_zero k).not.mp (by rw [val]; omega)
  have a : angle k = π := by
    rw [angle,val,div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne _))]
    have hn' : (N:ℝ) = m + (m:ℝ) := by exact_mod_cast hm
    rw [hn']
    ring
  exact ⟨k,hp,by rw [rate,a,cos_pi]; norm_num⟩

/-- The non-fading wave contributes a second 1/N to the return probability
at every even time. Every other wave contributes a nonnegative term there. -/
lemma returns (hn : 3 ≤ N) (he : Even N) (t : ℕ) :
    2/(N:ℝ) ≤ law 0 (t+t) (0 : ZMod N) := by
  have sum : law 0 (t+t) (0 : ZMod N) =
      (1 / (N : ℝ)) * ∑ k : ZMod N, rate 0 k ^ (t+t) := by
    apply Complex.ofReal_injective
    rw [formula]
    simp [wave,AddChar.map_zero_eq_one]
  obtain ⟨k,hk,h⟩ := slow hn he
  have bound : 2 ≤ ∑ j : ZMod N, rate 0 j ^ (t+t) := by
    calc
      (2:ℝ) = ∑ j ∈ ({k,0} : Finset (ZMod N)), rate 0 j ^ (t+t) := by
        rw [Finset.sum_pair hk, h, show rate 0 (0 : ZMod N) = 1 by norm_num [rate,angle]]
        norm_num [← two_mul,pow_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro j _ _
        rw [pow_add]
        exact mul_self_nonneg _)
  rw [sum,show 2 / (N : ℝ) = (1/(N:ℝ))*2 by ring]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

omit [NeZero N] in
lemma recurrence (t : ℕ) (j : ZMod N) :
    law 0 0 j = (if j = 0 then 1 else 0) ∧ law 1 0 j = (if j = 0 then 1 else 0) ∧
    law 1 (t+1) j = (law 1 t j + law 1 t (j-1) + law 1 t (j+1)) / 3 ∧
    law 0 (t+1) j = (law 0 t (j-1) + law 0 t (j+1)) / 2 := by
  norm_num [law]

theorem certificate (N : ℕ) [NeZero N] (hn : 3 ≤ N) :
    (∀ k j : ZMod N, wave k j = Complex.exp (2*π*Complex.I*k.val*j.val/N)) ∧
    (∀ t : ℕ, ∀ j : ZMod N, (law 1 t j : ℂ) =
      1/(N:ℂ) * ∑ k : ZMod N, (((1+2*cos (angle k))/3:ℝ):ℂ)^t * wave k j) ∧
    Mixes 1 N ∧
    (∀ t : ℕ, ∀ j : ZMod N, (law 0 t j : ℂ) =
      1/(N:ℂ) * ∑ k : ZMod N, (cos (angle k):ℂ)^t * wave k j) ∧
    (Mixes 0 N ↔ Odd N) := by
  refine ⟨explicit_wave,?_,mixes _ (by norm_num [rate,angle]) (fun _ hk => lazy hk),?_,?_,?_⟩
  · intro t j
    simpa [rate,show (1:ℝ)+2 = 3 by norm_num] using formula 1 t j
  · intro t j
    simpa [show ∀ k : ZMod N, rate 0 k = cos (angle k) by intro; unfold rate; ring] using
      formula 0 t j
  · intro hm
    by_contra ho
    have hp : 1 / (N:ℝ) < 2 / N := div_lt_div_of_pos_right (by norm_num) (by positivity)
    obtain ⟨t,ht⟩ := eventually_atTop.1 ((hm 0).eventually (gt_mem_nhds hp))
    exact (returns hn (Nat.not_odd_iff_even.mp ho) t).not_gt (ht (t+t) (by omega))
  · exact fun ho => mixes 0 (by norm_num [rate,angle]) (fun _ hk => moving ho hk)

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone1.Walk

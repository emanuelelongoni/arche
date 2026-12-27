import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns2.Angle
open Real Set Filter Topology
noncomputable section

def θ (x : ℝ) := π/2 - arctan (sinh x / cosh x)
def ρ (x : ℝ) := cosh x * √(1 + (sinh x / cosh x)^2)
def speed (p w q l z : ℝ) := cos z ^ 2 / p + (l*w-q)*sin z ^ 2

theorem never_back :
    (∀ p w q l : ℝ, ∀ k : ℤ,
      speed p w q l (k*π) = 1/p ∧ speed p w q l (k*π+π/2) = l*w-q) ∧
    (∀ x, 0 < cosh x ∧ HasDerivAt cosh (sinh x) x ∧ HasDerivAt sinh (cosh x) x ∧
      -(deriv (fun z => 1 * deriv cosh z) x) + 1*cosh x = 0*1*cosh x ∧
      0 < ρ x ∧ deriv cosh x = ρ x * cos (θ x) ∧ cosh x = ρ x * sin (θ x)) ∧
    Continuous θ ∧ θ 0 = π/2 ∧ (∀ x, 0 < x → θ x < π/2) ∧ ¬ MonotoneOn θ (Icc 0 1) := by
  have lt (x : ℝ) (hx : 0 < x) : θ x < π/2 :=
    sub_lt_self _ (arctan_pos.mpr (div_pos (sinh_pos_iff.mpr hx) (cosh_pos x)))
  have e : θ 0 = π/2 := by simp [θ]
  refine ⟨?_, ?_, ?_, e, lt, ?_⟩
  · intro p w q l k
    have h := sin_sq_add_cos_sq (k*π)
    rw [sin_int_mul_pi,zero_pow (by decide : 2 ≠ 0),zero_add] at h
    simp only [speed,cos_add,sin_add,cos_pi_div_two,sin_pi_div_two,sin_int_mul_pi,
      mul_zero,mul_one,sub_zero,zero_add,h]
    simp
  · intro x
    have h := cosh_pos x
    have hr : 0 < √(1 + (sinh x / cosh x)^2) := by positivity
    refine ⟨h,hasDerivAt_cosh x,hasDerivAt_sinh x,?_,mul_pos h hr,?_,?_⟩
    · simp [Real.deriv_cosh,Real.deriv_sinh]
    · rw [Real.deriv_cosh,θ,ρ,cos_pi_div_two_sub,sin_arctan]; field_simp
    · rw [θ,ρ,sin_pi_div_two_sub,cos_arctan]; field_simp
  · unfold θ; fun_prop (disch := intro x; exact (cosh_pos x).ne')
  · intro h
    exact (lt 1 zero_lt_one).not_ge (e ▸ h (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_le_one : π/2 ≤ θ 1)

def levels (a : ℝ) := {z : ℝ | 0 < z ∧ z < a ∧ sin z = 0}

lemma count (a : ℝ) (n : ℕ) (h : (n : ℝ)*π < a) (h' : a ≤ (n+1 : ℝ)*π) :
    (levels a).ncard = n := by
  have e : (Icc 1 n).ncard = (levels a).ncard := by
    apply Set.ncard_congr (fun (k : ℕ) _ => (k : ℝ)*π)
    · intro k hk
      exact ⟨mul_pos (by exact_mod_cast (show 0 < k from hk.1) : (0:ℝ) < k) pi_pos,
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.2) pi_pos.le) h,
        sin_nat_mul_pi k⟩
    · intro i j _ _ he
      exact_mod_cast mul_right_cancel₀ pi_pos.ne' he
    · rintro z ⟨hz,ha,hs⟩
      obtain ⟨k,rfl⟩ := sin_eq_zero_iff.mp hs
      have hk : 0 < k := by exact_mod_cast pos_of_mul_pos_left hz pi_pos.le
      have hk' : k < (n : ℤ)+1 := by
        exact_mod_cast (lt_of_mul_lt_mul_right (ha.trans_le h') pi_pos.le)
      refine ⟨k.toNat,⟨by omega,by omega⟩,?_⟩
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hk.le]
  rw [← e,ncard_Icc_nat]; omega

/-- The two angle facts used by the exercise: spatial crossings are upwards,
and the terminal angle increases continuously from limit zero. -/
structure Shot (a b l : ℝ) (v y F : ℝ → ℝ) : Prop where
  lt : a < b
  start : y a = 0
  finish : y b = F l
  cont : ContinuousOn y (Icc a b)
  zero : ∀ x ∈ Ioo a b, v x = 0 ↔ sin (y x) = 0
  up : ∀ x ∈ Icc a b, sin (y x) = 0 → ∀ z ∈ Icc a b, x < z → y x < y z
  incr : StrictMono F
  continuous : Continuous F
  low : Tendsto F atBot (𝓝 0)

variable {a b l : ℝ} {v y F : ℝ → ℝ}

def zeros (a b : ℝ) (v : ℝ → ℝ) := {x ∈ Ioo a b | v x = 0}
def lower (l : ℝ) (F : ℝ → ℝ) := {x : ℝ | x < l ∧ sin (F x) = 0}

lemma counts (h : Shot a b l v y F) :
    (zeros a b v).ncard = (levels (F l)).ncard ∧
    (lower l F).ncard = (levels (F l)).ncard := by
  constructor
  · have step (x) (hx : x ∈ zeros a b v) := h.up x (Ioo_subset_Icc_self hx.1)
      ((h.zero x hx.1).mp hx.2)
    apply Set.ncard_congr (fun x _ => y x)
    · intro x hx
      refine ⟨?_,?_,(h.zero x hx.1).mp hx.2⟩
      · rw [← h.start]
        exact h.up a (left_mem_Icc.mpr h.lt.le) (by rw [h.start,sin_zero]) x
          (Ioo_subset_Icc_self hx.1) hx.1.1
      · rw [← h.finish]
        exact step x hx b (right_mem_Icc.mpr h.lt.le) hx.1.2
    · intro x z hx hz e
      exact le_antisymm (le_of_not_gt fun t => (step z hz x (Ioo_subset_Icc_self hx.1) t).ne e.symm)
        (le_of_not_gt fun t => (step x hx z (Ioo_subset_Icc_self hz.1) t).ne e)
    · rintro z ⟨hz,hz',hs⟩
      rw [← h.start] at hz
      rw [← h.finish] at hz'
      obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc h.lt.le h.cont (show z ∈ Icc (y a) (y b)
        from ⟨hz.le,hz'.le⟩)
      have hi : x ∈ Ioo a b := ⟨hx.1.lt_of_ne (fun e => hz.ne (congrArg y e)),
        hx.2.lt_of_ne (fun e => hz'.ne (congrArg y e))⟩
      exact ⟨x,⟨hi,(h.zero x hi).mpr hs⟩,rfl⟩
  · apply Set.ncard_congr (fun x _ => F x)
    · intro x hx
      have hp : 0 ≤ F (x-1) := le_of_tendsto h.low
        ((eventually_le_atBot (x-1)).mono fun _ ht => h.incr.monotone ht)
      exact ⟨hp.trans_lt (h.incr (by linarith)),h.incr hx.1,hx.2⟩
    · exact fun _ _ _ _ e => h.incr.injective e
    · rintro z ⟨hz,hz',hs⟩
      obtain ⟨x,hx⟩ := (h.low.eventually (gt_mem_nhds hz)).exists
      have ht := h.incr.lt_iff_lt.mp (lt_trans hx hz')
      obtain ⟨u,_,rfl⟩ := intermediate_value_Icc ht.le h.continuous.continuousOn
        (show z ∈ Icc (F x) (F l) from ⟨le_of_lt hx,hz'.le⟩)
      exact ⟨u,⟨h.incr.lt_iff_lt.mp hz',hs⟩,rfl⟩

theorem what_the_angle_says (h : Shot a b l v y F) :
    (F l = 3.4 * π → (zeros a b v).ncard = 3 ∧ (lower l F).ncard = 3) ∧
    (F l = π → (zeros a b v).ncard = 0 ∧ sin (F l) = 0 ∧ (lower l F).ncard = 0) ∧
    (F l = 1.9 * π → (lower l F).ncard = 1) := by
  rw [(counts h).1,(counts h).2]
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · rw [e,and_self]; apply count <;> norm_num <;> linarith [pi_pos]
  · rw [e,sin_pi, count π 0 (by simp [pi_pos]) (by simp)]; simp
  · rw [e]; apply count <;> norm_num <;> linarith [pi_pos]
end
end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns2.Angle

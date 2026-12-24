import Mathlib
noncomputable section
open Finset ComplexConjugate
namespace Arche.Lessons.FiniteFourier.RandomWalk
open Real Filter Topology
variable {n : ℕ} [NeZero n]

def P (n : ℕ) [NeZero n] : ℕ → ZMod n → ℂ
  | 0, x => if x = 0 then 1 else 0
  | t+1, x => (P n t (x-1) + P n t (x+1))/2

def ft (f : ZMod n → ℂ) (k : ZMod n) := ∑ x, f x * ZMod.stdAddChar (k * -x)
def angle (k : ZMod n) : ℝ := 2 * k.val * (π/n)
def rho (n : ℕ) : ℝ := cos (π/n)

lemma symbol (k : ZMod n) :
    (ZMod.stdAddChar (-k) + ZMod.stdAddChar k)/2 = (cos (angle k) : ℂ) := by
  have a := ZMod.stdAddChar_coe (N := n) (k.val : ℤ)
  have b := ZMod.stdAddChar_coe (N := n) (-(k.val : ℤ))
  simp only [Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val] at a b
  rw [a,b,Complex.ofReal_cos,Complex.cos,angle,add_comm]
  push_cast
  congr 3 <;> ring

lemma transform (t : ℕ) (k : ZMod n) :
    ft (P n t) k = (cos (angle k) : ℂ)^t := by
  induction t with
  | zero => simp [ft,P,ite_mul]
  | succ t ih =>
    have shift (a : ZMod n) : ft (fun x => P n t (x-a)) k =
        ft (P n t) k * ZMod.stdAddChar (k * -a) := by
      unfold ft
      rw [sum_mul]
      refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun x => ?_
      change _ = P n t (x-a) * ZMod.stdAddChar (k * -(x-a)) * _
      rw [mul_assoc,← AddChar.map_add_eq_mul,← mul_add,show -(x-a) + -a = -x by abel]
    have step : ft (P n (t+1)) k =
        (ft (fun x => P n t (x-1)) k + ft (fun x => P n t (x- -1)) k)/2 := by
      simp [ft,P,add_mul,div_eq_mul_inv,sum_mul,sum_add_distrib,mul_right_comm]
    rw [step,shift,shift,← mul_add, mul_div_assoc,ih,pow_succ]
    simp [symbol]

lemma spectral (odd : Odd n) (k : ZMod n) (hk : k ≠ 0) :
    |cos (angle k)| ≤ rho n := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  let a := π/n
  have ap : 0 < a := by unfold a; positivity
  have na : (n : ℝ)*a = π := mul_div_cancel₀ _ (by positivity)
  have pos : 0 < k.val := Nat.pos_of_ne_zero (by simpa using hk)
  have lt := k.val_lt
  have aux (x : ℝ) (lo : a ≤ x) (hi : x ≤ π-a) : |cos x| ≤ cos a := by
    rw [abs_le]
    constructor
    · rw [← cos_pi_sub]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hi
    exact cos_le_cos_of_nonneg_of_le_pi ap.le (by linarith) lo
  change |cos (2*k.val*a)| ≤ cos a
  obtain ⟨m,hm⟩ := odd
  by_cases h : 2*k.val < n
  · have u : 2*(k.val : ℝ)+1 ≤ n := by exact_mod_cast h
    have l : 1 ≤ 2*(k.val : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*k.val)
    apply aux <;> nlinarith
  rw [← cos_two_pi_sub]
  have u : (n : ℝ)+1 ≤ 2*k.val := by exact_mod_cast (by omega : n+1 ≤ 2*k.val)
  have l : 2*(k.val : ℝ)+1 ≤ 2*n := by exact_mod_cast (by omega : 2*k.val+1 ≤ 2*n)
  apply aux <;> nlinarith

omit [NeZero n] in
lemma peak (large : 3 ≤ n) (odd : Odd n) :
    ∃ k : ZMod n, k ≠ 0 ∧ cos (angle k) = -rho n := by
  obtain ⟨m,hm⟩ := odd
  let k : ZMod n := ↑(m+1 : ℕ)
  have v : k.val = m+1 := ZMod.val_natCast_of_lt (by omega)
  refine ⟨k,by intro h; simp [h] at v,?_⟩
  have a : 2*(k.val : ℝ) = n+1 := by exact_mod_cast (by omega : 2*k.val = n+1)
  rw [angle,a,add_mul,one_mul,mul_div_cancel₀ _ (by positivity),add_comm,cos_add_pi,rho]

lemma parseval (f : ZMod n → ℂ) :
    ∑ k, ‖ft f k‖^2 = (n : ℝ) * ∑ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.sq_norm,← Complex.mul_conj,ft,map_sum,map_mul,← AddChar.map_neg_eq_conj]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  have e (y k : ZMod n) :
      f x * ZMod.stdAddChar (k * -x) * (conj (f y) * ZMod.stdAddChar (-(k * -y))) =
        f x * conj (f y) * ZMod.stdAddChar (k * (y-x)) := by
    rw [show k*(y-x) = k * -x + -(k * -y) by ring,AddChar.map_add_eq_mul]
    ring
  simp_rw [e,← mul_sum,fun b => AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar n)]
  simp [ZMod.card,sub_eq_zero,mul_comm]

def g (n t : ℕ) [NeZero n] (x : ZMod n) := P n t x - 1/n
def distance (n t : ℕ) [NeZero n] := ∑ x, ‖g n t x‖

lemma modes (t : ℕ) (k : ZMod n) :
    ft (g n t) k = if k = 0 then 0 else (cos (angle k) : ℂ)^t := by
  have h : ft (g n t) k = ft (P n t) k -
      1/n * ∑ x, ZMod.stdAddChar (x * -k) := by
    simp [ft,g,sub_mul,sum_sub_distrib,mul_sum,mul_comm]
  rw [h,transform,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n)]
  by_cases hk : k = 0
  · simp [hk,angle,ZMod.card]
  simp [hk]

omit [NeZero n] in
lemma rate (large : 3 ≤ n) : 0 ≤ rho n ∧ rho n < 1 := by
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast large
  have h : π/n ≤ π/2 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)
  have a : 0 < π/n := by positivity
  unfold rho
  exact ⟨cos_nonneg_of_mem_Icc ⟨by linarith,h⟩,by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith : π/n ≤ π) a⟩

lemma bounds (large : 3 ≤ n) (odd : Odd n) (t : ℕ) :
    rho n ^ t ≤ distance n t ∧ distance n t ≤ √n * rho n ^ t := by
  have rp := (rate large).1
  have sqbound : ∑ x, ‖g n t x‖^2 ≤ (rho n ^ t)^2 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
    rw [← parseval]
    calc
      _ ≤ ∑ _k : ZMod n, (rho n ^ t)^2 := by
        apply sum_le_sum
        intro k _
        rw [modes]
        split
        · simp; positivity
        next h =>
          rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
          exact pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ (abs_nonneg _) (spectral odd k h) _) _
      _ = _ := by simp [ZMod.card]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : ZMod n => (1 : ℝ))
    (fun x => ‖g n t x‖)
  simp only [one_mul,one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at cs
  have upper := cs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt sqbound)
    (Real.sqrt_nonneg _))
  rw [Real.sqrt_sq (by positivity)] at upper
  refine ⟨?_,upper⟩
  obtain ⟨k,hk,hc⟩ := peak large odd
  have lower : ‖ft (g n t) k‖ ≤ distance n t := by
    refine (norm_sum_le _ _).trans ?_
    simp [distance,AddChar.norm_apply]
  simpa [modes,hk,hc,abs_of_nonneg rp] using lower

/-- ana.finfourier.random-walk.proof -/
theorem walk (large : 3 ≤ n) (odd : Odd n) :
    rho n < 1 ∧ (∀ t, rho n ^ t ≤ distance n t ∧ distance n t ≤ √n * rho n ^ t) ∧
    Tendsto (fun t => distance n t) atTop (𝓝 0) := by
  obtain ⟨lo,hi⟩ := rate large
  refine ⟨hi,bounds large odd,?_⟩
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one lo hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le z
    (show Tendsto (fun t => √n * rho n ^ t) atTop (𝓝 0) by simpa using z.const_mul (√n)) (fun t => (bounds large odd t).1)
    (fun t => (bounds large odd t).2)

/-- ana.finfourier.random-walk.proof, even modulus addendum. -/
theorem parity (even : Even n) :
    (∀ t (x : ZMod n), P n t x ≠ 0 → ZMod.castHom (even_iff_two_dvd.mp even)
      (ZMod 2) x = (t : ZMod 2)) ∧ ¬ Tendsto (fun t => distance n t) atTop (𝓝 0) := by
  let c := ZMod.castHom (even_iff_two_dvd.mp even) (ZMod 2)
  have support (t : ℕ) (x : ZMod n) : P n t x ≠ 0 → c x = (t : ZMod 2) := by
    induction t generalizing x with
    | zero => simp [P]; intro h; simp [h]
    | succ t ih =>
      intro h
      by_cases a : P n t (x-1) = 0
      · have b : P n t (x+1) ≠ 0 := by intro b; simp [P,a,b] at h
        have e := ih _ b
        rw [map_add,map_one] at e
        rw [Nat.cast_succ,← e,add_assoc,show (1 : ZMod 2)+1 = 0 by decide,add_zero]
      have e := ih _ a
      rw [map_sub,map_one] at e
      rw [Nat.cast_succ,← e,sub_add_cancel]
  refine ⟨support,fun lim => ?_⟩
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨t,ht⟩ := (lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/n by positivity))).exists
  obtain ⟨x,hx⟩ : ∃ x : ZMod n, P n t x = 0 := by
    by_contra! h
    have e := (support t 0 (h 0)).trans (support t 1 (h 1)).symm
    simp at e
  have le : ‖g n t x‖ ≤ distance n t := single_le_sum (f := fun y => ‖g n t y‖)
    (fun _ _ => norm_nonneg _) (mem_univ _)
  exact (not_le_of_gt ht) (by simpa [g,hx] using le)


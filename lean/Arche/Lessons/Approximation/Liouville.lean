import Mathlib

open Polynomial Set
open scoped nonZeroDivisors
namespace Arche.Lessons.Approximation.Liouville

def Bound (x : ℝ) (d : ℕ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ p q : ℤ, 1 ≤ q → c / (q : ℝ)^d ≤ |x - p / (q : ℝ)|

/-- nt.approx.liouville.proof, steps 1–3. -/
theorem inequality (f : ℤ[X]) (x : ℝ) (_hd : 1 ≤ f.natDegree)
    (hr : ∀ r : ℚ, aeval r f ≠ 0) (hx : aeval x f = 0) : Bound x f.natDegree := by
  let F := f.map (algebraMap ℤ ℝ)
  have lower (p q : ℤ) (hq : 1 ≤ q) :
      1 ≤ (q : ℝ)^f.natDegree * |F.eval (p / (q : ℝ))| := by
    apply one_le_pow_mul_abs_eval_div (show 0 < q by omega)
    rw [eval_map, ← aeval_def, show (p : ℝ) / q = algebraMap ℚ ℝ ((p : ℚ) / q) by simp,
      aeval_algebraMap_apply]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ℚ ℝ)).mpr (hr _)
  have upper : ∃ K : ℝ, 1 ≤ K ∧ ∀ y : ℝ, |y-x| ≤ 1 → |F.eval y| ≤ K * |y-x| := by
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := x-1) (b := x+1)).exists_bound_of_continuousOn
      F.derivative.continuous.continuousOn
    refine ⟨max 1 M, le_max_left .., fun y hy => ?_⟩
    have hF : F.eval x = 0 := by unfold F; rw [eval_map]; exact hx
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun t => F.eval t) (fun _ _ => F.differentiableAt)
      (fun t ht => by rw [F.deriv]; exact (hM t ht).trans (le_max_right 1 M))
      (convex_Icc (x-1) (x+1)) (show x ∈ Icc (x-1) (x+1) by constructor <;> linarith)
      (show y ∈ Icc (x-1) (x+1) by rw [abs_le] at hy; constructor <;> linarith)
    simpa [Real.norm_eq_abs,hF] using h
  obtain ⟨K,hK,hu⟩ := upper
  have hk : 0 < K := by linarith
  refine ⟨1/K, by positivity, fun p q hq => ?_⟩
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hpow := one_le_pow₀ (n := f.natDegree) hq'
  rw [div_div, abs_sub_comm]
  by_cases h : |(p:ℝ)/q-x| ≤ 1
  · rw [div_le_iff₀ (by positivity)]
    exact (lower p q hq).trans ((mul_le_mul_of_nonneg_left (hu _ h) (by positivity)).trans_eq
      (by ring))
  · exact le_trans (div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hK hpow)
      (by positivity)) (le_of_not_ge h)

private theorem cleared {x : ℝ} (hi : IsIntegral ℚ x)
    (hn : ∀ r : ℚ, (minpoly ℚ x).eval r ≠ 0) : Bound x (minpoly ℚ x).natDegree := by
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec ℤ⁰ (minpoly ℚ x)
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hd := congrArg natDegree he
  rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ), natDegree_smul _ hb'] at hd
  rw [← hd]
  apply inequality
  · rw [hd]; exact minpoly.natDegree_pos hi
  · intro r
    rw [← aeval_map_algebraMap ℚ, he]
    change eval r (b • minpoly ℚ x) ≠ 0
    rw [eval_smul]
    exact smul_ne_zero hb' (hn r)
  · exact IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ x)

/-- nt.approx.liouville.proof, the degree ≥ 2 consequence. -/
theorem algebraicBound {x : ℝ} (hi : IsAlgebraic ℚ x)
    (hd : 2 ≤ (minpoly ℚ x).natDegree) : Bound x (minpoly ℚ x).natDegree := by
  apply cleared hi.isIntegral
  intro r hr
  have h := (minpoly.irreducible hi.isIntegral).dvd_iff.mp
    (dvd_iff_isRoot.mpr (show IsRoot (minpoly ℚ x) r from hr))
  rcases h with hu | ha
  · exact not_isUnit_X_sub_C r hu
  · have hh := natDegree_le_of_dvd ha.dvd (X_sub_C_ne_zero r)
    rw [natDegree_X_sub_C] at hh
    omega

open LiouvilleNumber
private noncomputable def L := ∑' i : ℕ, 1 / (10:ℝ)^(i+1).factorial
private def Q (n : ℕ) : ℤ := 10^n.factorial

private lemma truncation (n : ℕ) :
    ∃ p : ℤ, 0 < L - p / (Q n : ℝ) ∧ L - p / (Q n : ℝ) < 2 / (Q n : ℝ)^(n+1) := by
  obtain ⟨p,hp⟩ := partialSum_eq_rat (m := 10) (by decide) n
  norm_num at hp
  have h0 := partialSum_add_remainder (m := 10) (by norm_num) 0
  change partialSum 10 0 + L = _ at h0
  norm_num [partialSum] at h0
  have hn := partialSum_add_remainder (m := 10) (by norm_num) n
  rw [hp, ← h0] at hn
  refine ⟨(p:ℤ) - 10^(n.factorial-1), ?_⟩
  have he : L - ((↑p - 10^(n.factorial-1) : ℤ) : ℝ) / Q n = remainder 10 n := by
    have hf := n.factorial_pos
    have ht : (10:ℝ)^(n.factorial-1) / 10^n.factorial = 1/10 := by
      rw [div_eq_div_iff (by positivity) (by norm_num), one_mul, ← pow_succ,
        Nat.sub_add_cancel hf]
    unfold Q
    push_cast
    rw [sub_div, ht]
    linarith
  rw [he]
  refine ⟨remainder_pos (by norm_num) _, (remainder_lt' n (by norm_num : (1:ℝ)<10)).trans ?_⟩
  unfold Q
  push_cast
  rw [Nat.factorial_succ, Nat.mul_comm, pow_mul, ← mul_div_assoc]
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

private lemma large (c : ℝ) (d : ℕ) :
    ∃ n ≥ d, 1 ≤ Q n ∧ c < (Q n : ℝ) := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ)<10)
  refine ⟨m+d, by omega, one_le_pow₀ (by decide), ?_⟩
  simp only [Q, Int.cast_pow, Int.cast_ofNat]
  exact hm.trans_le (pow_le_pow_right₀ (by norm_num)
    ((Nat.le_add_right m d).trans (Nat.self_le_factorial _)))

private lemma tooGood (d : ℕ) : ¬ ∃ c : ℝ, 0 < c ∧
    ∀ p q : ℤ, 1 ≤ q → 0 < L - p / (q:ℝ) → c / (q:ℝ)^d ≤ L - p / (q:ℝ) := by
  rintro ⟨c,hc,h⟩
  obtain ⟨n,hn,hq,hbig⟩ := large (2/c) d
  obtain ⟨p,hp,ht⟩ := truncation n
  have hb := h p (Q n) hq hp
  have h1 : (1:ℝ) ≤ Q n := by exact_mod_cast hq
  have h2 := (div_lt_iff₀ hc).mp hbig
  have h3 := (div_lt_div_iff₀ (by positivity) (by positivity)).mp (hb.trans_lt ht)
  have he := pow_le_pow_right₀ h1 (Nat.succ_le_succ hn)
  rw [pow_succ _ d] at he
  change (Q n : ℝ)^d * Q n ≤ (Q n : ℝ)^(n+1) at he
  linarith only [h3,mul_le_mul_of_nonneg_left he hc.le,
    mul_lt_mul_of_pos_right h2 (show (0:ℝ) < (Q n : ℝ)^d by positivity)]


private lemma irrationalL : Irrational L := by
  rintro ⟨r,hr⟩
  have he : L = (r.num : ℝ) / r.den := by rw [← hr, Rat.cast_def]
  have hb : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  refine tooGood 1 ⟨1/r.den, by positivity, fun p q hq hp => ?_⟩
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [he, div_sub_div _ _ hb.ne' hq'.ne'] at hp ⊢
  have hz : (0:ℤ) < r.num*q - r.den*p := by
    exact_mod_cast (div_pos_iff_of_pos_right (mul_pos hb hq')).mp hp
  rw [pow_one, div_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ r.num*q - r.den*p by omega))
    (by positivity)

/-- nt.approx.liouville-number.proof. The summation starts with 1!, omitting 0!. -/
theorem decimal : Transcendental ℤ (∑' i : ℕ, 1 / (10:ℝ)^(i+1).factorial) := by
  intro ha
  have hi : IsIntegral ℚ L :=
    (ha.extendScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)).isIntegral
  have hn : ∀ r : ℚ, (minpoly ℚ L).eval r ≠ 0 := by
    intro r hr
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show IsRoot (minpoly ℚ L) r from hr)
    have hg0 : g ≠ 0 := by
      intro h
      exact minpoly.ne_zero hi (by rw [hg,h,mul_zero])
    have h := minpoly.aeval ℚ L
    rw [hg, map_mul, map_sub, aeval_X, aeval_C] at h
    have hgL := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (irrationalL.ne_rat r))
    have hd := natDegree_le_of_dvd (minpoly.dvd ℚ L hgL) hg0
    rw [hg, natDegree_mul (X_sub_C_ne_zero r) hg0, natDegree_X_sub_C] at hd
    omega
  obtain ⟨c,hc,h⟩ := cleared hi hn
  exact tooGood (minpoly ℚ L).natDegree ⟨c,hc,fun p q hq hp => by
    simpa [abs_of_pos hp] using h p q hq⟩
end Arche.Lessons.Approximation.Liouville



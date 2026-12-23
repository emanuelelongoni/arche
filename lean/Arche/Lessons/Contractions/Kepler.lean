import Mathlib

open Filter Topology Function Set

namespace Arche.Lessons.Contractions.Kepler

open Real

private lemma lip (m e : ℝ) (he : 0 ≤ e) (x y : ℝ) :
    dist (m + e*sin x) (m + e*sin y) ≤ e * dist x y := by
  rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg he]
  apply mul_le_mul_of_nonneg_left _ he
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
      (fun z _ => hasDerivAt_sin z)
    rw [abs_sub_comm,abs_sub_comm x,← (eq_div_iff (sub_ne_zero.mpr h.ne')).mp hc,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one c)
  · simp [h]
  · obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
      (fun z _ => hasDerivAt_sin z)
    rw [← (eq_div_iff (sub_ne_zero.mpr h.ne')).mp hc,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one c)

/-- x.ana.contract.kepler.solution, part (a). -/
theorem kepler (m e : ℝ) (he : 0 ≤ e) (hl : e < 1) : ∃! x, x = m + e*sin x := by
  let T := fun x => m + e*sin x
  have c : ContractingWith ⟨e,he⟩ T := ⟨hl,lipschitzWith_iff_dist_le_mul.mpr (lip m e he)⟩
  exact ⟨_,(show T (c.fixedPoint T) = c.fixedPoint T from c.fixedPoint_isFixedPt).symm,
    fun _ h => c.fixedPoint_unique h.symm⟩

noncomputable def F (x : ℝ) := 1 + 1/2 * sin x

-- Bound sin at a quarter of the complementary angle, then double twice.
private lemma rounded (x y a b l u : ℝ)
    (ha : a ≤ (3.14159265358979323846/2-x)/4)
    (hb : (3.14159265358979323847/2-x)/4 ≤ b)
    (pa : 0 ≤ a) (pb : b ≤ 1) (pl : 0 ≤ l)
    (ll : l ≤ a - b^3/6 - b^5/100) (uu : b - a^3/6 + b^5/100 ≤ u)
    (pu : 0 ≤ 1-2*u^2)
    (lower : y - 0.00005 < 1/2 + (1-2*u^2)^2)
    (upper : 1/2 + (1-2*l^2)^2 < y + 0.00005) :
    |F x - y| < 0.00005 := by
  let t := (π/2-x)/4
  have at' : a ≤ t := by unfold t; linarith [pi_gt_d20]
  have tb : t ≤ b := by unfold t; linarith [pi_lt_d20]
  have pt := pa.trans at'
  have s := sin_bound (show |t| ≤ 1 by rw [abs_of_nonneg pt]; exact tb.trans pb)
  rw [abs_of_nonneg pt,abs_le] at s
  have t3 := pow_le_pow_left₀ pt tb 3
  have a3 := pow_le_pow_left₀ pa at' 3
  have t5 := pow_le_pow_left₀ pt tb 5
  have sl : l ≤ sin t := by linarith
  have su : sin t ≤ u := by linarith
  have cl : 1-2*u^2 ≤ cos (2*t) := by
    rw [cos_two_mul_eq_one_sub]
    linarith [pow_le_pow_left₀ (pl.trans sl) su 2]
  have cu : cos (2*t) ≤ 1-2*l^2 := by
    rw [cos_two_mul_eq_one_sub]
    linarith [pow_le_pow_left₀ pl sl 2]
  have eq : sin x = 2*cos (2*t)^2-1 := by
    rw [← cos_two_mul,show 2*(2*t) = π/2-x by unfold t; ring,cos_pi_div_two_sub]
  unfold F
  rw [eq,abs_lt]
  constructor
  · linarith [pow_le_pow_left₀ pu cl 2]
  · linarith [pow_le_pow_left₀ (pu.trans cl) cu 2]

/-- x.ana.contract.kepler.solution, rounded iterates and part (b). -/
theorem numerical :
    |F 1 - 1.4207| < 0.00005 ∧ |F 1.4207 - 1.4944| < 0.00005 ∧
    |F 1.4944 - 1.4985| < 0.00005 ∧ |F 1.4985 - 1.4987| < 0.00005 ∧
    ∃ p, p = F p ∧ |1.4985-p| < 0.002 ∧ |1.4985-p| < 0.01 := by
  have a : |F 1 - 1.4207| < 0.00005 := by
    apply rounded _ _ 0.14269908 0.14269909 0.142214 0.142216 <;> norm_num
  have b : |F 1.4207 - 1.4944| < 0.00005 := by
    apply rounded _ _ 0.03752408 0.03752409 0.037515 0.037516 <;> norm_num
  have c : |F 1.4944 - 1.4985| < 0.00005 := by
    apply rounded _ _ 0.01909908 0.01909909 0.019097 0.019099 <;> norm_num
  have d : |F 1.4985 - 1.4987| < 0.00005 := by
    apply rounded _ _ 0.01807408 0.01807409 0.018073 0.018074 <;> norm_num
  have res : dist (1.4985 : ℝ) (F 1.4985) < 0.001 := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [(abs_lt.mp d).1,(abs_lt.mp d).2]
  obtain ⟨p,hp,_⟩ := kepler 1 (1/2) (by norm_num) (by norm_num)
  change p = F p at hp
  have h : dist (F 1.4985) (F p) ≤ 1/2 * dist 1.4985 p := lip _ _ (by norm_num) _ _
  rw [← hp] at h
  have bound : dist 1.4985 p ≤ 2 * dist (1.4985 : ℝ) (F 1.4985) := by
    linarith [dist_triangle 1.4985 (F 1.4985) p]
  refine ⟨a,b,c,d,p,hp,?_⟩
  rw [← Real.dist_eq]
  constructor <;> linarith

/-- x.ana.contract.kepler.solution, both parts. -/
theorem solution :
    (∀ m e : ℝ, 0 ≤ e → e < 1 → ∃! x, x = m + e*sin x) ∧
    |F 1 - 1.4207| < 0.00005 ∧ |F 1.4207 - 1.4944| < 0.00005 ∧
    |F 1.4944 - 1.4985| < 0.00005 ∧ |F 1.4985 - 1.4987| < 0.00005 ∧
    ∃ p, p = F p ∧ |1.4985-p| < 0.002 ∧ |1.4985-p| < 0.01 :=
  ⟨kepler,numerical⟩

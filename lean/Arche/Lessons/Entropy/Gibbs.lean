import Mathlib
import Arche.Lessons.FiniteChance.Entropy
import Arche.Lessons.CodesAndInformation.Divergence

noncomputable section
namespace Arche.Lessons.Entropy.Gibbs
open FiniteChance.Space CodesAndInformation.Divergence Finset Real Filter
open scoped Classical Topology
variable {S : Type} [Fintype S] (u : S → ℝ)

def Z (β : ℝ) : ℝ := ∑ x, exp (-β * u x)

/-- The distribution `p_β` with exponential weights. -/
def g (β : ℝ) (x : S) : ℝ := exp (-β * u x) / Z u β

/-- The mean of `u` under `p_β`. -/
def mean (β : ℝ) : ℝ := ∑ x, g u β x * u x

/-- The entropy with the natural logarithm. -/
def ent (p : S → ℝ) : ℝ := ∑ x with 0 < p x, p x * log (1 / p x)

/-- It is `ln 2` times the entropy in bits of a variable with the distribution `p`. -/
lemma entBits (p : Law S) : ent p.w = log 2 * FiniteChance.Entropy.H p id := by
  have m (x) : FiniteChance.Entropy.mass p id x = p.w x := by simp [FiniteChance.Entropy.mass]
  rw [FiniteChance.Entropy.H, E, mul_sum, ent, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have := FiniteChance.Entropy.two.ne'
  split_ifs with h
  · simp only [id, m, FiniteChance.Entropy.info, one_div, log_inv]
    field_simp
  · simp [le_antisymm (not_lt.mp h) (p.pos x)]

variable [Nonempty S]

omit u in
lemma zPos (u : S → ℝ) (β : ℝ) : 0 < Z u β := sum_pos (fun _ _ => exp_pos _) univ_nonempty

lemma gPos (β : ℝ) (x : S) : 0 < g u β x := div_pos (exp_pos _) (zPos u β)

lemma gSum (β : ℝ) : ∑ x, g u β x = 1 := by
  simp only [g, ← sum_div]
  exact div_self (zPos u β).ne'

/-- The derivative of the mean is minus the variance. -/
lemma derivative (β : ℝ) :
    HasDerivAt (mean u) (-∑ x, g u β x * (u x - mean u β) ^ 2) β := by
  have e (x : S) : HasDerivAt (fun b => exp (-b * u x)) (exp (-β * u x) * (-1 * u x)) β :=
    (((hasDerivAt_id β).neg).mul_const (u x)).exp
  have dz : HasDerivAt (Z u) (∑ x, exp (-β * u x) * (-1 * u x)) β :=
    HasDerivAt.fun_sum fun x _ => e x
  have dn : HasDerivAt (fun b => ∑ x, exp (-b * u x) * u x)
      (∑ x, exp (-β * u x) * (-1 * u x) * u x) β :=
    HasDerivAt.fun_sum fun x _ => (e x).mul_const (u x)
  have q := dn.fun_div dz (zPos u β).ne'
  have f : (fun b => (∑ x, exp (-b * u x) * u x) / Z u b) = mean u := by
    funext b
    simp only [mean, g, sum_div]
    exact sum_congr rfl fun x _ => by ring
  rw [f] at q
  convert q using 1
  have z := (zPos u β).ne'
  let A := ∑ x, exp (-β * u x) * u x
  let B := ∑ x, exp (-β * u x) * u x ^ 2
  have a : mean u β = A / Z u β := (congrFun f β).symm
  have b1 : ∑ x, exp (-β * u x) * (-1 * u x) * u x = -B := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by ring
  have b2 : ∑ x, exp (-β * u x) * (-1 * u x) = -A := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by ring
  have v : ∑ x, g u β x * (u x - mean u β) ^ 2 = B / Z u β - mean u β ^ 2 := by
    have s (x) : g u β x * (u x - mean u β) ^ 2 = exp (-β * u x) * u x ^ 2 / Z u β -
        2 * mean u β * (g u β x * u x) + mean u β ^ 2 * g u β x := by unfold g; ring
    simp only [s, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, gSum]
    change B / Z u β - 2 * mean u β * mean u β + _ = _
    ring
  rw [v, b1, b2, a]
  change _ = (-B * Z u β - A * -A) / Z u β ^ 2
  field_simp
  ring

lemma decreasing (hu : ∃ x y, u x ≠ u y) : StrictAnti (mean u) := by
  refine strictAnti_of_deriv_neg fun β => ?_
  rw [(derivative u β).deriv, neg_lt_zero]
  obtain ⟨x, y, xy⟩ := hu
  have : ∃ z, u z ≠ mean u β := by
    by_contra! h
    exact xy ((h x).trans (h y).symm)
  obtain ⟨z, hz⟩ := this
  refine sum_pos' (fun a _ => mul_nonneg (gPos u β a).le (sq_nonneg _)) ⟨z, mem_univ z, ?_⟩
  exact mul_pos (gPos u β z) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))

/-- For `β → ∞` only the places with the least energy keep their weight. -/
lemma cold (m : S) (hm : ∀ x, u m ≤ u x) : Tendsto (mean u) atTop (𝓝 (u m)) := by
  let r (β : ℝ) (x : S) := exp (-β * (u x - u m))
  let k (x : S) : ℝ := if u x = u m then 1 else 0
  have lim (x) : Tendsto (fun β => r β x) atTop (𝓝 (k x)) := by
    by_cases h : u x = u m
    · simp [r, k, h]
    · have p : 0 < u x - u m := sub_pos.mpr ((hm x).lt_of_ne (Ne.symm h))
      simp only [r, k, ite_eq_right h]
      exact tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot).atBot_mul_const p)
  have den := tendsto_finsetSum univ fun x _ => lim x
  have num := tendsto_finsetSum univ fun x _ => (lim x).mul_const (u x - u m)
  have pos : 0 < ∑ x, k x := sum_pos' (fun x _ => by dsimp only [k]; split <;> norm_num)
    ⟨m, mem_univ m, by simp [k]⟩
  have zero : ∑ x, k x * (u x - u m) = 0 := sum_eq_zero fun x _ => by
    by_cases h : u x = u m <;> simp [k, h]
  have t := (num.div den pos.ne').add_const (u m)
  rw [zero, zero_div, zero_add] at t
  refine t.congr fun β => ?_
  have e (x) : exp (-β * u x) = exp (-β * u m) * r β x := by
    rw [← exp_add]; congr 1; ring
  have rp : 0 < ∑ x, r β x := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have gr (x) : g u β x = r β x / ∑ y, r β y := by
    have z : Z u β = exp (-β * u m) * ∑ y, r β y := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => e y
    rw [g, z, e]
    exact mul_div_mul_left _ _ (exp_pos _).ne'
  simp only [Pi.div_apply, mean, gr, mul_sub, sum_sub_distrib, ← sum_mul, div_mul_eq_mul_div, ← sum_div]
  field_simp
  ring

/-- For `β → -∞` the greatest energy wins. -/
lemma hot (m : S) (hm : ∀ x, u x ≤ u m) : Tendsto (mean u) atBot (𝓝 (u m)) := by
  have c := (cold (fun x => -u x) m fun x => neg_le_neg (hm x)).neg.comp tendsto_neg_atBot_atTop
  rw [neg_neg] at c
  refine c.congr fun β => ?_
  simp [mean, g, Z]

/-- prob.entropy.gibbs.proof, step 1. -/
theorem unique (hu : ∃ x y, u x ≠ u y) (U : ℝ) (lo : ⨅ x, u x < U) (hi : U < ⨆ x, u x) :
    ∃! β, mean u β = U := by
  obtain ⟨a, ha⟩ := Finite.exists_min u
  obtain ⟨b, hb⟩ := Finite.exists_max u
  have la : u a < U := (le_ciInf ha).trans_lt lo
  have lb : U < u b := hi.trans_le (ciSup_le hb)
  obtain ⟨s, hs⟩ := ((cold u a ha).eventually_lt_const la).exists
  obtain ⟨t, ht⟩ := ((hot u b hb).eventually_const_lt lb).exists
  have cont : Continuous (mean u) :=
    continuous_iff_continuousAt.mpr fun β => (derivative u β).continuousAt
  obtain ⟨β, h⟩ := mem_range_of_exists_le_of_exists_ge cont ⟨s, hs.le⟩ ⟨t, ht.le⟩
  exact ⟨β, h, fun γ hγ => (decreasing u hu).injective (hγ.trans h.symm)⟩

/-- `ln (1 / p_β(x))` is linear in the energy, so the relative entropy is a difference. -/
lemma difference (β U : ℝ) (p : S → ℝ) (h0 : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (hU : ∑ x, p x * u x = U) :
    D univ p (g u β) = -ent p + (β * U + log (Z u β)) := by
  have e (x) : p x * log (p x / g u β x) =
      -(if 0 < p x then p x * log (1 / p x) else 0) +
        (β * (p x * u x) + log (Z u β) * p x) := by
    rcases (h0 x).eq_or_lt with z|z
    · simp [← z]
    rw [ite_eq_left z, log_div z.ne' (gPos u β x).ne', g,
      log_div (exp_pos _).ne' (zPos u β).ne', log_exp, one_div, log_inv]
    ring
  simp only [D, e, sum_add_distrib, sum_neg_distrib, ← mul_sum, hU, h1, mul_one]
  rw [ent, sum_filter]

/-- prob.entropy.gibbs.proof, step 2. -/
theorem greatest (β U : ℝ) (hβ : mean u β = U) (p : S → ℝ) (h0 : ∀ x, 0 ≤ p x)
    (h1 : ∑ x, p x = 1) (hU : ∑ x, p x * u x = U) :
    ent p ≤ ent (g u β) ∧ (ent p = ent (g u β) ↔ p = g u β) := by
  have d := divergence univ p (g u β) (fun x _ => h0 x) (fun x _ => (gPos u β x).le)
    (fun x _ _ => gPos u β x) h1 (gSum u β).le
  have own := difference u β U (g u β) (fun x => (gPos u β x).le) (gSum u β) hβ
  have self : D univ (g u β) (g u β) = 0 := by
    simp [D, div_self (gPos u β _).ne']
  rw [self] at own
  rw [difference u β U p h0 h1 hU] at d
  refine ⟨by linarith [d.1], fun h => ?_, fun h => by rw [h]⟩
  exact funext fun x => d.2.mp (by linarith) x (mem_univ x)

/-- prob.entropy.gibbs.proof: parts (a) and (b). -/
theorem certify (hu : ∃ x y, u x ≠ u y) (U : ℝ) (lo : ⨅ x, u x < U) (hi : U < ⨆ x, u x) :
    (∃! β, ∑ x, g u β x * u x = U) ∧
    ∀ β, ∑ x, g u β x * u x = U → ∀ p : S → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      ∑ x, p x * u x = U →
      ent p ≤ ent (g u β) ∧ (ent p = ent (g u β) ↔ p = g u β) :=
  ⟨unique u hu U lo hi, fun β => greatest u β U⟩

end Arche.Lessons.Entropy.Gibbs

import Mathlib
import Arche.Lessons.Astra.ProbFamilies3.Bounds
noncomputable section
namespace Arche.Lessons.Astra.ProbFamilies3.Four
open Real Set

-- Each row gives the counts of positive and negative responses, in that order.
def row (k r t : ℝ) := k*t - (k+r)*log (1+exp t)
def best (k r l s a b : ℝ) : Prop :=
  ∀ x y, row k r x + row l s (x+y) ≤ row k r a + row l s (a+b)
def intercept (k r : ℝ) := log (k/r)
def slope (k r l s : ℝ) := log (l*r/(s*k))

lemma score (k r t : ℝ) :
    HasDerivAt (row k r) ((k-r*exp t)/(1+exp t)) t := by
  have hd := ((hasDerivAt_id' t).const_mul k).sub
    ((((hasDerivAt_exp t).const_add 1).log (by positivity)).const_mul (k+r))
  convert hd using 1
  · rfl
  field_simp
  ring

lemma root {k r t : ℝ} (h : ∀ x, row k r x ≤ row k r t) : k = r * exp t := by
  have hh : IsLocalMax (row k r) t := Filter.Eventually.of_forall h
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp
    (hh.hasDerivAt_eq_zero (score k r t))).resolve_right (by positivity))

lemma both {k r l s a b : ℝ} (h : best k r l s a b) :
    k = r*exp a ∧ l = s*exp (a+b) := by
  constructor
  · apply root
    intro x
    have e := h x (a+b-x)
    rw [add_sub_cancel] at e
    exact le_of_add_le_add_right e
  · apply root
    intro y
    have e := h a (y-a)
    rw [add_sub_cancel] at e
    exact le_of_add_le_add_left e

lemma peak {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (x : ℝ) :
    row k r x ≤ row k r (intercept k r) := by
  have hc : Continuous (row k r) := continuous_iff_continuousAt.mpr fun t =>
    (score k r t).continuousAt
  have he : exp (intercept k r) = k/r := exp_log (by positivity)
  rcases lt_trichotomy x (intercept k r) with h|h|h
  · have m : StrictMonoOn (row k r) (Iic (intercept k r)) := by
      apply strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn
      rw [interior_Iic]
      intro t ht
      rw [(score k r t).deriv]
      apply div_pos _ (by positivity)
      have e := exp_lt_exp.mpr (mem_Iio.mp ht)
      rw [he,lt_div_iff₀ hr,mul_comm] at e
      exact sub_pos.mpr e
    exact (m h.le self_mem_Iic h).le
  · rw [h]
  · have m : StrictAntiOn (row k r) (Ici (intercept k r)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
      rw [interior_Ici]
      intro t ht
      rw [(score k r t).deriv]
      apply div_neg_of_neg_of_pos _ (by positivity)
      have e := exp_lt_exp.mpr (mem_Ioi.mp ht)
      rw [he,div_lt_iff₀ hr,mul_comm] at e
      exact sub_neg.mpr e
    exact (m self_mem_Ici h.le h).le

lemma fit {k r l s : ℝ} (hk : 0 < k) (hr : 0 < r) (hl : 0 < l) (hs : 0 < s) (a b : ℝ) :
    best k r l s a b ↔ a = intercept k r ∧ b = slope k r l s := by
  have e : intercept k r + slope k r l s = intercept l s := by
    unfold intercept slope
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  constructor
  · intro h
    obtain ⟨p,q⟩ := both h
    have i : a = intercept k r := by
      rw [intercept,p,mul_div_cancel_left₀ _ hr.ne',log_exp]
    have j : a+b = intercept l s := by
      rw [intercept,q,mul_div_cancel_left₀ _ hs.ne',log_exp]
    exact ⟨i,by linarith⟩
  · rintro ⟨rfl,rfl⟩ x y
    rw [e]
    exact add_le_add (peak hk hr x) (peak hl hs _)

lemma empty {k r l s : ℝ} (h : 0 < k+r) (g : 0 < l+s)
    (hz : k = 0 ∨ r = 0 ∨ l = 0 ∨ s = 0) : ¬ ∃ a b, best k r l s a b := by
  rintro ⟨a,b,hm⟩
  obtain ⟨p,q⟩ := both hm
  rcases hz with h1|h1|h1|h1
  · rw [h1,eq_comm,mul_eq_zero] at p
    have := p.resolve_right (exp_pos _).ne'
    linarith
  · rw [h1,zero_mul] at p
    linarith
  · rw [h1,eq_comm,mul_eq_zero] at q
    have := q.resolve_right (exp_pos _).ne'
    linarith
  · rw [h1,zero_mul] at q
    linarith

-- Multiplying both ill cells by u and both healthy cells by v
-- changes the class proportions while preserving exposure within class.
lemma reweight {k r l s u v : ℝ} (hk : 0 < k) (hr : 0 < r) (hl : 0 < l)
    (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) :
    slope (u*k) (v*r) (u*l) (v*s) = slope k r l s ∧
    intercept (u*k) (v*r) = intercept k r + log (u/v) := by
  unfold slope intercept
  rw [← log_mul (by positivity) (by positivity)]
  constructor <;> congr 1 <;> field_simp

theorem solution :
    (∀ k r l s : ℝ, 0 < k → 0 < r → 0 < l → 0 < s → ∀ a b,
      best k r l s a b ↔ a = log (k/r) ∧ b = log (l*r/(s*k))) ∧
    (∀ k r l s : ℝ, 0 < k+r → 0 < l+s → (k = 0 ∨ r = 0 ∨ l = 0 ∨ s = 0) →
      ¬ ∃ a b, best k r l s a b) ∧
    (∀ u v : ℝ, 0 < u → 0 < v → ∀ a b,
      best (u*40) (v*70) (u*60) (v*30) a b ↔
        a = log (40/70) + log (u/v) ∧ b = log 3.5) ∧
    (∀ a : ℝ, ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ best (u*40) (v*70) (u*60) (v*30) a (log 3.5)) ∧
    (1.25 < log 3.5 ∧ log 3.5 < 1.26) ∧
    slope 40 70 120 30 ≠ slope 40 70 60 30 := by
  have sample (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (a b : ℝ) :
      best (u*40) (v*70) (u*60) (v*30) a b ↔
        a = log (40/70) + log (u/v) ∧ b = log 3.5 := by
    obtain ⟨p,q⟩ := reweight (k := 40) (r := 70) (l := 60) (s := 30)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu hv
    rw [fit (by positivity) (by positivity) (by positivity) (by positivity),p,q]
    rw [slope,show (60:ℝ)*70/(30*40) = 3.5 by norm_num]
    rfl
  refine ⟨fun _ _ _ _ hk hr hl hs => fit hk hr hl hs,
    fun _ _ _ _ h g => empty h g,sample,?_,Bounds.decimal,?_⟩
  · intro a
    refine ⟨exp (a-log (40/70)),1,exp_pos _,one_pos,?_⟩
    rw [sample _ _ (exp_pos _) one_pos,div_one,log_exp]
    exact ⟨by ring,rfl⟩
  · unfold slope
    intro h
    have := congrArg exp h
    rw [exp_log (by positivity),exp_log (by positivity)] at this
    norm_num at this

end Arche.Lessons.Astra.ProbFamilies3.Four


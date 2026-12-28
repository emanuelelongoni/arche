import Mathlib

open Real Set Finset
noncomputable section

namespace Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Strengths

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal entries are immaterial. -/
def count (w : ι → ι → ℕ) (i j : ι) := if i = j then 0 else w i j

def likelihood (w : ι → ι → ℕ) (r : ι → ℝ) :=
  ∏ i, ∏ j, (r i / (r i + r j)) ^ count w i j

def Best (w : ι → ι → ℕ) (r : ι → ℝ) :=
  (∀ i, 0 < r i) ∧ ∀ s : ι → ℝ, (∀ i, 0 < s i) → likelihood w s ≤ likelihood w r

def Bad (w : ι → ι → ℕ) :=
  ∃ G : Set ι, (∀ i ∈ G, ∀ j ∉ G, w j i = 0) ∧ ∃ i ∈ G, ∃ j ∉ G, 0 < w i j

def soft (x : ℝ) := log (1 + exp x)

lemma strict : StrictMono soft :=
  fun _ _ h => log_lt_log (by positivity) (add_lt_add_right (exp_lt_exp.mpr h) _)

lemma soft_bound (x : ℝ) : max 0 x ≤ soft x := by
  refine max_le (log_nonneg (by linarith [exp_pos x])) ?_
  exact (log_exp x).symm.le.trans (log_le_log (exp_pos x) (by linarith))

variable (w : ι → ι → ℕ)

def loss (b : ι → ℝ) :=
  ∑ i, ∑ j, (count w i j : ℝ) * soft (b j - b i)

lemma probability (b : ι → ℝ) :
    likelihood w (fun i => exp (b i)) = exp (-loss w b) := by
  unfold likelihood loss
  rw [← sum_neg_distrib, exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib, exp_sum]
  refine prod_congr rfl fun j _ => ?_
  rw [exp_neg, exp_natCast_mul, soft, exp_log (by positivity), ← inv_pow, exp_sub]
  have hi := exp_pos (b i)
  have hj := exp_pos (b j)
  congr 1
  field_simp

lemma best_iff (b : ι → ℝ) :
    Best w (fun i => exp (b i)) ↔ ∀ c, loss w b ≤ loss w c := by
  constructor
  · intro h c
    simpa only [probability, exp_le_exp, neg_le_neg_iff] using
      h.2 (fun i => exp (c i)) (fun _ => exp_pos _)
  · intro h
    refine ⟨fun _ => exp_pos _, fun s hs => ?_⟩
    have H := h (fun i => log (s i))
    have he : (fun i => exp (log (s i))) = s := funext fun i => exp_log (hs i)
    simpa only [← probability, he] using (exp_le_exp.mpr (neg_le_neg H))

lemma impossible (bad : Bad w) (b : ι → ℝ) : ∃ c, loss w c < loss w b := by
  classical
  obtain ⟨G, no, i, hi, j, hj, hw⟩ := bad
  let c := fun k => b k + if k ∈ G then 1 else 0
  have improve (k l : ι) :
      (count w k l : ℝ) * soft (c l - c k) ≤ (count w k l : ℝ) * soft (b l - b k) := by
    by_cases hk : k ∈ G
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply strict.monotone
      simp only [c, ite_eq_left hk]
      split <;> linarith
    by_cases hl : l ∈ G
    · simp [count,no l hl k hk]
    simp [c, hk, hl]
  refine ⟨c, sum_lt_sum (fun k _ => sum_le_sum (fun l _ => improve k l))
    ⟨i, mem_univ _, sum_lt_sum (fun l _ => improve i l) ⟨j, mem_univ _, ?_⟩⟩⟩
  have hn : i ≠ j := by rintro rfl; contradiction
  apply mul_lt_mul_of_pos_left _ (by simpa [count, hn] using hw)
  apply strict
  simp only [c, ite_eq_left hi, ite_eq_right hj]
  linarith

/-- Only coordinates for games that were actually won enter the calculation. -/
def gaps : (ι → ℝ) →ₗ[ℝ] (ι × ι → ℝ) where
  toFun b ij := if count w ij.1 ij.2 = 0 then 0 else b ij.2 - b ij.1
  map_add' a b := by ext ⟨i,j⟩; simp; split <;> ring
  map_smul' t a := by ext ⟨i,j⟩; simp; split <;> ring

def cost (v : ι × ι → ℝ) :=
  ∑ i, ∑ j, (count w i j : ℝ) * soft (v (i,j))

def gauge (v : ι × ι → ℝ) :=
  ∑ i, ∑ j, (count w i j : ℝ) * max 0 (v (i,j))

lemma cost_gaps (b : ι → ℝ) : cost w (gaps w b) = loss w b := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : count w i j = 0 <;> simp [gaps,h]

lemma gauge_bound (v : ι × ι → ℝ) : gauge w v ≤ cost w v :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (soft_bound _) (Nat.cast_nonneg _)

lemma gauge_scale (v : ι × ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    gauge w (r • v) = r * gauge w v := by
  unfold gauge
  simp_rw [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_left_comm r, mul_max_of_nonneg _ _ hr, mul_zero]
  rfl


lemma gauge_pos (good : ¬ Bad w) (v : LinearMap.range (gaps w)) (hv : v ≠ 0) :
    0 < gauge w v := by
  by_contra! hn
  obtain ⟨b,hb⟩ := v.property
  have monotoneWin (i j : ι) (hij : 0 < w i j) : b j ≤ b i := by
    by_cases h : i = j
    · exact le_of_eq (congrArg b h.symm)
    have hw : 0 < count w i j := by simpa [count, h] using hij
    by_contra! ht
    apply (not_lt_of_ge hn)
    refine sum_pos' (fun k _ => sum_nonneg fun l _ =>
      mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))
      ⟨i, mem_univ _, sum_pos' (fun l _ =>
        mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)) ⟨j, mem_univ _, ?_⟩⟩
    apply mul_pos (by exact_mod_cast hw)
    rw [← hb]
    simp [gaps, hw.ne', ht]
  apply good
  have hv' : gaps w b ≠ 0 := by
    rw [hb]
    exact fun h => hv (Subtype.ext h)
  obtain ⟨⟨i,j⟩,hne⟩ := Function.ne_iff.mp hv'
  have hc : count w i j ≠ 0 := by
    intro h
    simp [gaps,h] at hne
  have hw : 0 < w i j := by
    by_contra! h
    simp [count, Nat.eq_zero_of_le_zero h] at hc
  have hij := (monotoneWin i j hw).lt_of_ne (by
    intro h
    simp [gaps,h] at hne)
  refine ⟨{k | b i ≤ b k}, ?_, i, show b i ≤ b i from le_rfl, j, show ¬ b i ≤ b j from not_le.mpr hij, hw⟩
  intro k hk l hl
  by_contra h
  exact hl (le_trans hk (monotoneWin l k (Nat.pos_of_ne_zero h)))

lemma attains {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f p : E → ℝ) (cf : Continuous f) (cp : Continuous p)
    (hs : ∀ x : E, ∀ t : ℝ, 0 ≤ t → p (t • x) = t * p x)
    (hp : ∀ x, x ≠ 0 → 0 < p x) (hb : ∀ x, p x ≤ f x) :
    ∃ x, ∀ y, f x ≤ f y := by
  let := FiniteDimensional.proper ℝ E
  by_cases hn : (Metric.sphere (0:E) 1).Nonempty
  · obtain ⟨u,hu,hm⟩ := (isCompact_sphere _ _).exists_isMinOn hn cp.continuousOn
    have hu' : ‖u‖ = 1 := by simpa using hu
    have hpos := hp u (by intro h; simp [h] at hu')
    have h0 : 0 ≤ f 0 := by
      have hh := hs 0 0 le_rfl
      simpa using (show 0 ≤ p 0 by simp at hh; exact hh.ge).trans (hb 0)
    have hmem : (0:E) ∈ Metric.closedBall 0 (f 0 / p u) :=
      Metric.mem_closedBall_self (div_nonneg h0 hpos.le)
    obtain ⟨x,_,hx⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_,hmem⟩ cf.continuousOn
    refine ⟨x, fun y => ?_⟩
    by_cases h : f 0 ≤ f y
    · exact (hx hmem).trans h
    apply hx
    have hy : y ≠ 0 := by rintro rfl; exact h le_rfl
    have hy' := norm_pos_iff.mpr hy
    have hunit : ‖y‖⁻¹ • y ∈ Metric.sphere (0:E) 1 := by
      simp [norm_smul,hy'.ne']
    have hv : p u ≤ p (‖y‖⁻¹ • y) := hm hunit
    rw [hs _ _ (by positivity), inv_mul_eq_div, le_div_iff₀ hy'] at hv
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hpos, mul_comm]
    exact hv.trans ((hb y).trans (le_of_not_ge h))
  · refine ⟨0, fun y => ?_⟩
    by_cases h : y = 0
    · rw [h]
    exact False.elim (hn ⟨‖y‖⁻¹ • y, by simp [norm_smul, h]⟩)

lemma attains_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Submodule ℝ E) (f p : E → ℝ) (cf : Continuous f) (cp : Continuous p)
    (hs : ∀ x : E, ∀ t : ℝ, 0 ≤ t → p (t • x) = t * p x)
    (hp : ∀ x : S, x ≠ 0 → 0 < p x) (hb : ∀ x, p x ≤ f x) :
    ∃ x : S, ∀ y : S, f x ≤ f y := by
  apply attains (fun v : S => f v) (fun v => p v) (cf.comp continuous_subtypeVal)
    (cp.comp continuous_subtypeVal) _ hp (fun v => hb v)
  intro x t ht
  exact hs x t ht

theorem zermelo : (∃ r, Best w r) ↔ ¬ Bad w := by
  constructor
  · rintro ⟨r,h⟩ bad
    let b := fun i => log (r i)
    have he : (fun i => exp (b i)) = r := funext fun i => exp_log (h.1 i)
    obtain ⟨c,hc⟩ := impossible w bad b
    exact hc.not_ge ((best_iff w b).mp (by rwa [he]) c)
  · intro good
    have cs : Continuous soft := by unfold soft; fun_prop (disch := intros; positivity)
    obtain ⟨v,hv⟩ := attains_on (LinearMap.range (gaps w)) (cost w) (gauge w)
      (by unfold cost; fun_prop) (by unfold gauge; fun_prop)
      (fun v _ ht => gauge_scale w v ht) (gauge_pos w good) (gauge_bound w)
    obtain ⟨b,hb⟩ := v.property
    refine ⟨fun i => exp (b i), (best_iff w b).mpr fun c => ?_⟩
    rw [← cost_gaps, ← cost_gaps, hb]
    exact hv ⟨_,c,rfl⟩


def move (r : ι → ℝ) (i : ι) (x : ℝ) (k : ι) :=
  log (r k) + if k = i then x else 0

def part (r : ι → ℝ) (k j : ι) :=
  (count w k j : ℝ) * (r j / (r k + r j))

omit [Fintype ι] in
lemma deriv_term {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i k j : ι) :
    HasDerivAt (fun x => (count w k j : ℝ) * soft (move r i x j - move r i x k))
      ((if j = i then part w r k j else 0) - (if k = i then part w r k j else 0)) 0 := by
  have hd (l : ι) : HasDerivAt (fun x => move r i x l) (if l = i then 1 else 0) 0 := by
    unfold move
    by_cases h : l = i
    · simp only [ite_eq_left h]
      exact (hasDerivAt_id' (0:ℝ)).const_add _
    simp only [ite_eq_right h]
    exact hasDerivAt_const _ _
  unfold soft
  have h := ((((hd j).sub (hd k)).exp).const_add 1).log (by dsimp; positivity)
  convert h.const_mul (count w k j : ℝ) using 1
  simp only [Pi.sub_apply, move, ite_self, add_zero, exp_sub, exp_log (hr _), part]
  have hk := hr k
  have hj := hr j
  split_ifs <;> field_simp <;> ring

lemma expected {r : ι → ℝ} (h : Best w r) (i : ι) :
    (∑ j, ((count w i j : ℝ) + count w j i) * (r i / (r i + r j))) =
    ∑ j, (count w i j : ℝ) := by
  have he : (fun k => exp (move r i 0 k)) = r := by
    ext k
    simp [move, exp_log (h.1 _)]
  have hm : IsLocalMin (fun x => loss w (move r i x)) 0 := by
    have H := (best_iff w (move r i 0)).mp (by rwa [he])
    exact Filter.Eventually.of_forall fun x => H (move r i x)
  have hd : HasDerivAt (fun x => loss w (move r i x))
      (∑ k, ∑ j, ((if j = i then part w r k j else 0) -
        (if k = i then part w r k j else 0))) 0 :=
    HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun j _ => deriv_term w h.1 i k j
  have H := hm.hasDerivAt_eq_zero hd
  simp_rw [sum_sub_distrib] at H
  rw [sum_comm (f := fun k j => if k = i then part w r k j else 0)] at H
  simp only [sum_ite_eq', Finset.mem_univ, ite_true, ← sum_sub_distrib] at H
  rw [← sub_eq_zero, ← sum_sub_distrib, ← H]
  refine sum_congr rfl fun j _ => ?_
  unfold part
  rw [add_comm (r j) (r i)]
  have hi := h.1 i
  have hj := h.1 j
  field_simp
  ring

def wins (i : ι) := ∑ j, count w i j

lemma balanced {g : ℕ} (hg : ∀ i j, i ≠ j → w i j + w j i = g)
    {r : ι → ℝ} (h : Best w r) (i : ι) :
    (∑ j, (g:ℝ) * (r i / (r i + r j))) = (wins w i : ℝ) + g/2 := by
  unfold wins
  rw [Nat.cast_sum, ← expected w h i]
  have ha : (g:ℝ)/2 = ∑ j : ι, if j = i then (g:ℝ)/2 else 0 := by simp
  rw [ha, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : j = i
  · subst j
    simp only [count, ite_true, Nat.cast_zero, zero_add, zero_mul]
    have hi := h.1 i
    field_simp
    ring
  simp only [count, ite_eq_right hij, ite_eq_right (Ne.symm hij), add_zero,
    ← Nat.cast_add, hg i j (Ne.symm hij)]

theorem order_by_wins {g : ℕ} (hg : 1 ≤ g) (hall : ∀ i j, i ≠ j → w i j + w j i = g)
    {r : ι → ℝ} (h : Best w r) (i k : ι) :
    r i > r k ↔ wins w i > wins w k := by
  let total (a : ℝ) := ∑ j, (g:ℝ) * (a / (a + r j))
  have hs : StrictMonoOn total (Ioi 0) := by
    intro a ha b hb hab
    have hh (j : ι) : (g:ℝ) * (a / (a + r j)) < (g:ℝ) * (b / (b + r j)) := by
      have hj := h.1 j
      change 0 < a at ha
      change 0 < b at hb
      apply mul_lt_mul_of_pos_left _ (by exact_mod_cast (show 0 < g from hg))
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact sum_lt_sum (fun j _ => (hh j).le) ⟨i,mem_univ _,hh i⟩
  have hh : total (r k) < total (r i) ↔ r k < r i :=
    hs.lt_iff_lt (h.1 k) (h.1 i)
  unfold total at hh
  rw [balanced w hall h, balanced w hall h, add_lt_add_iff_right, Nat.cast_lt] at hh
  exact hh.symm

end Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Strengths

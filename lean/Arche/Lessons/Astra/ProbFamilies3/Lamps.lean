import Mathlib

open Real Set Filter Topology
namespace Arche.Lessons.Astra.ProbFamilies3.Lamps
noncomputable section

variable {n d : ℕ} {c : ℝ} {t : Fin d → ℝ}

def W (n : ℕ) (c : ℝ) (t : Fin d → ℝ) := (∑ i, t i) + ((n-d : ℕ) : ℝ) * c

def likelihood (n : ℕ) (c : ℝ) (t : Fin d → ℝ) (r : ℝ) :=
  (∏ i, r * exp (-r * t i)) * ∏ _ : Fin (n-d), exp (-r * c)

def score (n : ℕ) (c : ℝ) (t : Fin d → ℝ) (r : ℝ) :=
  (d : ℝ) * log r - r * W n c t

theorem product (n : ℕ) (c : ℝ) (t : Fin d → ℝ) (r : ℝ) :
    likelihood n c t r = r^d * exp (-r * W n c t) := by
  rw [likelihood, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum, ← Real.exp_sum, mul_assoc, ← exp_add]
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, W]
  congr 2
  ring

theorem exponential (n : ℕ) (c : ℝ) (t : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    likelihood n c t r = exp (score n c t r) := by
  rw [product, score, sub_eq_add_neg, exp_add, Real.exp_natCast_mul, exp_log hr, neg_mul]

theorem averages (hn : 0 < n) (hd : d ≤ n) (ht : ∀ i, t i < c) :
    (0 < d → (∑ i, t i) / (d : ℝ) ≤ c) ∧ W n c t / (n : ℝ) ≤ c := by
  have he : (∑ i, t i) ≤ (d : ℝ) * c := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (ht i).le)
  constructor
  · intro hp
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact he
  · rw [div_le_iff₀ (by positivity), W, Nat.cast_sub hd]
    linarith

theorem concave (n : ℕ) (c : ℝ) (t : Fin d → ℝ) (hd : 0 < d) :
    StrictConcaveOn ℝ (Ioi 0) (score n c t) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hi := mul_lt_mul_of_pos_left (strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab)
    (show (0 : ℝ) < d by positivity)
  simp only [score, smul_eq_mul] at hi ⊢
  linarith

theorem derivative (n : ℕ) (c : ℝ) (t : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (score n c t) ((d:ℝ) / r - W n c t) r := by
  simpa [score, div_eq_mul_inv] using!
    (((Real.hasDerivAt_log hr.ne').const_mul (d : ℝ)).sub
      ((hasDerivAt_id' r).mul_const (W n c t)))

private theorem strictMax {f : ℝ → ℝ} (h : StrictConcaveOn ℝ (Ioi 0) f)
    {r s : ℝ} (hr : 0 < r) (h0 : HasDerivAt f 0 r) (hs : 0 < s) (hne : s ≠ r) :
    f s < f r := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hslope := h.lt_slope_of_hasDerivAt hs hr hlt h0
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hslope
    linarith
  · have hslope := h.slope_lt_of_hasDerivAt hr hs hgt h0
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hslope
    linarith

theorem optimum (n : ℕ) (hc : 0 < c) (hd : 0 < d) (ht : ∀ i, 0 < t i) :
    let r := (d:ℝ) / W n c t
    0 < W n c t ∧ 0 < r ∧ HasDerivAt (score n c t) 0 r ∧
    (∀ s : ℝ, 0 < s → s ≠ r → likelihood n c t s < likelihood n c t r) ∧
    1 / r = W n c t / (d:ℝ) := by
  let r := (d:ℝ) / W n c t
  have hw : 0 < W n c t := add_pos_of_pos_of_nonneg
    (Finset.sum_pos (fun i _ => ht i) ⟨⟨0,hd⟩, Finset.mem_univ _⟩) (by positivity)
  have hr : 0 < r := by unfold r; positivity
  have h0 := derivative n c t hr
  rw [show (d:ℝ) / r - W n c t = 0 by unfold r; field_simp; ring] at h0
  refine ⟨hw, hr, h0, ?_, by rw [one_div, inv_div]⟩
  intro s hs hne
  change s ≠ r at hne
  rw [exponential _ _ _ hs, exponential _ _ _ hr, exp_lt_exp]
  have h := concave n c t hd
  exact strictMax h hr h0 hs hne

theorem noFailure (hn : 0 < n) (hc : 0 < c) (u : Fin 0 → ℝ) :
    (∀ r, likelihood n c u r = exp (-r * ((n:ℝ) * c))) ∧
    StrictAnti (likelihood n c u) ∧
    Tendsto (likelihood n c u) (𝓝[>] 0) (𝓝 1) ∧
    IsLUB (likelihood n c u '' Ioi 0) 1 ∧
    (∀ r : ℝ, 0 < r → likelihood n c u r < 1) ∧
    (¬ ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → likelihood n c u s ≤ likelihood n c u r) ∧
    Tendsto (fun r : ℝ => 1/r) (𝓝[>] 0) atTop := by
  have eq (r) : likelihood n c u r = exp (-r * ((n:ℝ) * c)) := by simp [product, W]
  have ant : StrictAnti (likelihood n c u) := by
    intro x y h
    rw [eq, eq, exp_lt_exp]
    exact mul_lt_mul_of_pos_right (neg_lt_neg h) (by positivity)
  have lim : Tendsto (likelihood n c u) (𝓝[>] 0) (𝓝 1) := by
    have H : Continuous (likelihood n c u) := by rw [funext eq]; fun_prop
    simpa [eq] using (H.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have lt1 (r : ℝ) (hr : 0 < r) : likelihood n c u r < 1 := by
    simpa [eq] using ant hr
  refine ⟨eq, ant, lim, ⟨?_, ?_⟩, lt1, ?_, by simpa [one_div] using
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact (lt1 r hr).le
  · intro y hy
    apply le_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hy ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, h⟩
    exact (ant (show r/2 < r by linarith)).not_ge (h _ (by positivity))

theorem exampleHours :
    let times : Fin 2 → ℝ := ![30,70]
    (∑ i, times i) / 2 = 50 ∧ W 10 100 times = 900 ∧
      W 10 100 times / 10 = 90 ∧ W 10 100 times / 2 = 450 := by
  norm_num [W, Fin.sum_univ_two]

/-- All four parts, using the density and survival factors specified in the problem. -/
theorem solution (hn : 0 < n) (hc : 0 < c) (hd : d ≤ n)
    (ht : ∀ i, 0 < t i ∧ t i < c) :
    (0 < d → (∑ i, t i) / (d : ℝ) ≤ c) ∧ W n c t / (n : ℝ) ≤ c ∧
    (∀ r : ℝ, 0 < r → likelihood n c t r = r^d * exp (-r * W n c t) ∧
      likelihood n c t r = exp (score n c t r) ∧
      HasDerivAt (score n c t) ((d:ℝ) / r - W n c t) r) ∧
    (0 < d → StrictConcaveOn ℝ (Ioi 0) (score n c t) ∧
      let r := (d:ℝ) / W n c t
      0 < W n c t ∧ 0 < r ∧ HasDerivAt (score n c t) 0 r ∧
      (∀ s : ℝ, 0 < s → s ≠ r → likelihood n c t s < likelihood n c t r) ∧
      1 / r = W n c t / (d:ℝ)) ∧
    (d = 0 →
      (∀ r, likelihood n c t r = exp (-r * ((n:ℝ) * c))) ∧
      StrictAnti (likelihood n c t) ∧
      Tendsto (likelihood n c t) (𝓝[>] 0) (𝓝 1) ∧
      IsLUB (likelihood n c t '' Ioi 0) 1 ∧
      (∀ r : ℝ, 0 < r → likelihood n c t r < 1) ∧
      (¬ ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → likelihood n c t s ≤ likelihood n c t r) ∧
      Tendsto (fun r : ℝ => 1/r) (𝓝[>] 0) atTop) ∧
    (let times : Fin 2 → ℝ := ![30,70]
     (∑ i, times i) / 2 = 50 ∧ W 10 100 times = 900 ∧
     W 10 100 times / 10 = 90 ∧ W 10 100 times / 2 = 450) := by
  obtain ⟨a,b⟩ := averages hn hd (fun i => (ht i).2)
  exact ⟨a, b, fun r hr => ⟨product n c t r, exponential n c t hr, derivative n c t hr⟩,
    fun hp => ⟨concave n c t hp, optimum n hc hp (fun i => (ht i).1)⟩,
    by rintro rfl; exact noFailure hn hc t, exampleHours⟩

end
end Arche.Lessons.Astra.ProbFamilies3.Lamps

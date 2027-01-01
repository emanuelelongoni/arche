import Mathlib

/-! Certificate of `dev.geo.incidence.distance.root-sixty-five/other-size`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.OtherSize

open scoped Classical

/-- The Euclidean plane, identified with the complex numbers. -/
abbrev Plane := ℂ

/-- Number of unordered pairs at distance `r` in a finite point set.
Ordered pairs are counted and divided by two. -/
noncomputable def pairOcc (s : Finset Plane) (r : ℝ) : ℕ := by
  classical
  exact ((s ×ˢ s).filter
    (fun p : Plane × Plane => p.1 ≠ p.2 ∧ dist p.1 p.2 = r)).card / 2

/-- Scaling every point by a nonzero real number. -/
noncomputable def scale (c : ℝ) (s : Finset Plane) : Finset Plane := by
  classical
  exact s.image (fun z : Plane => c • z)

lemma scale_scale (a b : ℝ) (s : Finset Plane) :
    scale a (scale b s) = scale (a * b) s := by
  classical
  rw [scale, scale, scale, Finset.image_image]
  congr 1
  funext z
  change a • (b • z) = (a * b) • z
  exact smul_smul a b z

lemma scale_one (s : Finset Plane) : scale (1 : ℝ) s = s := by
  classical
  ext z
  simp [scale]

lemma scale_seven_inv (s : Finset Plane) :
    scale (7 : ℝ) (scale (1 / 7 : ℝ) s) = s ∧
    scale (1 / 7 : ℝ) (scale (7 : ℝ) s) = s := by
  constructor
  · rw [scale_scale]
    norm_num
    exact scale_one s
  · rw [scale_scale]
    norm_num
    exact scale_one s

lemma smul_real_injective {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun z : Plane => c • z) := by
  intro x y hxy
  have h1 : (c⁻¹ : ℝ) • (c • x) = (c⁻¹ : ℝ) • (c • y) :=
    congrArg (fun z : Plane => (c⁻¹ : ℝ) • z) hxy
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, one_smul] at h1
  exact h1

lemma card_scale (c : ℝ) (hc : c ≠ 0) (s : Finset Plane) :
    (scale c s).card = s.card := by
  classical
  exact Finset.card_image_of_injective s (smul_real_injective hc)

lemma pairOcc_scale (c : ℝ) (hc : 0 < c) (s : Finset Plane) (r : ℝ) :
    pairOcc (scale c s) (c * r) = pairOcc s r := by
  classical
  have hcne : c ≠ 0 := ne_of_gt hc
  have hinj := smul_real_injective hcne
  have hdist : ∀ x y : Plane, dist (c • x) (c • y) = c * dist x y := by
    intro x y
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
  let S := (s ×ˢ s).filter
    (fun p : Plane × Plane => p.1 ≠ p.2 ∧ dist p.1 p.2 = r)
  let T := ((scale c s) ×ˢ (scale c s)).filter
    (fun p : Plane × Plane => p.1 ≠ p.2 ∧ dist p.1 p.2 = c * r)
  have hcard : S.card = T.card := by
    refine Finset.card_bij (fun p _ => (c • p.1, c • p.2)) ?_ ?_ ?_
    · intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hprod := Finset.mem_product.mp hp1.1
      have hgood := hp1.2
      rw [Finset.mem_filter]
      constructor
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨p.1, hprod.1, rfl⟩,
           Finset.mem_image.mpr ⟨p.2, hprod.2, rfl⟩⟩
      · constructor
        · intro heq
          exact hgood.1 (hinj heq)
        · rw [hdist, hgood.2]
    · intro p₁ hp₁ p₂ hp₂ heq
      apply Prod.ext
      · exact hinj (congrArg Prod.fst heq)
      · exact hinj (congrArg Prod.snd heq)
    · intro q hq
      rw [Finset.mem_filter] at hq
      have hqprod := Finset.mem_product.mp hq.1
      rcases Finset.mem_image.mp hqprod.1 with ⟨x, hx, hxq⟩
      rcases Finset.mem_image.mp hqprod.2 with ⟨y, hy, hyq⟩
      refine ⟨(x, y), ?_, ?_⟩
      · rw [Finset.mem_filter]
        constructor
        · exact Finset.mem_product.mpr ⟨hx, hy⟩
        · constructor
          · change x ≠ y
            intro hxy
            apply hq.2.1
            rw [← hxq, ← hyq, hxy]
          · have hd : dist (c • x) (c • y) = c * r := by
              simpa [← hxq, ← hyq] using hq.2.2
            rw [hdist] at hd
            exact mul_left_cancel₀ hcne hd
      · apply Prod.ext
        · simpa using hxq
        · simpa using hyq
  unfold pairOcc
  change T.card / 2 = S.card / 2
  rw [hcard]

/-- Numbers of occurrences achievable with exactly `n` points. -/
def achievable (n : ℕ) (r : ℝ) : Set ℕ :=
  {k | ∃ s : Finset Plane, s.card = n ∧ pairOcc s r = k}

/-- The maximum number of pairs at distance `r` among `n` points of the plane. -/
noncomputable def maxOcc (n : ℕ) (r : ℝ) : ℕ :=
  sSup (achievable n r)

lemma pairOcc_le_sq (s : Finset Plane) (r : ℝ) :
    pairOcc s r ≤ s.card * s.card := by
  classical
  unfold pairOcc
  have h1 : ((s ×ˢ s).filter
      (fun p : Plane × Plane => p.1 ≠ p.2 ∧ dist p.1 p.2 = r)).card / 2
      ≤ ((s ×ˢ s).filter
      (fun p : Plane × Plane => p.1 ≠ p.2 ∧ dist p.1 p.2 = r)).card :=
    Nat.div_le_self _ _
  have h2 : ((s ×ˢ s).filter
      (fun p : Plane × Plane => p.1 ≠ p.2 ∧ dist p.1 p.2 = r)).card
      ≤ (s ×ˢ s).card := Finset.card_filter_le _ _
  rw [Finset.card_product] at h2
  omega

lemma bddAbove_achievable (n : ℕ) (r : ℝ) : BddAbove (achievable n r) := by
  refine ⟨n * n, ?_⟩
  rintro k ⟨s, hs, hk⟩
  rw [← hk, ← hs]
  exact pairOcc_le_sq s r

lemma achievable_pos_eq_one (n : ℕ) {r : ℝ} (hr : 0 < r) :
    achievable n r = achievable n 1 := by
  ext k
  constructor
  · rintro ⟨s, hs, hk⟩
    refine ⟨scale (1 / r : ℝ) s, ?_, ?_⟩
    · rw [card_scale _ (one_div_ne_zero hr.ne')]
      exact hs
    · have h := pairOcc_scale (1 / r : ℝ) (one_div_pos.mpr hr) s r
      have hcoef : (1 / r : ℝ) * r = 1 := by field_simp
      rw [hcoef] at h
      rw [h]
      exact hk
  · rintro ⟨s, hs, hk⟩
    refine ⟨scale r s, ?_, ?_⟩
    · rw [card_scale _ hr.ne']
      exact hs
    · have h := pairOcc_scale r hr s 1
      have hcoef : r * 1 = r := by ring
      rw [hcoef] at h
      rw [h]
      exact hk

lemma maxOcc_pos_eq_one (n : ℕ) {r : ℝ} (hr : 0 < r) :
    maxOcc n r = maxOcc n 1 := by
  unfold maxOcc
  rw [achievable_pos_eq_one n hr]

lemma maxOcc_seven_eq_one (n : ℕ) : maxOcc n 7 = maxOcc n 1 := by
  exact maxOcc_pos_eq_one n (by norm_num)

/-- For `n ≥ 2`, at least one distance-one pair is achievable. -/
lemma maxOcc_one_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ maxOcc n 1 := by
  classical
  let s : Finset Plane := (Finset.range n).image (fun i : ℕ => (i : ℂ))
  have hcastinj : Function.Injective (fun i : ℕ => (i : ℂ)) := by
    intro a b h
    exact Nat.cast_injective h
  have hs_card : s.card = n := by
    simp [s, Finset.card_image_of_injective _ hcastinj]
  have h0mem : (0 : ℂ) ∈ s := by
    refine Finset.mem_image.mpr ⟨0, ?_, by simp⟩
    exact Finset.mem_range.mpr (by omega)
  have h1mem : (1 : ℂ) ∈ s := by
    refine Finset.mem_image.mpr ⟨1, ?_, by norm_num⟩
    exact Finset.mem_range.mpr (by omega)
  have hdist01 : dist (0 : ℂ) (1 : ℂ) = 1 := by
    norm_num [dist_eq_norm]
  have hdist10 : dist (1 : ℂ) (0 : ℂ) = 1 := by
    norm_num [dist_eq_norm]
  have hne01 : (0 : ℂ) ≠ (1 : ℂ) := by norm_num
  have hne10 : (1 : ℂ) ≠ (0 : ℂ) := by norm_num
  let F := (s ×ˢ s).filter
    (fun p : Plane × Plane => p.1 ≠ p.2 ∧ dist p.1 p.2 = 1)
  have h01 : ((0 : ℂ), (1 : ℂ)) ∈ F := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨h0mem, h1mem⟩, hne01, hdist01⟩
  have h10 : ((1 : ℂ), (0 : ℂ)) ∈ F := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨h1mem, h0mem⟩, hne10, hdist10⟩
  have hpair_ne : ((0 : ℂ), (1 : ℂ)) ≠ ((1 : ℂ), (0 : ℂ)) := by
    intro h
    have := congrArg Prod.fst h
    norm_num at this
  let P2 : Finset (Plane × Plane) := {((0 : ℂ), (1 : ℂ)), ((1 : ℂ), (0 : ℂ))}
  have hpair_sub : P2 ⊆ F := by
    intro p hp
    simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h01
    · exact h10
  have hFcard : 2 ≤ F.card := by
    have hc := Finset.card_le_card hpair_sub
    have hP2card : P2.card = 2 := by simp [P2, hpair_ne]
    omega
  have hocc : 1 ≤ pairOcc s 1 := by
    unfold pairOcc
    change 1 ≤ F.card / 2
    omega
  have hmem : pairOcc s 1 ∈ achievable n 1 := ⟨s, hs_card, rfl⟩
  exact le_csSup_of_le (bddAbove_achievable n 1) hmem hocc

lemma one_sum_two_squares : ∃ a b : ℤ, a ^ 2 + b ^ 2 = 1 := by
  exact ⟨1, 0, by norm_num⟩

lemma seven_not_sum_two_squares : ¬ ∃ a b : ℤ, a ^ 2 + b ^ 2 = 7 := by
  rintro ⟨a, b, h⟩
  have ha : a ^ 2 ≤ 7 := by nlinarith [sq_nonneg b]
  have hb : b ^ 2 ≤ 7 := by nlinarith [sq_nonneg a]
  have ha_low : -2 ≤ a := by
    by_contra h'
    push Not at h'
    have hge : a ≤ -3 := by omega
    nlinarith [sq_nonneg (a + 3)]
  have ha_high : a ≤ 2 := by
    by_contra h'
    push Not at h'
    have hge : 3 ≤ a := by omega
    nlinarith [sq_nonneg (a - 3)]
  have hb_low : -2 ≤ b := by
    by_contra h'
    push Not at h'
    have hge : b ≤ -3 := by omega
    nlinarith [sq_nonneg (b + 3)]
  have hb_high : b ≤ 2 := by
    by_contra h'
    push Not at h'
    have hge : 3 ≤ b := by omega
    nlinarith [sq_nonneg (b - 3)]
  interval_cases a <;> interval_cases b <;> norm_num at h

theorem main :
    (∀ n : ℕ, 2 ≤ n → maxOcc n 7 = maxOcc n 1) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ r : ℝ, 0 < r → maxOcc n r = maxOcc n 1) ∧
    (∀ n : ℕ, 2 ≤ n →
      ¬ ((maxOcc n 7 : ℚ) ≤ (maxOcc n 1 : ℚ) / 7)) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ (maxOcc n 7 = 7 * maxOcc n 1)) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ (7 * maxOcc n 1 ≤ maxOcc n 7)) ∧
    (∃ a b : ℤ, a ^ 2 + b ^ 2 = 1) ∧
    (¬ ∃ a b : ℤ, a ^ 2 + b ^ 2 = 7) ∧
    (∀ s : Finset Plane,
      scale (7 : ℝ) (scale (1 / 7 : ℝ) s) = s ∧
      scale (1 / 7 : ℝ) (scale (7 : ℝ) s) = s) ∧
    (∀ (c : ℝ), c ≠ 0 → ∀ s : Finset Plane, (scale c s).card = s.card) ∧
    (∀ (c : ℝ), 0 < c → ∀ (s : Finset Plane) (r : ℝ),
      pairOcc (scale c s) (c * r) = pairOcc s r) := by
  refine ⟨fun n _ => maxOcc_seven_eq_one n, ?_, ?_, ?_, ?_, one_sum_two_squares,
    seven_not_sum_two_squares, ?_, ?_, ?_⟩
  · intro n hn r hr
    exact maxOcc_pos_eq_one n hr
  · intro n hn hle
    have heq := maxOcc_seven_eq_one n
    have hpos := maxOcc_one_pos n hn
    rw [heq] at hle
    have hmq : (0 : ℚ) < maxOcc n 1 := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one hpos)
    linarith
  · intro n hn heq7
    have hpos := maxOcc_one_pos n hn
    rw [maxOcc_seven_eq_one] at heq7
    omega
  · intro n hn hle7
    have hpos := maxOcc_one_pos n hn
    rw [maxOcc_seven_eq_one] at hle7
    omega
  · intro s
    exact scale_seven_inv s
  · intro c hc s
    exact card_scale c hc s
  · intro c hc s r
    exact pairOcc_scale c hc s r

end Arche.Lessons.EasyPieces.OtherSize

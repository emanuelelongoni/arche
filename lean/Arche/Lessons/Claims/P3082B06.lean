import Mathlib

/-!
Certificates for claims of the inquiry "Either a way or a reason" (batch P3082B06).
-/

namespace Arche.Lessons.Claims.P3082B06

open Polynomial

/-- way-or-reason -/
theorem way_or_reason {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (n : ℕ) (w : Fin n → V) (v : V) :
    ((∃ c : Fin n → K, v = ∑ i, c i • w i) ∨
        (∃ f : V →ₗ[K] K, (∀ i, f (w i) = 0) ∧ f v = 1)) ∧
      ¬ ((∃ c : Fin n → K, v = ∑ i, c i • w i) ∧
        (∃ f : V →ₗ[K] K, (∀ i, f (w i) = 0) ∧ f v = 1)) := by
  constructor
  · by_cases h : v ∈ Submodule.span K (Set.range w)
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h
      exact Or.inl ⟨c, hc.symm⟩
    · obtain ⟨f, hfv, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
      refine Or.inr ⟨(f v)⁻¹ • f, fun i => ?_, ?_⟩
      · have : f (w i) ∈ (Submodule.span K (Set.range w)).map f :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
        rw [hf, Submodule.mem_bot] at this
        simp [this]
      · simp [inv_mul_cancel₀ hfv]
  · rintro ⟨⟨c, hc⟩, f, hf, hv⟩
    rw [hc] at hv
    simp [hf] at hv

/-- clocks-object -/
theorem clocks_object (k n : ℕ) (_hk : 1 ≤ k) (w : Fin n → (Fin k → ℤ)) (v : Fin k → ℤ) :
    ((∃ c : Fin n → ℤ, v = ∑ i, c i • w i) ∨
        (∃ f : (Fin k → ℤ) →+ AddCircle (1 : ℝ), (∀ i, f (w i) = 0) ∧ f v ≠ 0)) ∧
      ¬ ((∃ c : Fin n → ℤ, v = ∑ i, c i • w i) ∧
        (∃ f : (Fin k → ℤ) →+ AddCircle (1 : ℝ), (∀ i, f (w i) = 0) ∧ f v ≠ 0)) := by
  constructor
  · by_cases h : v ∈ Submodule.span ℤ (Set.range w)
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 h
      exact Or.inl ⟨c, hc.symm⟩
    · right
      set G := Submodule.span ℤ (Set.range w) with hG
      have hq : (Submodule.Quotient.mk v : (Fin k → ℤ) ⧸ G) ≠ 0 := by
        simpa [Submodule.Quotient.mk_eq_zero] using h
      obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hq
      let j : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
        QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
          rintro x ⟨m, rfl⟩
          exact ⟨m, by simp⟩)
      have hj : ∀ x, j x = 0 → x = 0 := by
        intro x hx
        induction x using QuotientAddGroup.induction_on with
        | H q =>
          have hx' : ((q : ℝ) : AddCircle (1 : ℝ)) = 0 := hx
          obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hx'
          refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨m, ?_⟩
          have : ((m : ℚ) : ℝ) = (q : ℝ) := by simpa using hm
          simpa using (Rat.cast_injective this)
      let χ' : ((Fin k → ℤ) ⧸ G) →+ AddCircle (1 : ℚ) := χ
      refine ⟨(j.comp χ').comp G.mkQ.toAddMonoidHom, fun i => ?_, ?_⟩
      · have : (G.mkQ (w i)) = 0 := by
          simpa [Submodule.Quotient.mk_eq_zero] using
            (Submodule.subset_span ⟨i, rfl⟩ : w i ∈ G)
        change j (χ' (G.mkQ (w i))) = 0
        rw [this, map_zero, map_zero]
      · intro h0
        exact hχ (hj _ h0)
  · rintro ⟨⟨c, hc⟩, f, hf, hv⟩
    apply hv
    rw [hc, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_zsmul, hf, smul_zero]

/-- fractions-to-whole -/
theorem fractions_to_whole (f : ℚ →+ ℤ) : f = 0 := by
  ext x
  by_contra h
  change f x ≠ 0 at h
  set n : ℕ := (f x).natAbs + 1 with hn
  have h1 : f x = (n : ℤ) * f (x / n) := by
    have : x = n • (x / n) := by
      rw [nsmul_eq_mul]
      exact (mul_div_cancel₀ x (Nat.cast_ne_zero.2 (by omega : n ≠ 0))).symm
    conv_lhs => rw [this]
    rw [map_nsmul, nsmul_eq_mul]
  have h2 : (n : ℤ) ∣ f x := ⟨_, h1⟩
  have h3 : n ∣ (f x).natAbs := Int.natCast_dvd.1 h2
  have h4 := Nat.le_of_dvd (Int.natAbs_pos.2 h) h3
  omega

/-- same-zeros -/
theorem same_zeros {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f g : V →ₗ[K] K) (hf : f ≠ 0) (hg : g ≠ 0) (hk : LinearMap.ker f = LinearMap.ker g) :
    ∃ c : K, c ≠ 0 ∧ g = c • f := by
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  set e : V := (f u)⁻¹ • u with he
  have hfe : f e = 1 := by simp [he, inv_mul_cancel₀ hu]
  have key : g = g e • f := by
    apply LinearMap.ext
    intro v
    have h0 : v - f v • e ∈ LinearMap.ker f := by
      simp [hfe]
    rw [hk, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at h0
    simp [h0, mul_comm]
  refine ⟨g e, fun h => hg ?_, key⟩
  rw [key, h, zero_smul]

/-- The functions `a + bx + cy` on the real plane. -/
def affineFunctions : Submodule ℝ (ℝ × ℝ → ℝ) :=
  Submodule.span ℝ (Set.range ![fun _ => 1, fun p => p.1, fun p => p.2])

/-- centre-of-gravity -/
theorem centre_of_gravity (A : affineFunctions →ₗ[ℝ] ℝ)
    (hA : ∀ h : (fun _ => (1 : ℝ)) ∈ affineFunctions, A ⟨fun _ => 1, h⟩ = 1) :
    ∃! P : ℝ × ℝ, ∀ g : affineFunctions, A g = (g : ℝ × ℝ → ℝ) P := by
  have m1 : (fun _ => (1 : ℝ)) ∈ affineFunctions := Submodule.subset_span ⟨0, rfl⟩
  have mx : (fun p : ℝ × ℝ => p.1) ∈ affineFunctions := Submodule.subset_span ⟨1, rfl⟩
  have my : (fun p : ℝ × ℝ => p.2) ∈ affineFunctions := Submodule.subset_span ⟨2, rfl⟩
  refine ⟨(A ⟨_, mx⟩, A ⟨_, my⟩), ?_, ?_⟩
  · rintro ⟨g, hg⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hg
    have e : (⟨g, hg⟩ : affineFunctions) =
        c 0 • ⟨_, m1⟩ + c 1 • ⟨_, mx⟩ + c 2 • ⟨_, my⟩ := by
      apply Subtype.ext
      simp [← hc, Fin.sum_univ_three]
    rw [e]
    simp only [map_add, map_smul, hA m1, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
      Pi.smul_apply]
  · intro P hP
    have h1 := hP ⟨_, mx⟩
    have h2 := hP ⟨_, my⟩
    exact Prod.ext h1.symm h2.symm

/-- The closed disc of radius 1 around the origin. -/
def disc : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

/-- The average of a function over the disc. -/
noncomputable def discAverage (g : ℝ × ℝ → ℝ) : ℝ :=
  (∫ p in disc, g p) / MeasureTheory.volume.real disc

/-- The general real polynomial in `x, y` of degree at most 2. -/
def quad (a b c d e f : ℝ) (p : ℝ × ℝ) : ℝ :=
  a + b * p.1 + c * p.2 + d * p.1 ^ 2 + e * (p.1 * p.2) + f * p.2 ^ 2

theorem disc_compact : IsCompact disc := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le (by fun_prop) continuous_const
  · apply (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset
    intro p hp
    change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
    have h1 : |p.1| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg p.2]
    have h2 : |p.2| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg p.1]
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_le h1 h2

theorem disc_moment (a b : ℕ) :
    ∫ p in disc, p.1 ^ a * p.2 ^ b =
      (∫ r in (0 : ℝ)..1, r ^ (a + b + 1)) *
        ∫ t in (-Real.pi)..Real.pi, Real.cos t ^ a * Real.sin t ^ b := by
  have hm : MeasurableSet disc := disc_compact.isClosed.measurableSet
  rw [← MeasureTheory.integral_indicator hm, ← integral_comp_polarCoord_symm,
    intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    MeasureTheory.integral_Ioc_eq_integral_Ioo (x := -Real.pi),
    ← MeasureTheory.setIntegral_prod_mul]
  have ht : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  have hs : Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [ht]; exact Set.prod_mono (fun x hx => hx.1) subset_rfl
  rw [← MeasureTheory.Measure.volume_eq_prod]
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    polarCoord.open_target.measurableSet hs]
  · apply MeasureTheory.setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo)
    rintro ⟨r, t⟩ ⟨hr, -⟩
    have hmem : polarCoord.symm (r, t) ∈ disc := by
      change (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 ≤ 1
      have := Real.cos_sq_add_sin_sq t
      have h2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      calc (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2
          = r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
        _ ≤ 1 := by rw [this, mul_one]; exact h2
    simp only [Set.indicator_of_mem hmem, smul_eq_mul]
    simp only [polarCoord_symm_apply]
    ring
  · rintro ⟨r, t⟩ ⟨h1, h2⟩
    rw [ht] at h1
    have hr0 : 0 < r := h1.1
    have hr : 1 < r := by
      by_contra h
      exact h2 ⟨⟨hr0, not_lt.1 h⟩, h1.2⟩
    have hnot : polarCoord.symm (r, t) ∉ disc := by
      change ¬ (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 ≤ 1
      have := Real.cos_sq_add_sin_sq t
      have e : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * this
      rw [e]
      nlinarith
    simp only [Set.indicator_of_notMem hnot, smul_zero]

theorem disc_integral_quad (a b c d e f : ℝ) :
    ∫ p in disc, quad a b c d e f p = Real.pi * (a + d / 4 + f / 4) := by
  have hi : ∀ (k : ℝ) (i j : ℕ),
      MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => k * (p.1 ^ i * p.2 ^ j)) disc :=
    fun k i j => (by fun_prop : Continuous fun p : ℝ × ℝ => k * (p.1 ^ i * p.2 ^ j)
      ).continuousOn.integrableOn_compact disc_compact
  have e1 : ∀ p : ℝ × ℝ, quad a b c d e f p =
      a * (p.1 ^ 0 * p.2 ^ 0) + b * (p.1 ^ 1 * p.2 ^ 0) + c * (p.1 ^ 0 * p.2 ^ 1)
        + d * (p.1 ^ 2 * p.2 ^ 0) + e * (p.1 ^ 1 * p.2 ^ 1) + f * (p.1 ^ 0 * p.2 ^ 2) := by
    intro p; simp only [quad]; ring
  simp only [e1]
  have h1 : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => a * (p.1 ^ 0 * p.2 ^ 0) + b * (p.1 ^ 1 * p.2 ^ 0)) disc :=
    MeasureTheory.Integrable.add (hi a 0 0) (hi b 1 0)
  have h2 : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => a * (p.1 ^ 0 * p.2 ^ 0) + b * (p.1 ^ 1 * p.2 ^ 0) + c * (p.1 ^ 0 * p.2 ^ 1)) disc :=
    MeasureTheory.Integrable.add (h1) (hi c 0 1)
  have h3 : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => a * (p.1 ^ 0 * p.2 ^ 0) + b * (p.1 ^ 1 * p.2 ^ 0) + c * (p.1 ^ 0 * p.2 ^ 1) + d * (p.1 ^ 2 * p.2 ^ 0)) disc :=
    MeasureTheory.Integrable.add (h2) (hi d 2 0)
  have h4 : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ => a * (p.1 ^ 0 * p.2 ^ 0) + b * (p.1 ^ 1 * p.2 ^ 0) + c * (p.1 ^ 0 * p.2 ^ 1) + d * (p.1 ^ 2 * p.2 ^ 0) + e * (p.1 ^ 1 * p.2 ^ 1)) disc :=
    MeasureTheory.Integrable.add (h3) (hi e 1 1)
  rw [MeasureTheory.integral_add h4 (hi f 0 2), MeasureTheory.integral_add h3 (hi e 1 1),
    MeasureTheory.integral_add h2 (hi d 2 0), MeasureTheory.integral_add h1 (hi c 0 1),
    MeasureTheory.integral_add (hi a 0 0) (hi b 1 0)]
  simp only [MeasureTheory.integral_const_mul, disc_moment]
  have h : ∫ t in (-Real.pi)..Real.pi, Real.cos t * Real.sin t = 0 := by
    simp_rw [mul_comm (Real.cos _)]
    rw [integral_sin_mul_cos₁]
    simp
  simp only [pow_zero, pow_one, one_mul, mul_one, integral_pow, integral_one, integral_cos,
    integral_sin, integral_cos_sq, integral_sin_sq, h]
  simp
  ring

theorem disc_volume : MeasureTheory.volume.real disc = Real.pi := by
  have h := disc_integral_quad 1 0 0 0 0 0
  have e : ∀ p, quad 1 0 0 0 0 0 p = 1 := fun p => by simp [quad]
  simp only [e, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, zero_div, add_zero] at h
  exact h

theorem discAverage_quad (a b c d e f : ℝ) :
    discAverage (quad a b c d e f) = a + d / 4 + f / 4 := by
  rw [discAverage, disc_integral_quad, disc_volume]
  field_simp

/-- three-points-for-a-disc -/
theorem three_points_for_a_disc (P Q R : ℝ × ℝ)
    (hP : P.1 ^ 2 + P.2 ^ 2 = (1 / Real.sqrt 2) ^ 2)
    (hQ : Q.1 ^ 2 + Q.2 ^ 2 = (1 / Real.sqrt 2) ^ 2)
    (hR : R.1 ^ 2 + R.2 ^ 2 = (1 / Real.sqrt 2) ^ 2)
    (hne : P ≠ Q)
    (h1 : (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2 = (Q.1 - R.1) ^ 2 + (Q.2 - R.2) ^ 2)
    (h2 : (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2 = (P.1 - R.1) ^ 2 + (P.2 - R.2) ^ 2)
    (a b c d e f : ℝ) :
    (quad a b c d e f P + quad a b c d e f Q + quad a b c d e f R) / 3 =
      discAverage (quad a b c d e f) := by
  have hr : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hr] at hP hQ hR
  obtain ⟨x, y⟩ := P
  obtain ⟨u, v⟩ := Q
  obtain ⟨s, t⟩ := R
  simp only at hP hQ hR h1 h2
  set k : ℝ := x * u + y * v with hk
  have hk2 : u * s + v * t = k := by nlinarith
  have hk3 : x * s + y * t = k := by nlinarith
  have hpos : 0 < (x - u) ^ 2 + (y - v) ^ 2 := by
    rcases eq_or_ne x u with h | h
    · have : y ≠ v := fun h' => hne (by rw [h, h'])
      have := sq_pos_of_ne_zero (sub_ne_zero.2 this)
      nlinarith [sq_nonneg (x - u)]
    · have := sq_pos_of_ne_zero (sub_ne_zero.2 h)
      nlinarith [sq_nonneg (y - v)]
  have hklt : k < 1 / 2 := by nlinarith
  -- the Gram determinant of three vectors of the plane vanishes
  have gram : (x ^ 2 + y ^ 2) * ((u ^ 2 + v ^ 2) * (s ^ 2 + t ^ 2) - (u * s + v * t) ^ 2)
      - (x * u + y * v) * ((x * u + y * v) * (s ^ 2 + t ^ 2) - (u * s + v * t) * (x * s + y * t))
      + (x * s + y * t) * ((x * u + y * v) * (u * s + v * t) - (u ^ 2 + v ^ 2) * (x * s + y * t))
      = 0 := by ring
  rw [hP, hQ, hR, hk2, hk3, ← hk] at gram
  have hkval : k = -1 / 4 := by
    have : (1 / 2 - k) ^ 2 * (1 / 2 + 2 * k) = 0 := by linear_combination gram
    rcases mul_eq_zero.1 this with h | h
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
      linarith
    · linarith
  have hsum : (x + u + s) ^ 2 + (y + v + t) ^ 2 = 0 := by
    linear_combination hP + hQ + hR + 2 * hk2 + 2 * hk3 - 2 * hk + 6 * hkval
  have hX : x + u + s = 0 := by
    have := sq_nonneg (y + v + t)
    have h0 : (x + u + s) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  have hY : y + v + t = 0 := by
    have := sq_nonneg (x + u + s)
    have h0 : (y + v + t) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  have hs : s = -x - u := by linarith
  have ht : t = -y - v := by linarith
  have hkv : x * u + y * v = -1 / 4 := by rw [← hk]; exact hkval
  -- the matrix of second moments
  set A : ℝ := x ^ 2 + u ^ 2 + s ^ 2 with hA
  set B : ℝ := x * y + u * v + s * t with hB
  set C : ℝ := y ^ 2 + v ^ 2 + t ^ 2 with hC
  have hA34 : A = 3 / 4 := by
    have e : (u ^ 2 + v ^ 2) * x ^ 2 + (x ^ 2 + y ^ 2) * u ^ 2 - 2 * (x * u + y * v) * (x * u)
        = (x * v - y * u) ^ 2 := by ring
    have d : (x * v - y * u) ^ 2 = (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) - (x * u + y * v) ^ 2 := by
      ring
    rw [d, hP, hQ, hkv] at e
    rw [hA, hs]
    linear_combination 4 * e
  have hC34 : C = 3 / 4 := by
    have e : (u ^ 2 + v ^ 2) * y ^ 2 + (x ^ 2 + y ^ 2) * v ^ 2 - 2 * (x * u + y * v) * (y * v)
        = (x * v - y * u) ^ 2 := by ring
    have d : (x * v - y * u) ^ 2 = (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) - (x * u + y * v) ^ 2 := by
      ring
    rw [d, hP, hQ, hkv] at e
    rw [hC, ht]
    linear_combination 4 * e
  have hB0 : B = 0 := by
    have e : (u ^ 2 + v ^ 2) * (x * y) + (x ^ 2 + y ^ 2) * (u * v)
        - (x * u + y * v) * (x * v + u * y) = 0 := by ring
    rw [hP, hQ, hkv] at e
    rw [hB, hs, ht]
    linear_combination 4 * e
  rw [discAverage_quad]
  simp only [quad]
  rw [hA] at hA34
  rw [hB] at hB0
  rw [hC] at hC34
  linear_combination (b / 3) * hX + (c / 3) * hY + (d / 3) * hA34 + (e / 3) * hB0 + (f / 3) * hC34

/-- two-points-are-not-enough -/
theorem two_points_are_not_enough :
    ¬ ∃ (P Q : ℝ × ℝ) (w z : ℝ), ∀ a b c d e f : ℝ,
      w * quad a b c d e f P + z * quad a b c d e f Q = discAverage (quad a b c d e f) := by
  rintro ⟨P, Q, w, z, h⟩
  have key : ∀ α β γ : ℝ, α * P.1 + β * P.2 + γ = 0 → α * Q.1 + β * Q.2 + γ = 0 →
      (α ^ 2 + β ^ 2) / 4 + γ ^ 2 = 0 := by
    intro α β γ hp hq
    have e : ∀ R : ℝ × ℝ, quad (γ ^ 2) (2 * α * γ) (2 * β * γ) (α ^ 2) (2 * α * β) (β ^ 2) R
        = (α * R.1 + β * R.2 + γ) ^ 2 := fun R => by simp only [quad]; ring
    have := h (γ ^ 2) (2 * α * γ) (2 * β * γ) (α ^ 2) (2 * α * β) (β ^ 2)
    rw [discAverage_quad, e, e, hp, hq] at this
    norm_num at this
    linarith
  obtain ⟨α, β, hne, hp⟩ : ∃ α β : ℝ, α ^ 2 + β ^ 2 ≠ 0 ∧
      α * (Q.1 - P.1) + β * (Q.2 - P.2) = 0 := by
    by_cases hx : Q.1 - P.1 = 0
    · exact ⟨1, 0, by norm_num, by rw [hx]; ring⟩
    · refine ⟨Q.2 - P.2, -(Q.1 - P.1), ?_, by ring⟩
      have := sq_pos_of_ne_zero hx
      have := sq_nonneg (Q.2 - P.2)
      have : (-(Q.1 - P.1)) ^ 2 = (Q.1 - P.1) ^ 2 := by ring
      exact ne_of_gt (by nlinarith)
  have := key α β (-(α * P.1 + β * P.2)) (by ring) (by linear_combination hp)
  apply hne
  have h1 := sq_nonneg (-(α * P.1 + β * P.2))
  have h2 := sq_nonneg α
  have h3 := sq_nonneg β
  linarith

/-- values-are-enough -/
theorem values_are_enough {K X : Type*} [Field K] (F : Submodule K (X → K))
    [FiniteDimensional K F] (N : ℕ) (hN : Module.finrank K F = N) (_h1 : 1 ≤ N) :
    ∃ P : Fin N → X, ∀ φ : F →ₗ[K] K, ∃ c : Fin N → K,
      ∀ g : F, φ g = ∑ i, c i * (g : X → K) (P i) := by
  let ev : X → Module.Dual K F := fun x => (LinearMap.proj x).comp F.subtype
  have htop : Submodule.span K (Set.range ev) = ⊤ := by
    have h : (Submodule.span K (Set.range ev)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      rw [Submodule.mem_dualCoannihilator] at hg
      rw [Submodule.mem_bot]
      apply Subtype.ext
      funext x
      exact hg (ev x) (Submodule.subset_span ⟨x, rfl⟩)
    have := Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := Submodule.span K (Set.range ev))
    rw [h, Submodule.dualAnnihilator_bot] at this
    exact this.symm
  obtain ⟨f, hf, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range ev)
  have hfr : Module.finrank K (Submodule.span K (Set.range ev)) = N := by
    rw [htop, finrank_top, Subspace.dual_finrank_eq, hN]
  choose Q hQ using hf
  refine ⟨fun i => Q (Fin.cast hfr.symm i), fun φ => ?_⟩
  have hmem : φ ∈ Submodule.span K (Set.range (fun i => f (Fin.cast hfr.symm i))) := by
    have : Set.range (fun i => f (Fin.cast hfr.symm i)) = Set.range f :=
      (finCongr hfr.symm).surjective.range_comp f
    rw [this, hspan, htop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  refine ⟨c, fun g => ?_⟩
  rw [← hc]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [← hQ]; rfl

/-- The number of partitions of a set with `n` elements. -/
noncomputable def partitionNumber (n : ℕ) : ℕ :=
  Nat.card {C : Set (Set (Fin n)) // Setoid.IsPartition C}

theorem pow_eq_sum_desc (n : ℕ) [Fintype (Setoid (Fin n))] :
    (X ^ n : ℝ[X]) = ∑ s : Setoid (Fin n), descPochhammer ℝ (Nat.card (Quotient s)) := by
  classical
  have count : ∀ x : ℕ, x ^ n = ∑ s : Setoid (Fin n), x.descFactorial (Nat.card (Quotient s)) := by
    intro x
    have h1 := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun f : Fin n → Fin x => Setoid.ker f))
    rw [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e : {f : Fin n → Fin x // Setoid.ker f = s} ≃ (Quotient s ↪ Fin x) :=
      { toFun := fun f => ⟨Quotient.lift f.1 (fun a b h => by
            have h' : Setoid.ker f.1 a b := by rw [f.2]; exact h
            exact h'), by
          intro p q
          induction p using Quotient.ind
          induction q using Quotient.ind
          intro h
          apply Quotient.sound
          change s _ _
          rw [← f.2]
          exact h⟩
        invFun := fun g => ⟨fun a => g (Quotient.mk s a), by
          apply Setoid.ext
          intro a b
          exact g.injective.eq_iff.trans Quotient.eq⟩
        left_inv := fun f => by
          apply Subtype.ext
          rfl
        right_inv := fun g => by
          apply DFunLike.ext
          intro q
          induction q using Quotient.ind
          rfl }
    let : Fintype (Quotient s) := Fintype.ofFinite _
    rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin,
      Nat.card_eq_fintype_card]
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun x : ℕ => (x : ℝ)) Nat.cast_injective
  intro x
  change eval (x : ℝ) (X ^ n) = eval (x : ℝ) (∑ s : Setoid (Fin n), descPochhammer ℝ _)
  rw [eval_pow, eval_X, eval_finsetSum]
  simp only [descPochhammer_eval_eq_descFactorial]
  exact_mod_cast count x

theorem span_desc :
    Submodule.span ℝ (Set.range (fun k => descPochhammer ℝ k)) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
  | monomial n a =>
    classical
    have : Finite (Setoid (Fin n)) :=
      Finite.of_injective (fun s : Setoid (Fin n) => ⇑s) (fun s t h => by
        apply Setoid.ext; intro a b; exact iff_of_eq (congrFun (congrFun h a) b))
    let := Fintype.ofFinite (Setoid (Fin n))
    rw [← smul_X_eq_monomial, pow_eq_sum_desc n]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ => Submodule.subset_span ⟨_, rfl⟩)

theorem hasSum_desc (k : ℕ) :
    HasSum (fun j : ℕ => (descPochhammer ℝ k).eval (j : ℝ) / j.factorial) (Real.exp 1) := by
  have h0 : HasSum (fun j : ℕ => (1 : ℝ) / j.factorial) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  have hz : ∑ i ∈ Finset.range k, (descPochhammer ℝ k).eval (i : ℝ) / i.factorial = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hi)]
      simp
  rw [← hasSum_nat_add_iff' k, hz, sub_zero]
  refine h0.congr_fun fun j => ?_
  rw [descPochhammer_eval_eq_descFactorial]
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_left k j)
  rw [Nat.add_sub_cancel] at h
  have h' : (j.factorial : ℝ) * ((j + k).descFactorial k : ℝ) = ((j + k).factorial : ℝ) := by
    exact_mod_cast h
  have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((j + k).factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff h2 h1, one_mul, mul_comm, h']

/-- There is a linear functional with value 1 at every falling factorial. -/
theorem seatings_exists :
    ∃ L : ℝ[X] →ₗ[ℝ] ℝ, ∀ k, L (descPochhammer ℝ k) = 1 := by
  let S : Polynomial.Sequence ℝ :=
    ⟨fun k => descPochhammer ℝ k, fun k => by
      rw [degree_eq_natDegree (monic_descPochhammer ℝ k).ne_zero, descPochhammer_natDegree]⟩
  have hu : ∀ i, IsUnit (S i).leadingCoeff := fun i => by
    change IsUnit (descPochhammer ℝ i).leadingCoeff
    rw [(monic_descPochhammer ℝ i).leadingCoeff]; exact isUnit_one
  refine ⟨(S.basis hu).constr ℝ (fun _ => 1), fun k => ?_⟩
  have : S.basis hu k = descPochhammer ℝ k := by
    rw [Polynomial.Sequence.basis_eq_self]
  rw [← this, Module.Basis.constr_basis]

/-- The properties of any linear functional with value 1 at every falling factorial. -/
lemma seatings_properties (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : ∀ k, L (descPochhammer ℝ k) = 1) :
    (∀ n, L (X ^ n) = partitionNumber n) ∧
    (∀ p : ℝ[X], L (X * p.comp (X - 1)) = L p) ∧
    (∀ p : ℝ[X], Summable (fun j : ℕ => p.eval (j : ℝ) / j.factorial) ∧
      L p = (1 / Real.exp 1) * ∑' j : ℕ, p.eval (j : ℝ) / j.factorial) := by
  have mem : ∀ p : ℝ[X], p ∈ Submodule.span ℝ (Set.range (fun k => descPochhammer ℝ k)) :=
    fun p => by rw [span_desc]; trivial
  refine ⟨fun n => ?_, fun p => ?_, fun p => ?_⟩
  · classical
    have : Finite (Setoid (Fin n)) :=
      Finite.of_injective (fun s : Setoid (Fin n) => ⇑s) (fun s t h => by
        apply Setoid.ext; intro a b; exact iff_of_eq (congrFun (congrFun h a) b))
    let := Fintype.ofFinite (Setoid (Fin n))
    rw [pow_eq_sum_desc n, map_sum]
    simp only [hL, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    unfold partitionNumber
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (Setoid.Partition.orderIso (Fin n)).toEquiv]
    rfl
  · induction mem p using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      dsimp only
      rw [← descPochhammer_succ_left, hL, hL]
    | zero => simp
    | add x y _ _ hx hy => rw [add_comp, mul_add, map_add, map_add, hx, hy]
    | smul a x _ hx => rw [smul_comp, mul_smul_comm, map_smul, map_smul, hx]
  · have key : HasSum (fun j : ℕ => p.eval (j : ℝ) / j.factorial) (Real.exp 1 * L p) := by
      induction mem p using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        dsimp only
        rw [hL, mul_one]
        exact hasSum_desc k
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, mul_add]
        exact (hx.add hy).congr_fun fun j => by rw [eval_add, add_div]
      | smul a x _ hx =>
        rw [map_smul, smul_eq_mul, mul_left_comm]
        exact (hx.mul_left a).congr_fun fun j => by rw [eval_smul, smul_eq_mul, mul_div_assoc]
    refine ⟨key.summable, ?_⟩
    rw [key.tsum_eq]
    field_simp

/-- seatings. There is exactly one linear functional with value 1 at every falling
factorial, and every such functional has the three properties of the claim. -/
theorem seatings :
    (∃! L : ℝ[X] →ₗ[ℝ] ℝ, ∀ k, L (descPochhammer ℝ k) = 1) ∧
    ∀ L : ℝ[X] →ₗ[ℝ] ℝ, (∀ k, L (descPochhammer ℝ k) = 1) →
      (∀ n, L (X ^ n) = partitionNumber n) ∧
      (∀ p : ℝ[X], L (X * p.comp (X - 1)) = L p) ∧
      (∀ p : ℝ[X], Summable (fun j : ℕ => p.eval (j : ℝ) / j.factorial) ∧
        L p = (1 / Real.exp 1) * ∑' j : ℕ, p.eval (j : ℝ) / j.factorial) := by
  refine ⟨?_, seatings_properties⟩
  obtain ⟨L, hL⟩ := seatings_exists
  refine ⟨L, hL, fun M hM => ?_⟩
  exact LinearMap.ext_on_range span_desc fun k => by rw [hM, hL]

end Arche.Lessons.Claims.P3082B06

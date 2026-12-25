import Arche.Lessons.Derivatives.MeanValue

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.TwoCameras.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.deriv.mean-value.two-cameras`, stated in
the section "From a point to a road" (the second car).
-/

/-- The first two parts of the claim: compare `s` with the line `l(t) = mt + c`, by Rolle's theorem
for `s - l`. -/
theorem compare (a b : ℝ) (ab : a < b) (s s' : ℝ → ℝ) (hc : ContinuousOn s (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt s (s' t) t) (m c : ℝ) (ha : m * a + c = s a)
    (hb : m * b + c = s b) :
    s a - (m * a + c) = 0 ∧ s b - (m * b + c) = 0 ∧ m = (s b - s a) / (b - a) ∧
      ∃ t ∈ Ioo a b, HasDerivAt (fun u => s u - (m * u + c)) 0 t ∧ s' t = m := by
  have ea : s a - (m * a + c) = 0 := by linarith
  have eb : s b - (m * b + c) = 0 := by linarith
  have slope : ∀ t ∈ Ioo a b, HasDerivAt (fun u => s u - (m * u + c)) (s' t - m) t := by
    intro t ht
    exact ((hd t ht).fun_sub (((hasDerivAt_id' t).const_mul m).add_const c)).congr_deriv (by ring)
  refine ⟨ea, eb, ?_, ?_⟩
  · rw [eq_div_iff (sub_pos.2 ab).ne']
    linarith
  · obtain ⟨t, ht, e⟩ := Arche.Lessons.Derivatives.MeanValue.rolle ab
      (f := fun u => s u - (m * u + c)) (hc.sub (by fun_prop))
      (fun t ht => (slope t ht).differentiableAt) (ea.trans eb.symm)
    rw [(slope t ht).deriv] at e
    exact ⟨t, ht, e ▸ slope t ht, sub_eq_zero.1 e⟩

/-- The claim `m7`. -/
theorem certificate :
    -- the comparison with the straight line that has the same values at `a` and `b`
    (∀ (a b : ℝ), a < b → ∀ s s' : ℝ → ℝ, ContinuousOn s (Icc a b) →
      (∀ t ∈ Ioo a b, HasDerivAt s (s' t) t) →
      -- there is exactly one such line
      (∃! l : ℝ × ℝ, l.1 * a + l.2 = s a ∧ l.1 * b + l.2 = s b) ∧
      (∀ m c : ℝ, m * a + c = s a → m * b + c = s b →
        s a - (m * a + c) = 0 ∧ s b - (m * b + c) = 0 ∧ m = (s b - s a) / (b - a) ∧
        ∃ t ∈ Ioo a b, HasDerivAt (fun u => s u - (m * u + c)) 0 t ∧ s' t = m) ∧
      -- a bound for all slopes is a bound for the average slope
      ∀ M : ℝ, (∀ t ∈ Ioo a b, s' t ≤ M) → (s b - s a) / (b - a) ≤ M) ∧
    -- the car: time in hours from the first camera, 10 km in 4 minutes
    (∀ s v : ℝ → ℝ, ContinuousOn s (Icc 0 (4 / 60)) →
      (∀ t ∈ Ioo (0 : ℝ) (4 / 60), HasDerivAt s (v t) t) → s 0 = 0 → s (4 / 60) = 10 →
      ∃ t ∈ Ioo (0 : ℝ) (4 / 60), v t = 150) := by
  have line : ∀ a b : ℝ, a < b → ∀ s : ℝ → ℝ,
      (s b - s a) / (b - a) * a + (s a - (s b - s a) / (b - a) * a) = s a ∧
      (s b - s a) / (b - a) * b + (s a - (s b - s a) / (b - a) * a) = s b := by
    intro a b ab s
    have := (sub_pos.2 ab).ne'
    exact ⟨by ring, by field_simp; ring⟩
  refine ⟨fun a b ab s s' hc hd => ⟨?_, compare a b ab s s' hc hd, ?_⟩, ?_⟩
  · refine ⟨(_, _), line a b ab s, ?_⟩
    rintro ⟨m, c⟩ ⟨ha, hb⟩
    have hm := (compare a b ab s s' hc hd m c ha hb).2.2.1
    simp only at ha
    rw [Prod.mk.injEq]
    exact ⟨hm, by rw [← hm]; linarith⟩
  · intro M hM
    obtain ⟨-, -, -, t, ht, -, e⟩ :=
      compare a b ab s s' hc hd _ _ (line a b ab s).1 (line a b ab s).2
    exact e ▸ hM t ht
  · intro s v hc hd h0 h1
    obtain ⟨-, -, -, t, ht, -, e⟩ :=
      compare 0 (4 / 60) (by norm_num) s v hc hd 150 0 (by rw [h0]; norm_num)
        (by rw [h1]; norm_num)
    exact ⟨t, ht, e⟩

end Arche.Developments.TwoCameras.Claim7

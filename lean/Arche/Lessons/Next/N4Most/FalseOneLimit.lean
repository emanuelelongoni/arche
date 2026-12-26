import Arche.Lessons.Next.N4Most.PointwiseLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational

/-! Two limits cannot be replaced by one: `1` at the fractions and `0` elsewhere. -/

open Set Filter Topology

namespace Arche.Lessons.Next.N4Most.FalseOneLimit

/-- The functions `f_{m,n}(x) = (cos (m! π x))^(2n)`. -/
noncomputable def f (m n : ℕ) (x : ℝ) : ℝ := Real.cos (m.factorial * Real.pi * x) ^ (2 * n)

open Classical in
/-- `g_m(x)` is `1` if `m! x` is an integer, and `0` if not. -/
noncomputable def g (m : ℕ) (x : ℝ) : ℝ := if ∃ z : ℤ, (m.factorial : ℝ) * x = z then 1 else 0

open Classical in
/-- The last limit: `1` at the rational numbers, `0` elsewhere. -/
noncomputable def limit (x : ℝ) : ℝ := if Irrational x then 0 else 1

lemma continuous_f (m n : ℕ) : Continuous (f m n) :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow _

/-- The limit for `n → ∞`. -/
lemma tendsto_f (m : ℕ) (x : ℝ) : Tendsto (fun n => f m n x) atTop (𝓝 (g m x)) := by
  unfold f g
  simp only [pow_mul]
  split_ifs with h
  · -- the cosine is `1` or `-1`
    obtain ⟨z, hz⟩ := h
    have e : Real.cos (m.factorial * Real.pi * x) ^ 2 = 1 := by
      have : (m.factorial : ℝ) * Real.pi * x = z * Real.pi := by rw [← hz]; ring
      rw [Real.cos_sq', this, Real.sin_int_mul_pi]; norm_num
    simp [e]
  · -- the square of the cosine is less than `1`
    refine tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) ?_
    have hs : Real.sin (m.factorial * Real.pi * x) ≠ 0 := by
      intro h0
      obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.1 h0
      refine h ⟨z, mul_right_cancel₀ Real.pi_ne_zero ?_⟩
      rw [hz]; ring
    rw [Real.cos_sq']
    have := sq_pos_of_ne_zero hs
    linarith

/-- The limit for `m → ∞`: `m! p/q` is an integer for all `m ≥ q`. -/
lemma tendsto_g (x : ℝ) : Tendsto (fun m => g m x) atTop (𝓝 (limit x)) := by
  unfold g limit
  split_ifs with h
  · -- for an irrational `x` the number `m! x` is never an integer
    refine tendsto_const_nhds.congr fun m => ?_
    rw [ite_eq_right]
    rintro ⟨z, hz⟩
    exact (h.natCast_mul m.factorial_ne_zero).ne_int z hz
  · obtain ⟨r, rfl⟩ := not_not.1 h
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨r.den, fun m hm => ?_⟩)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial r.den_pos hm
    have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    refine (ite_eq_left ⟨c * r.num, ?_⟩).symm
    rw [hc, Rat.cast_def]
    push_cast
    field_simp

/-- Each interval contains rational and irrational numbers, so the last limit is continuous at no point. -/
lemma not_continuousAt (x : ℝ) : ¬ ContinuousAt limit x := by
  intro h
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 h (1 / 2) (by norm_num)
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show x < x + δ by linarith)
  obtain ⟨s, hs, h3, h4⟩ := exists_irrational_btwn (show x < x + δ by linarith)
  have a := hc (x := (r : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have b := hc (x := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have er : limit (r : ℝ) = 1 := ite_eq_right (Rat.not_irrational r)
  have es : limit s = 0 := ite_eq_left hs
  rw [er, Real.dist_eq, abs_lt] at a
  rw [es, Real.dist_eq, abs_lt] at b
  linarith [a.1, a.2, b.1, b.2]

/-- Certifies `top.most.false-one-limit.witness`: the functions `(cos (m! π x))^(2n)` are continuous, the
limit for `n → ∞` is `1` where `m! x` is an integer and `0` elsewhere, the limit of these for `m → ∞` is `1` at
the rational and `0` at the irrational numbers. This function is continuous at no point and is not a limit of
continuous functions. So the claim is false. -/
theorem false_one_limit :
    ((∀ m n, Continuous (f m n)) ∧ (∀ m x, Tendsto (fun n => f m n x) atTop (𝓝 (g m x))) ∧
      (∀ x, Tendsto (fun m => g m x) atTop (𝓝 (limit x))) ∧ (∀ x, ¬ ContinuousAt limit x) ∧
      ¬ ∃ h : ℕ → ℝ → ℝ, (∀ k, Continuous (h k)) ∧ ∀ x, Tendsto (fun k => h k x) atTop (𝓝 (limit x))) ∧
    ¬ ∀ (F : ℕ → ℕ → ℝ → ℝ) (G : ℕ → ℝ → ℝ) (L : ℝ → ℝ), (∀ m ≥ 1, ∀ n ≥ 1, Continuous (F m n)) →
      (∀ m ≥ 1, ∀ x, Tendsto (fun n => F m n x) atTop (𝓝 (G m x))) →
      (∀ x, Tendsto (fun m => G m x) atTop (𝓝 (L x))) →
      ∃ h : ℕ → ℝ → ℝ, (∀ k, Continuous (h k)) ∧ ∀ x, Tendsto (fun k => h k x) atTop (𝓝 (L x)) := by
  have no : ¬ ∃ h : ℕ → ℝ → ℝ, (∀ k, Continuous (h k)) ∧
      ∀ x, Tendsto (fun k => h k x) atTop (𝓝 (limit x)) := by
    rintro ⟨h, hc, hl⟩
    obtain ⟨x, -, hx⟩ := (PointwiseLimit.of_sequence hc hl).2 univ isOpen_univ univ_nonempty
    exact not_continuousAt x hx
  exact ⟨⟨continuous_f, tendsto_f, tendsto_g, not_continuousAt, no⟩, fun H =>
    no (H f g limit (fun m _ n _ => continuous_f m n) (fun m _ => tendsto_f m) tendsto_g)⟩

end Arche.Lessons.Next.N4Most.FalseOneLimit

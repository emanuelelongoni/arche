import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Tactic

/-!
# A holomorphic function in a strip

Step 3 of `ana.interpolation.stein.proof`: the Gaussian factor and the three-lines theorem.
Auxiliary lemmas for `Stein.lean`.
-/

open Set Filter Topology Complex
noncomputable section
namespace Arche.Lessons.Interpolation.SteinStrip
/-- The strip `0 ≤ Re z ≤ 1`. -/
def strip : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1}

/-- The interior of the strip. -/
def openStrip : Set ℂ := {z | 0 < z.re ∧ z.re < 1}

/-- Continuous on the strip, holomorphic inside, at most `C e^{C |Im z|}` for some `C`. -/
def Good (F : ℂ → ℂ) : Prop :=
  ContinuousOn F strip ∧ DifferentiableOn ℂ F openStrip ∧
    ∃ C : ℝ, ∀ z ∈ strip, ‖F z‖ ≤ C * Real.exp (C * |z.im|)

/-! ### Calculus of good functions -/

lemma zero_mem_strip : (0 : ℂ) ∈ strip := by simp [strip]

lemma Good.nonneg {F : ℂ → ℂ} {C : ℝ} (h : ∀ z ∈ strip, ‖F z‖ ≤ C * Real.exp (C * |z.im|)) :
    0 ≤ C := by simpa using (norm_nonneg _).trans (h 0 zero_mem_strip)

lemma Good.zero : Good fun _ => 0 :=
  ⟨continuousOn_const, differentiableOn_const _, 0, fun z _ => by simp⟩

lemma Good.add {F G : ℂ → ℂ} (hF : Good F) (hG : Good G) : Good fun z => F z + G z := by
  obtain ⟨c1, d1, C, hC⟩ := hF
  obtain ⟨c2, d2, D, hD⟩ := hG
  have hC0 := Good.nonneg hC
  have hD0 := Good.nonneg hD
  refine ⟨c1.add c2, d1.add d2, C + D, fun z hz => ?_⟩
  calc _ ≤ C * Real.exp (C * |z.im|) + D * Real.exp (D * |z.im|) :=
        (norm_add_le _ _).trans (add_le_add (hC z hz) (hD z hz))
    _ ≤ C * Real.exp ((C + D) * |z.im|) + D * Real.exp ((C + D) * |z.im|) := by
        gcongr <;> linarith
    _ = _ := by ring

lemma Good.sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} (h : ∀ i ∈ s, Good (F i)) :
    Good fun z => ∑ i ∈ s, F i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A factor that is holomorphic and bounded on the strip. -/
lemma Good.mul {F g : ℂ → ℂ} (hF : Good F) (hg : Differentiable ℂ g) {D : ℝ}
    (hD : ∀ z ∈ strip, ‖g z‖ ≤ D) : Good fun z => g z * F z := by
  obtain ⟨c1, d1, C, hC⟩ := hF
  have hC0 := Good.nonneg hC
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 zero_mem_strip)
  refine ⟨hg.continuous.continuousOn.mul c1, hg.differentiableOn.mul d1, D * C + C, fun z hz => ?_⟩
  calc ‖g z * F z‖ ≤ D * (C * Real.exp (C * |z.im|)) := by
        rw [norm_mul]; exact mul_le_mul (hD z hz) (hC z hz) (norm_nonneg _) hD0
    _ = (D * C) * Real.exp (C * |z.im|) := by ring
    _ ≤ (D * C + C) * Real.exp ((D * C + C) * |z.im|) := by
        have : 0 ≤ D * C := by positivity
        gcongr <;> linarith

/-! ### Step 3: the growth -/

/-- Step 3: the factor `exp (ε (z² - θ²))` and the three-lines theorem. -/
lemma growth_eps {F : ℂ → ℂ} (hF : Good F) {M₀ M₁ a θ ε : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (hθ : 0 < θ) (hθ' : θ < 1) (hε : 0 < ε)
    (h₀ : ∀ y : ℝ, ‖F (y * I)‖ ≤ M₀ * Real.exp (a * |y|))
    (h₁ : ∀ y : ℝ, ‖F (1 + y * I)‖ ≤ M₁ * Real.exp (a * |y|)) :
    ‖F θ‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * Real.exp (a ^ 2 / (4 * ε) + ε * θ - ε * θ ^ 2) := by
  obtain ⟨hc, hd, C, hC⟩ := hF
  have hC0 := Good.nonneg hC
  set G : ℂ → ℂ := fun z => exp (ε * (z ^ 2 - θ ^ 2)) * F z with hG
  have hnorm : ∀ z : ℂ, ‖G z‖ = Real.exp (ε * (z.re ^ 2 - z.im ^ 2 - θ ^ 2)) * ‖F z‖ := by
    intro z
    rw [hG]; beta_reduce
    rw [norm_mul, norm_exp]
    congr 2
    have : (ε : ℂ) * (z ^ 2 - θ ^ 2) = ((ε : ℝ) : ℂ) * (z ^ 2 - ((θ ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [this, re_ofReal_mul, sub_re, ofReal_re, pow_two z, mul_re]; ring
  have hsq : ∀ b y : ℝ, b * |y| - ε * y ^ 2 ≤ b ^ 2 / (4 * ε) := by
    intro b y
    rw [le_div_iff₀ (by positivity), ← sq_abs y]
    nlinarith [sq_nonneg (b - 2 * ε * |y|)]
  have hclosure : closure (HadamardThreeLines.verticalStrip 0 1) ⊆ strip :=
    closure_minimal (fun z (hz : z.re ∈ Ioo (0 : ℝ) 1) => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_re continuous_const))
  have hdiff : DiffContOnCl ℂ G (HadamardThreeLines.verticalStrip 0 1) := by
    have he : Differentiable ℂ fun z : ℂ => exp (ε * (z ^ 2 - θ ^ 2)) := by fun_prop
    exact ⟨he.differentiableOn.mul (hd.mono fun z (hz : z.re ∈ Ioo (0 : ℝ) 1) => ⟨hz.1, hz.2⟩),
      (he.continuous.continuousOn.mul hc).mono hclosure⟩
  -- `G` is bounded on the strip
  have hbdd : BddAbove ((norm ∘ G) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨C * Real.exp (ε + C ^ 2 / (4 * ε)), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz : z.re ∈ Icc (0 : ℝ) 1 := hz
    simp only [Function.comp, hnorm]
    calc _ ≤ Real.exp (ε * (z.re ^ 2 - z.im ^ 2 - θ ^ 2)) * (C * Real.exp (C * |z.im|)) := by
          gcongr; exact hC z ⟨hz.1, hz.2⟩
      _ = C * Real.exp (ε * (z.re ^ 2 - z.im ^ 2 - θ ^ 2) + C * |z.im|) := by
          rw [Real.exp_add]; ring
      _ ≤ _ := by
          have h1 : z.re ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
          have h2 := hsq C z.im
          have h3 : ε * (z.re ^ 2 - θ ^ 2) ≤ ε * 1 := by gcongr; nlinarith [sq_nonneg θ]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC0
  have key := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (z := (θ : ℂ))
    (a := M₀ * Real.exp (a ^ 2 / (4 * ε) - ε * θ ^ 2))
    (b := M₁ * Real.exp (a ^ 2 / (4 * ε) + ε - ε * θ ^ 2)) zero_lt_one
    (by simp [HadamardThreeLines.verticalClosedStrip, hθ.le, hθ'.le]) hdiff hbdd
    (fun z hz => by
      have hz : z.re = 0 := hz
      have hze : z = z.im * I := by apply Complex.ext <;> simp [hz]
      have h1 := h₀ z.im
      rw [← hze] at h1
      rw [hnorm, hz]
      calc _ ≤ Real.exp (ε * (0 ^ 2 - z.im ^ 2 - θ ^ 2)) * (M₀ * Real.exp (a * |z.im|)) := by gcongr
        _ = M₀ * Real.exp ((a * |z.im| - ε * z.im ^ 2) - ε * θ ^ 2) := by
            rw [show (a * |z.im| - ε * z.im ^ 2) - ε * θ ^ 2 =
              ε * (0 ^ 2 - z.im ^ 2 - θ ^ 2) + a * |z.im| by ring, Real.exp_add]; ring
        _ ≤ _ := by gcongr; exact hsq a z.im)
    (fun z hz => by
      have hz : z.re = 1 := hz
      have hze : z = 1 + z.im * I := by apply Complex.ext <;> simp [hz]
      have h1 := h₁ z.im
      rw [← hze] at h1
      rw [hnorm, hz]
      calc _ ≤ Real.exp (ε * (1 ^ 2 - z.im ^ 2 - θ ^ 2)) * (M₁ * Real.exp (a * |z.im|)) := by gcongr
        _ = M₁ * Real.exp ((a * |z.im| - ε * z.im ^ 2) + ε - ε * θ ^ 2) := by
            rw [show (a * |z.im| - ε * z.im ^ 2) + ε - ε * θ ^ 2 =
              ε * (1 ^ 2 - z.im ^ 2 - θ ^ 2) + a * |z.im| by ring, Real.exp_add]; ring
        _ ≤ _ := by gcongr; exact hsq a z.im)
  have hGθ : G θ = F θ := by simp [hG]
  rw [hGθ] at key
  simp only [ofReal_re, sub_zero, div_one] at key
  refine key.trans (le_of_eq ?_)
  rw [Real.mul_rpow hM₀.le (Real.exp_pos _).le, Real.mul_rpow hM₁.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  rw [show a ^ 2 / (4 * ε) + ε * θ - ε * θ ^ 2 = (a ^ 2 / (4 * ε) - ε * θ ^ 2) * (1 - θ) +
    (a ^ 2 / (4 * ε) + ε - ε * θ ^ 2) * θ by ring, Real.exp_add]
  ring

/-- Step 3 with the best `ε`. -/
lemma growth {F : ℂ → ℂ} (hF : Good F) {M₀ M₁ a θ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (ha : 0 ≤ a) (hθ : 0 < θ) (hθ' : θ < 1)
    (h₀ : ∀ y : ℝ, ‖F (y * I)‖ ≤ M₀ * Real.exp (a * |y|))
    (h₁ : ∀ y : ℝ, ‖F (1 + y * I)‖ ≤ M₁ * Real.exp (a * |y|)) :
    ‖F θ‖ ≤ Real.exp (a * √(θ * (1 - θ))) * M₀ ^ (1 - θ) * M₁ ^ θ := by
  have hpos : 0 < θ * (1 - θ) := mul_pos hθ (by linarith)
  have hs : √(θ * (1 - θ)) ^ 2 = θ * (1 - θ) := Real.sq_sqrt hpos.le
  have hs0 : 0 < √(θ * (1 - θ)) := Real.sqrt_pos.mpr hpos
  rcases ha.eq_or_lt with rfl | ha
  · -- `a = 0`: let `ε → 0`
    have hlim : Tendsto (fun ε : ℝ => M₀ ^ (1 - θ) * M₁ ^ θ *
        Real.exp (0 ^ 2 / (4 * ε) + ε * θ - ε * θ ^ 2)) (𝓝[>] 0)
        (𝓝 (M₀ ^ (1 - θ) * M₁ ^ θ * Real.exp 0)) := by
      have : Continuous fun ε : ℝ => M₀ ^ (1 - θ) * M₁ ^ θ * Real.exp (ε * θ - ε * θ ^ 2) := by
        fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h
    have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε =>
      growth_eps hF hM₀ hM₁ hθ hθ' hε h₀ h₁)
    simpa using this
  · refine (growth_eps hF hM₀ hM₁ hθ hθ' (ε := a / (2 * √(θ * (1 - θ)))) (by positivity) h₀ h₁).trans
      (le_of_eq ?_)
    have : a ^ 2 / (4 * (a / (2 * √(θ * (1 - θ))))) + a / (2 * √(θ * (1 - θ))) * θ -
        a / (2 * √(θ * (1 - θ))) * θ ^ 2 = a * √(θ * (1 - θ)) := by
      set s := √(θ * (1 - θ)) with hsdef
      have h1 : a ^ 2 / (4 * (a / (2 * s))) = a * s / 2 := by field_simp; ring
      have h2 : a / (2 * s) * θ - a / (2 * s) * θ ^ 2 = a / (2 * s) * s ^ 2 := by rw [hs]; ring
      have h3 : a / (2 * s) * s ^ 2 = a * s / 2 := by field_simp
      rw [h1, add_sub_assoc, h2, h3]; ring
    rw [this]; ring

end Arche.Lessons.Interpolation.SteinStrip

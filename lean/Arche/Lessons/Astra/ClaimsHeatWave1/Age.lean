import Mathlib
namespace Arche.Lessons.Astra.ClaimsHeatWave1.Age
open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section

def K (t x : ℝ) := (√(4*π*t))⁻¹ * exp (-x^2/(4*t))
def heat (f : ℝ → ℝ) (t x : ℝ) := ∫ y, K t (x-y) * f y
def mass (f : ℝ → ℝ) := ∫ x, f x
def center (f : ℝ → ℝ) := (∫ x, x*f x) / mass f
def spread (f : ℝ → ℝ) := (∫ x, (x-center f)^2 * f x) / mass f

variable {t : ℝ} {f : ℝ → ℝ}

lemma weighted (hf : Continuous f) (hs : HasCompactSupport f) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun y => g y * f y) := (hg.mul hf).integrable_of_hasCompactSupport hs.mul_left

lemma kernel (ht : 0 < t) (y x : ℝ) :
    K t (x-y) = gaussianPDFReal y ⟨2*t, by positivity⟩ x := by
  change K t (x-y) = (√(2*π*(2*t)))⁻¹ * exp (-(x-y)^2/(2*(2*t)))
  unfold K
  ring_nf

lemma moment (ht : 0 < t) (y c : ℝ) :
    (∫ x, (x-c)^2 * K t (x-y)) = (y-c)^2 + 2*t := by
  let v : ℝ≥0 := ⟨2*t, by positivity⟩
  have hv : v ≠ 0 := by exact (show (0:ℝ) < 2*t by positivity).ne' ∘ congrArg NNReal.toReal
  have hm : MemLp (fun x : ℝ => x) 2 (gaussianReal y v) := memLp_id_gaussianReal' 2 (by norm_num)
  have he := variance_eq_sub (hm.sub (memLp_const c))
  change Var[fun x => x-c; gaussianReal y v] =
    (∫ x, (x-c)^2 ∂gaussianReal y v) - (∫ x, x-c ∂gaussianReal y v)^2 at he
  rw [variance_sub_const hm.aestronglyMeasurable, variance_fun_id_gaussianReal,
    integral_sub (hm.integrable (by norm_num)) (integrable_const c),
    integral_id_gaussianReal,integral_const,probReal_univ,one_smul,
    integral_gaussianReal_eq_integral_smul hv] at he
  change 2*t = (∫ x, gaussianPDFReal y v x * (x-c)^2) - _ at he
  simp_rw [kernel ht, mul_comm ((_-c)^2)]
  exact (sub_eq_iff_eq_add'.mp he.symm)

lemma transfer (ht : 0 < t) (hf : Continuous f) (hs : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (g G : ℝ → ℝ) (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hG : Continuous G) (hG0 : ∀ y, 0 < G y)
    (h : ∀ y, (∫ x, g x * K t (x-y)) = G y) :
    Integrable (fun x => g x * heat f t x) ∧
      (∫ x, g x * heat f t x) = ∫ y, G y * f y := by
  let F := fun x y => g x * (K t (x-y) * f y)
  have eq (y : ℝ) : (∫ x, F x y) = G y * f y := by
    unfold F
    simp_rw [← mul_assoc, integral_mul_const, h]
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hcont : Continuous (Function.uncurry F) := by unfold F Function.uncurry K; fun_prop
    refine (integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · apply Filter.Eventually.of_forall
      intro y
      have h1 : Integrable (fun x => g x * K t (x-y)) := by
        by_contra hn'
        exact (hG0 y).ne' ((h y).symm.trans (integral_undef hn'))
      simpa only [Function.uncurry,F,mul_assoc] using h1.mul_const (f y)
    · have hp (x y : ℝ) : 0 ≤ F x y := by
        unfold F K
        have := hg0 x
        have := hn y
        positivity
      simp only [Function.uncurry,Real.norm_of_nonneg (hp _ _),eq]
      exact weighted hf hs G hG
  have hf' (x : ℝ) : g x * heat f t x = ∫ y, F x y := by rw [heat,← integral_const_mul]
  simp_rw [hf']
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  simp_rw [eq]

lemma first (g : ℝ → ℝ) (hi : Integrable g)
    (hs : ∀ c : ℝ, Integrable (fun x => (x-c)^2*g x)) :
    (∫ x, x*g x) = ((∫ x, (x-0)^2*g x) - (∫ x, (x-1)^2*g x) + mass g)/2 := by
  have hi' : Integrable (fun x : ℝ => (x-0)^2*g x - (x-1)^2*g x) := (hs 0).sub (hs 1)
  rw [mass, ← integral_sub (hs 0) (hs 1), ← integral_add hi' hi, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem certificate (hf : Continuous f) (hs : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (hm : 0 < mass f) (ht : 0 < t) :
    mass (heat f t) = mass f ∧ center (heat f t) = center f ∧
    spread (heat f t) = spread f + 2*t ∧ 2*t ≤ spread (heat f t) := by
  have h1 (y : ℝ) : (∫ x, 1 * K t (x-y)) = 1 := by
    simp_rw [one_mul,kernel ht]
    exact integral_gaussianPDFReal_eq_one y (by
      intro e
      have he : 2*t = 0 := congrArg NNReal.toReal e
      linarith)
  have m := transfer ht hf hs hn (fun _ => 1) (fun _ => 1) continuous_const
    (fun _ => zero_le_one) continuous_const (fun _ => zero_lt_one) h1
  simp only [one_mul] at m
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hs
  have hsq (c : ℝ) := weighted hf hs (fun x => (x-c)^2) (by fun_prop)
  have q (c : ℝ) := transfer ht hf hs hn (fun x => (x-c)^2) (fun y => (y-c)^2+2*t)
    (by fun_prop) (fun _ => sq_nonneg _) (by fun_prop) (fun _ => by positivity)
    (fun y => moment ht y c)
  have eq (c : ℝ) : (∫ x, (x-c)^2*heat f t x) = (∫ x, (x-c)^2*f x) + 2*t*mass f := by
    rw [(q c).2]
    simp_rw [add_mul]
    rw [integral_add (hsq c) (hi.const_mul (2*t)),integral_const_mul]
    rfl
  have hm' : mass (heat f t) = mass f := m.2
  have hc : center (heat f t) = center f := by
    rw [center, center, first _ m.1 (fun c => (q c).1),first f hi hsq,eq,eq,hm']
    ring
  have hv : spread (heat f t) = spread f + 2*t := by
    rw [spread,spread,hc,eq,hm']
    field_simp
  refine ⟨hm',hc,hv,?_⟩
  rw [hv]
  exact le_add_of_nonneg_left (div_nonneg (integral_nonneg fun x => mul_nonneg
    (sq_nonneg _) (hn x)) hm.le)

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Age

import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Rotate

/-! Differentiate invariant integrals and transfer the angular operator between factors. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Skew

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared
open MvPolynomial Rotate

variable {i j : Fin 3}

lemma total {α : Type} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f g : ℝ → α → ℂ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ x t, HasDerivAt (fun r => f r x) (g t x) t)
    (k : ℂ) (he : ∀ t, (∫ x, f t x ∂μ) = k) :
    (∫ x, g 0 x ∂μ) = 0 := by
  have sliced (u : ℝ → α → ℂ) (hu : Continuous (Function.uncurry u)) (r : ℝ) :
      Continuous (u r) := by
    simpa only [Function.comp_def, Function.uncurry] using
      hu.comp (show Continuous (fun x : α => (r,x)) from continuous_const.prodMk continuous_id)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod
    (isCompact_univ (X := α))).exists_bound_of_continuousOn hg.continuousOn
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (μ := μ) (F' := g) (bound := fun _ => B)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (.of_forall fun r => (sliced f hf r).aestronglyMeasurable)
    ((sliced f hf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (sliced g hg 0).aestronglyMeasurable
    (.of_forall fun x r hr => hB (r,x) ⟨hr,mem_univ _⟩)
    (integrable_const _) (.of_forall fun x r _ => hd x r)).2
  simp_rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

lemma zero (h : i ≠ j) (p : Poly) : (∫ x, value (L i j p) x ∂σ) = 0 := by
  let F (p : Poly) (r : ℝ) (x : S) := ev (turn i j r x.val) p
  have hc (p : Poly) : Continuous (Function.uncurry (F p)) := (ev_cont p).comp (turn_cont i j)
  have he := total σ (F p) (F (L i j p)) (hc _) (hc _) (fun x r => differentiate i j h p x.val r)
    (∫ x, value p x ∂σ) (fun r => invariant i j h r p)
  simpa only [F, turn_zero, value] using he

lemma int (p q : Poly) : Integrable (fun x => value p x * value q x) σ :=
  ((value_cont _).mul (value_cont _)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma skew (h : i ≠ j) (p q : Poly) :
    (∫ x, value (L i j p) x * value q x ∂σ) = -(∫ x, value p x * value (L i j q) x ∂σ) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add (int _ _) (int _ _), ← zero h (p*q)]
  apply integral_congr_ae
  filter_upwards with x
  rw [show L i j (p * q) = L i j p * q + p * L i j q by unfold L; rw [pderiv_mul,pderiv_mul]; ring]
  simp [value]

lemma twice (h : i ≠ j) (p q : Poly) :
    (∫ x, value (L i j (L i j p)) x * value q x ∂σ) =
      ∫ x, value p x * value (L i j (L i j q)) x ∂σ := by
  rw [skew h, skew h, neg_neg]

lemma adjoint (p q : Poly) :
    (∫ x, value (angular p) x * value q x ∂σ) =
      ∫ x, value p x * value (angular q) x ∂σ := by
  have a (p q : Poly) (x : S) : value (p+q) x = value p x + value q x := by simp [value]
  have left (r s : Poly) : (∫ x, value (r+s) x * value q x ∂σ) =
      (∫ x, value r x * value q x ∂σ) + ∫ x, value s x * value q x ∂σ := by
    simp_rw [a, add_mul]
    exact integral_add (int _ _) (int _ _)
  have right (r s : Poly) : (∫ x, value p x * value (r+s) x ∂σ) =
      (∫ x, value p x * value r x ∂σ) + ∫ x, value p x * value s x ∂σ := by
    simp_rw [a, mul_add]
    exact integral_add (int _ _) (int _ _)
  rw [angular, angular, left, left, right, right,
    twice (show (0:Fin 3) ≠ 1 by decide), twice (show (0:Fin 3) ≠ 2 by decide),
    twice (show (1:Fin 3) ≠ 2 by decide)]

theorem orthogonal {m n : ℕ} {f g : S → ℂ} (hf : Eigen m f) (hg : Eigen n g) (hne : m ≠ n) :
    (∫ x, f x * g x ∂σ) = 0 := by
  obtain ⟨p, rfl, hp⟩ := hf
  obtain ⟨q, rfl, hq⟩ := hg
  have he := adjoint p q
  simp_rw [hp, hq, mul_assoc, mul_left_comm (value p _) (-((n:ℂ) * (n+1))), integral_const_mul] at he
  have hn : (m:ℂ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hs : (m:ℂ) + n + 1 ≠ 0 := by
    have := show m + n + 1 ≠ 0 by omega
    exact_mod_cast this
  apply (mul_eq_zero.mp (show ((m:ℂ) - n) * ((m:ℂ)+n+1) *
      (∫ x, value p x * value q x ∂σ) = 0 from by linear_combination -he)).resolve_left
  exact mul_ne_zero hn hs

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Skew

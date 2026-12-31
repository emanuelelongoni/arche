import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Obstruction
import Mathlib.Analysis.Complex.TaylorSeries

/-! A rational special value, a continuous real branch, and a single
holomorphic branch on the full disc of radius four. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Forbidden

open Set Metric Filter Topology Polynomial
open Shared Transport
open Arche.Lessons.Next.N3Radicals.Star

def quintic (t x : ℂ) := x ^ 5 - 5 * x + t = 0

lemma noFormula : ¬ Solves univ quintic := by
  unfold quintic
  simpa using Obstruction.impossible (n := 5) (by decide) univ

lemma equation (t x : ℂ) : quintic t x ↔ poly 5 x = t := by
  rw [← root, root_iff]
  norm_num [quintic]

/-! ### Real parameters -/

lemma real_solution {t : ℝ} (ht : 5 ≤ t) : ∃ x, g 5 x = t := by
  have large : 6 ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) ht 4
    linarith
  have endpts : t ∈ Icc (g 5 (-1)) (g 5 (-t)) := by
    constructor
    · norm_num [g]
      linarith
    · norm_num [g]
      nlinarith [mul_le_mul_of_nonneg_right large (by linarith : 0 ≤ t)]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc' (show -t ≤ (-1 : ℝ) by linarith)
    g_continuous.continuousOn endpts
  exact ⟨x, hx⟩

lemma negative {t x : ℝ} (ht : 5 ≤ t) (hx : g 5 x = t) : x < -1 := by
  by_contra! h
  rcases le_total x 0 with l | l
  · have le : (-x) ^ 5 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    norm_num [g] at hx
    linarith
  have high : g 5 1 < t := by norm_num [g]; linarith
  rcases le_total x 1 with j | j
  · exact high.not_ge (hx ▸ (g_mono (n := 5) (by decide)).monotoneOn
      ⟨l, j⟩ (right_mem_Icc.mpr zero_le_one) j)
  · exact high.not_ge (hx ▸ (g_anti (n := 5) (by decide)).antitoneOn self_mem_Ici j j)

lemma real_unique {t x y : ℝ} (ht : 5 ≤ t) (hx : g 5 x = t) (hy : g 5 y = t) : x = y := by
  have hx' : -x ∈ Ici (1 : ℝ) := by rw [mem_Ici]; linarith [negative ht hx]
  have hy' : -y ∈ Ici (1 : ℝ) := by rw [mem_Ici]; linarith [negative ht hy]
  have eq : g 5 (-x) = g 5 (-y) := by
    unfold g at hx hy ⊢
    linear_combination hy - hx
  exact neg_injective ((g_anti (by decide : 2 ≤ 5)).injOn hx' hy' eq)

lemma real_branch : ∃ x : ℝ → ℝ, ContinuousOn x (Ici 5) ∧
    ∀ t ≥ 5, x t ^ 5 - 5 * x t + t = 0 ∧ ∀ y : ℝ, y ^ 5 - 5 * y + t = 0 → y = x t := by
  have ex (t : ℝ) : ∃ x, 5 ≤ t → g 5 x = t := by
    by_cases h : 5 ≤ t
    · obtain ⟨x, e⟩ := real_solution h
      exact ⟨x, fun _ => e⟩
    · exact ⟨0, fun t => (h t).elim⟩
  choose x hx using ex
  refine ⟨x, fun t ht => ?_, fun t ht => ?_⟩
  · have ana : AnalyticAt ℝ (g 5) (x t) :=
      (analyticAt_const.mul analyticAt_id).sub (analyticAt_id.pow 5)
    have nz : deriv (g 5) (x t) ≠ 0 := by
      have gt := one_lt_pow₀ (show 1 < -x t by linarith [negative ht (hx t ht)])
        (by decide : 4 ≠ 0)
      rw [g_deriv]
      norm_num
      nlinarith
    let L := HasStrictDerivAt.localInverse _ _ _ ana.hasStrictDerivAt nz
    have e : L t = x t := by
      exact (congrArg L (hx t ht).symm).trans
        (ana.hasStrictDerivAt.eventually_left_inverse nz).self_of_nhds
    have c : ContinuousAt L t := by
      rw [← hx t ht]; exact (ana.hasStrictDerivAt.to_localInverse nz).hasDerivAt.continuousAt
    have loc : ∀ᶠ u in 𝓝 t, g 5 (L u) = u := by
      rw [← hx t ht]; exact ana.hasStrictDerivAt.eventually_right_inverse nz
    refine c.continuousWithinAt.congr_of_eventuallyEq ?_ e.symm
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [loc] with u hu h
    exact real_unique h (hx u h) hu
  · have h := hx t ht
    norm_num [g] at h
    refine ⟨by linarith, fun y hy => real_unique ht ?_ (hx t ht)⟩
    norm_num [g]
    linarith

/-! ### The disc in the complex plane -/

def D : Set ℂ := ball 0 4

lemma safe {t : ℂ} (ht : t ∈ D) : t ∈ B 5 := by
  have small : ‖t‖ < 4 := by simpa [D] using ht
  have bound := pow_lt_pow_left₀ small (norm_nonneg t) (by decide : 4 ≠ 0)
  intro e
  have h := congrArg (fun z : ℂ => ‖z‖) (show t ^ (5 - 1 : ℕ) = ((5 : ℕ) - 1 : ℂ) ^ (5 - 1 : ℕ) from e)
  norm_num [norm_pow] at h bound
  exact bound.ne h

lemma covering : IsCoveringMapOn (poly 5) D := by
  let P : ℂ[X] := C (5 : ℂ) * X - X ^ 5
  have idP : P.eval = poly 5 := by ext x; simp [P, poly]
  rw [← idP]
  apply P.isCoveringMapOn_eval.mono
  rintro t ht ⟨x, hx, rfl⟩
  have eq : poly 5 x = P.eval x := congrFun idP.symm x
  apply regular (by decide : 2 ≤ 5) (safe ht) (root.mpr eq)
  rw [← idP]
  exact (P.hasDerivAt x).deriv.trans hx

lemma analytic_inverse {x : Fn} {t : ℂ} (ht : t ∈ D) (c : ContinuousAt x t)
    (inv : ∀ᶠ z in 𝓝 t, poly 5 (x z) = z) : AnalyticAt ℂ x t := by
  have e := inv.self_of_nhds
  have nz := regular (by decide : 2 ≤ 5) (safe ht) (root.mpr e)
  have an := analytic 5 (x t)
  have h := an.analyticAt_localInverse nz
  rw [e] at h
  refine h.congr ?_
  filter_upwards [c.eventually (an.hasStrictDerivAt.eventually_left_inverse nz), inv] with z hz eq
  rwa [eq] at hz

lemma series_branch : ∃ (x : Fn) (c : ℕ → ℂ), x 0 = 0 ∧ DifferentiableOn ℂ x D ∧
    (∀ t ∈ D, quintic t (x t) ∧ HasSum (fun n => c n * t ^ n) (x t)) ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), x (poly 5 z) = z) := by
  have zero : (0 : ℂ) ∈ D := mem_ball_self (by norm_num)
  have op : IsOpen D := isOpen_ball
  have : ContractibleSpace D := (convex_ball (0 : ℂ) 4).contractibleSpace ⟨0, zero⟩
  have : LocallyPathConnectedSpace D := op.locallyPathConnectedSpace
  obtain ⟨u, ⟨u₀, hu⟩, -⟩ := covering.existsUnique_continuousMap_lifts
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(D, ℂ)) (a₀ := ⟨0, zero⟩) (e₀ := 0)
    (show poly 5 0 = 0 by norm_num [poly]) (fun z => z.2)
  classical
  let x : Fn := fun z => if h : z ∈ D then u ⟨z, h⟩ else 0
  have x₀ : x 0 = 0 := by simpa [x, zero] using u₀
  have c : ContinuousOn x D := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert u.continuous using 1
    ext z; simp [x]
  have eq (z) (hz : z ∈ D) : poly 5 (x z) = z := by
    simpa [x, hz] using congrFun hu ⟨z, hz⟩
  have inv (z) (hz : z ∈ D) : ∀ᶠ w in 𝓝 z, poly 5 (x w) = w :=
    (op.eventually_mem hz).mono eq
  have an (z) (hz : z ∈ D) := analytic_inverse hz (c.continuousAt (op.mem_nhds hz)) (inv z hz)
  have hd : DifferentiableOn ℂ x D := fun z hz => (an z hz).differentiableAt.differentiableWithinAt
  refine ⟨x, fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n x 0, x₀, hd, fun t ht =>
    ⟨(equation _ _).mpr (eq t ht), ?_⟩, ?_⟩
  · apply (Complex.hasSum_taylorSeries_on_ball hd ht).congr_fun
    intro n
    simp only [sub_zero, smul_eq_mul]
    ring
  · have p₀ : poly 5 0 = 0 := by norm_num [poly]
    have T : Tendsto (poly 5) (𝓝 0) (𝓝 0) := by
      simpa only [p₀] using (analytic 5 0).continuousAt.tendsto
    have C : ContinuousAt (x ∘ poly 5) 0 :=
      ContinuousAt.comp (f := poly 5) (g := x)
        (by rw [p₀]; exact (an 0 zero).continuousAt) (analytic 5 0).continuousAt
    apply inverse_unique (P := poly 5) (f := x ∘ poly 5) (g := id) C continuousAt_id
      (analytic _ _)
    · simp [p₀, x₀, slope]
    · simp [p₀, x₀]
    · exact T.eventually (inv 0 zero)

/-- Even agreement on a one-sided real interval would give a disc. -/
lemma noReal {t : ℝ} {f : Fn} (h : Built univ (t : ℂ) f)
    (e : ∀ᶠ u : ℝ in 𝓝[>] t, quintic (u : ℂ) (f u)) : False := by
  have T : Tendsto Complex.ofReal (𝓝[>] t) (𝓝[≠] (t : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.continuousWithinAt,
      eventually_mem_nhdsWithin.mono fun u hu => fun eq =>
        (ne_of_gt hu) (Complex.ofReal_injective eq)⟩
  have an := (Transport.analytic 5 (f t)).comp h.hol
  have fr : ∃ᶠ z in 𝓝[≠] (t : ℂ), (poly 5 ∘ f) z = id z :=
    T.frequently ((e.mono fun u hu => (equation _ _).mp hu).frequently)
  have E := (an.frequently_eq_iff_eventually_eq analyticAt_id).mp fr
  exact noFormula (h.solves (E.mono fun z ez => (equation _ _).mpr ez))

theorem whatIsForbidden :
    quintic 4 ((1 : ℚ) : ℂ) ∧
    (∀ f : Fn, (∀ᶠ t in 𝓝 (0 : ℂ), poly 5 (f t) = t) → ¬ Built univ 0 f) ∧
    (∃ x : ℝ → ℝ, ContinuousOn x (Ici 5) ∧
      ∀ t ≥ 5, x t ^ 5 - 5 * x t + t = 0 ∧ ∀ y : ℝ, y ^ 5 - 5 * y + t = 0 → y = x t) ∧
    (∀ (t : ℝ) (f : Fn), Built univ (t : ℂ) f → ¬ ∀ᶠ u : ℝ in 𝓝[>] t, quintic (u : ℂ) (f u)) ∧
    (∀ t ∈ D, {x | quintic t x}.ncard = 5) ∧
    (∃ (x : Fn) (c : ℕ → ℂ), x 0 = 0 ∧ DifferentiableOn ℂ x D ∧
      (∀ t ∈ D, quintic t (x t) ∧ HasSum (fun n => c n * t ^ n) (x t)) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), x (poly 5 z) = z)) := by
  refine ⟨by norm_num [quintic], fun f eq h =>
    noFormula (h.solves (eq.mono fun t ht => (equation _ _).mpr ht)),
    real_branch, fun _ _ h e => noReal h e, fun t ht => ?_, series_branch⟩
  have same : {x | quintic t x} = {x | (fam 5 t).IsRoot x} := by
    ext x
    exact (equation t x).trans root.symm
  rw [same]
  exact (ncard_iff (by decide : 2 ≤ 5)).mpr (safe ht)

end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain2.Forbidden

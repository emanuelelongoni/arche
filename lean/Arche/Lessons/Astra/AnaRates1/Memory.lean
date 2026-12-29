import Mathlib

namespace Arche.Lessons.Astra.AnaRates1.Memory

open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def Sol (I : Set ℝ) (a g x : ℝ → ℝ) :=
  ∀ t ∈ I, HasDerivWithinAt x (g t - a t * x t) I t

def A (a : ℝ → ℝ) (t₀ t : ℝ) := ∫ s in t₀..t, a s

def response (a g : ℝ → ℝ) (t₀ x₀ t : ℝ) :=
  exp (-A a t₀ t) * (x₀ + ∫ s in t₀..t, exp (A a t₀ s) * g s)

variable {I : Set ℝ} {a g x y : ℝ → ℝ} {t₀ : ℝ}

/-- FTC within an arbitrary interval, including its endpoints. -/
lemma primitive (hI : Convex ℝ I) (ht₀ : t₀ ∈ I) (ha : ContinuousOn a I) (t : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt (A a t₀) (a t) I t := by
  have hm := hI.ordConnected.measurableSet
  have : TendstoIxxClass Ioc (𝓟 I) (𝓟 I) :=
    tendstoIxxClass_principal.mpr fun _ hx _ hy =>
      Ioc_subset_Icc_self.trans (hI.ordConnected.out hx hy)
  have : intervalIntegral.FTCFilter t (𝓝[I] t) (𝓝[I] t) :=
    { toTendstoIxxClass := tendstoIxxClass_inf
      pure_le := pure_le_nhdsWithin ht
      le_nhds := inf_le_left
      meas_gen := hm.nhdsWithin_isMeasurablyGenerated _ }
  have hi : IntervalIntegrable a volume t₀ t := (ha.mono (hI.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivWithinAt_right hi
    (ha.stronglyMeasurableAtFilter_nhdsWithin hm t) (ha t ht)

lemma same (hI : Convex ℝ I) (ht₀ : t₀ ∈ I) (h : x t₀ = y t₀)
    (dx : ∀ t ∈ I, HasDerivWithinAt x (g t) I t)
    (dy : ∀ t ∈ I, HasDerivWithinAt y (g t) I t) : EqOn x y I := by
  by_cases hn : I.Nontrivial
  · have u := uniqueDiffOn_convex hI (hI.nontrivial_iff_nonempty_interior.mp hn)
    exact hI.eqOn_of_fderivWithin_eq (𝕜 := ℝ)
      (fun t ht => (dx t ht).differentiableWithinAt)
      (fun t ht => (dy t ht).differentiableWithinAt) u
      (fun t ht => by rw [(dx t ht).hasFDerivWithinAt.fderivWithin (u t ht),
        (dy t ht).hasFDerivWithinAt.fderivWithin (u t ht)]) ht₀ h
  · intro t ht
    rwa [Set.not_nontrivial_iff.mp hn ht ht₀]

lemma transform (hI : Convex ℝ I) (ht₀ : t₀ ∈ I) (ha : ContinuousOn a I) :
    Sol I a g x ↔ ∀ t ∈ I, HasDerivWithinAt (fun s => exp (A a t₀ s) * x s)
      (exp (A a t₀ t) * g t) I t := by
  constructor
  · intro h t ht
    refine (((primitive hI ht₀ ha t ht).exp).mul (h t ht)).congr_deriv ?_
    ring
  · intro h t ht
    have d := (primitive hI ht₀ ha t ht).neg.exp.mul (h t ht)
    have cancel (t : ℝ) (z : ℝ) : exp (-A a t₀ t) * (exp (A a t₀ t) * z) = z := by
      rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    change HasDerivWithinAt (fun s => exp (-A a t₀ s) * (exp (A a t₀ s) * x s))
      (exp (-A a t₀ t) * -a t * (exp (A a t₀ t) * x t) +
       exp (-A a t₀ t) * (exp (A a t₀ t) * g t)) I t at d
    rw [mul_right_comm, cancel, cancel] at d
    simp only [cancel] at d
    exact d.congr_deriv (by ring)

lemma solution (hI : Convex ℝ I) (ht₀ : t₀ ∈ I) (ha : ContinuousOn a I)
    (hg : ContinuousOn g I) (x₀ : ℝ) :
    response a g t₀ x₀ t₀ = x₀ ∧ Sol I a g (response a g t₀ x₀) ∧
    ∀ x, x t₀ = x₀ → Sol I a g x → EqOn x (response a g t₀ x₀) I := by
  have hf : ContinuousOn (fun s => exp (A a t₀ s) * g s) I :=
    (show ContinuousOn (A a t₀) I from fun t ht =>
      (primitive hI ht₀ ha t ht).continuousWithinAt).rexp.mul hg
  have init : response a g t₀ x₀ t₀ = x₀ := by simp [response, A]
  have sol : Sol I a g (response a g t₀ x₀) := by
    apply (transform hI ht₀ ha).mpr
    intro t ht
    have e (s : ℝ) : exp (A a t₀ s) * response a g t₀ x₀ s =
        x₀ + ∫ u in t₀..s, exp (A a t₀ u) * g u := by
      rw [response, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    simp_rw [e]
    exact (primitive hI ht₀ hf t ht).const_add x₀
  refine ⟨init, sol, fun x hx dx t ht => ?_⟩
  have eq := same hI ht₀ (by simp [hx, init, A])
    ((transform hI ht₀ ha).mp dx) ((transform hI ht₀ ha).mp sol)
  exact mul_left_cancel₀ (exp_ne_zero _) (eq ht)

lemma difference (hI : Convex ℝ I) (ht₀ : t₀ ∈ I) (ha : ContinuousOn a I)
    (dx : Sol I a g x) (dy : Sol I a g y) :
    ∃ K : ℝ, ∀ t ∈ I, x t - y t = K * exp (-A a t₀ t) := by
  have d : Sol I a (fun _ => 0) (fun s => x s - y s) :=
    fun t ht => ((dx t ht).sub (dy t ht)).congr_deriv (by ring)
  refine ⟨x t₀ - y t₀, fun t ht => ?_⟩
  have eq := (solution hI ht₀ ha continuousOn_const (x t₀ - y t₀)).2.2 _ rfl d ht
  simpa [response, mul_comm] using eq

def blend (c t₀ t z : ℝ) (b : ℝ → ℝ) :=
  exp (-c * (t - t₀)) * z + ∫ s in t₀..t, c * exp (-c * (t - s)) * b s

lemma formula {c : ℝ} {b : ℝ → ℝ} (hI : Convex ℝ I) (ht₀ : t₀ ∈ I)
    (hb : ContinuousOn b I) (dx : Sol I (fun _ => c) (fun s => c * b s) x)
    {t : ℝ} (ht : t ∈ I) : x t = blend c t₀ t (x t₀) b := by
  have eq := (solution hI ht₀ continuousOn_const (continuousOn_const.mul hb) (x t₀)).2.2
    x rfl dx ht
  have e (s : ℝ) : A (fun _ => c) t₀ s = c * (s - t₀) := by
    simp [A, intervalIntegral.integral_const, mul_comm]
  rw [eq, response, e, mul_add, ← intervalIntegral.integral_const_mul, blend, neg_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp only [Pi.mul_apply]
  rw [e, ← mul_assoc, ← exp_add, show -(c * (t - t₀)) + c * (s - t₀) = -c * (t - s) by ring]
  ring

lemma fixed {c : ℝ} (t₀ t z : ℝ) : blend c t₀ t z (fun _ => z) = z := by
  have sol : Sol univ (fun _ => c) (fun _ => c * z) (fun _ => z) := by
    intro s _
    rw [sub_self]
    exact (hasDerivAt_const s z).hasDerivWithinAt
  exact (formula (b := fun _ => z) convex_univ (mem_univ t₀) continuousOn_const sol
    (mem_univ t)).symm

lemma ordered {c t z w : ℝ} {b f : ℝ → ℝ} (hI : Convex ℝ I) (ht₀ : t₀ ∈ I)
    (ht : t ∈ I) (hle : t₀ ≤ t) (hc : 0 < c) (hz : z ≤ w)
    (hb : ContinuousOn b I) (hf : ContinuousOn f I) (h : ∀ s ∈ I, b s ≤ f s) :
    blend c t₀ t z b ≤ blend c t₀ t w f := by
  have ker : ContinuousOn (fun s => c * exp (-c * (t - s))) I := by fun_prop
  have sub := hI.ordConnected.uIcc_subset ht₀ ht
  exact add_le_add (mul_le_mul_of_nonneg_left hz (exp_pos _).le)
    (intervalIntegral.integral_mono_on hle ((ker.mul hb).mono sub).intervalIntegrable
      ((ker.mul hf).mono sub).intervalIntegrable fun s hs =>
        mul_le_mul_of_nonneg_left (h s (hI.ordConnected.out ht₀ ht hs))
          (mul_nonneg hc.le (exp_pos _).le))

theorem certificate (hI : Convex ℝ I) (ht₀ : t₀ ∈ I) (ha : ContinuousOn a I)
    (hg : ContinuousOn g I) (x₀ : ℝ) :
    (response a g t₀ x₀ t₀ = x₀ ∧ Sol I a g (response a g t₀ x₀) ∧
      ∀ x, x t₀ = x₀ → Sol I a g x → EqOn x (response a g t₀ x₀) I) ∧
    (∀ x y, Sol I a g x → Sol I a g y →
      ∃ K : ℝ, ∀ t ∈ I, x t - y t = K * exp (-A a t₀ t)) ∧
    (∀ c : ℝ, 0 < c → ∀ b x : ℝ → ℝ, ContinuousOn b I → x t₀ = x₀ →
      Sol I (fun _ => c) (fun s => c * b s) x → ∀ t ∈ I, t₀ ≤ t →
        x t = blend c t₀ t x₀ b ∧
        exp (-c * (t - t₀)) + (∫ s in t₀..t, c * exp (-c * (t - s))) = 1 ∧
        ∀ m M, x₀ ∈ Icc m M → (∀ s ∈ I, b s ∈ Icc m M) → x t ∈ Icc m M) := by
  refine ⟨solution hI ht₀ ha hg x₀, fun _ _ => difference hI ht₀ ha, ?_⟩
  intro c hc b x hb hx dx t ht hle
  have eq := formula hI ht₀ hb dx ht
  rw [hx] at eq
  refine ⟨eq, by simpa [blend] using fixed (c := c) t₀ t 1, ?_⟩
  intro m M hz hf
  rw [eq]
  constructor
  · exact (fixed t₀ t m).symm.le.trans (ordered hI ht₀ ht hle hc hz.1 continuousOn_const hb
      (fun s hs => (hf s hs).1))
  · exact (ordered hI ht₀ ht hle hc hz.2 hb continuousOn_const
      (fun s hs => (hf s hs).2)).trans (fixed t₀ t M).le

end
end Arche.Lessons.Astra.AnaRates1.Memory

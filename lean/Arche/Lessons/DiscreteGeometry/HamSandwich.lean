import Arche.Lessons.DiscreteGeometry.BorsukUlam
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Halve many bodies with one cut

The certificate for `geo.discrete.ham-sandwich.proof`: the half-spaces form a sphere on which
opposite points are complementary.
-/

namespace Arche.Lessons.DiscreteGeometry.HamSandwich

open MeasureTheory Set Metric Filter Topology

variable {d : ℕ}

/-- The space `ℝ ^ d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The vector `(u_1, …, u_d)` of `u = (u_0, …, u_d)`. -/
noncomputable def normal (u : E (d + 1)) : E d := WithLp.toLp 2 fun i => u i.succ

/-- `h(u) = {x : u_1 x_1 + ⋯ + u_d x_d ≤ u_0}`. -/
def half (u : E (d + 1)) : Set (E d) := {x | inner ℝ (normal u) x ≤ u 0}

/-- The border of `h(u)`. -/
def border (u : E (d + 1)) : Set (E d) := {x | inner ℝ (normal u) x = u 0}

lemma continuous_normal : Continuous (normal : E (d + 1) → E d) := by
  unfold normal; fun_prop

lemma normal_neg (u : E (d + 1)) : normal (-u) = -normal u := by ext i; simp [normal]

/-- A point of the sphere with `(u_1, …, u_d) = 0` has `u_0 ≠ 0`. -/
lemma first_ne {u : E (d + 1)} (hu : u ≠ 0) (h : normal u = 0) : u 0 ≠ 0 := by
  intro h0
  apply hu
  ext i
  refine Fin.cases h0 (fun j => ?_) i
  exact congrArg (fun v : E d => v j) h

/-- A hyperplane has the measure `0`. -/
lemma null_plane {w : E d} (hw : w ≠ 0) (c : ℝ) : volume {x : E d | inner ℝ w x = c} = 0 := by
  rcases eq_empty_or_nonempty {x : E d | inner ℝ w x = c} with h | ⟨p, hp⟩
  · rw [h, measure_empty]
  have hp' : inner ℝ w p = c := hp
  let S : AffineSubspace ℝ (E d) := AffineSubspace.mk' p (LinearMap.ker (innerₛₗ ℝ w))
  have mem : ∀ x, x ∈ S ↔ inner ℝ w x = c := by
    intro x
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, innerₛₗ_apply_apply, vsub_eq_sub,
      inner_sub_right, hp', sub_eq_zero]
  have hS : S ≠ ⊤ := by
    intro h
    have h1 := (mem (p + w)).1 (by rw [h]; exact AffineSubspace.mem_top _ _ _)
    rw [inner_add_right, hp', add_eq_left, real_inner_self_eq_norm_sq] at h1
    exact hw (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
  have e : {x : E d | inner ℝ w x = c} = S := by ext x; exact (mem x).symm
  rw [e]; exact Measure.addHaar_affineSubspace _ _ hS

/-- The border is a hyperplane or empty, so it has the measure `0`. -/
lemma null_border {u : E (d + 1)} (hu : u ≠ 0) : volume (border u) = 0 := by
  by_cases h : normal u = 0
  · have : border u = ∅ := by
      ext x; simp only [border, h, inner_zero_left, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact (first_ne hu h).symm
    rw [this, measure_empty]
  · exact null_plane h _

lemma measurable_half (u : E (d + 1)) : MeasurableSet (half u) :=
  measurableSet_le (by fun_prop) measurable_const

/-- **Step 1.** The functions `f_i(u) = μ_i(h(u))` are continuous, by dominated convergence. -/
lemma step1 {ρ : E d → ℝ} (hρ : Integrable ρ) :
    Continuous fun u : sphere (0 : E (d + 1)) 1 => ∫ x in half u.1, ρ x := by
  have e : (fun u : sphere (0 : E (d + 1)) 1 => ∫ x in half u.1, ρ x) =
      fun u => ∫ x, (half u.1).indicator ρ x := by
    funext v; rw [integral_indicator (measurable_half _)]
  rw [e, continuous_iff_continuousAt]
  intro u
  have hu : u.1 ≠ 0 := ne_zero_of_mem_unit_sphere u
  refine continuousAt_of_dominated (bound := fun x => ‖ρ x‖)
    (Eventually.of_forall fun v => hρ.aestronglyMeasurable.indicator (measurable_half _))
    (Eventually.of_forall fun v => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
    hρ.norm ?_
  have hae : ∀ᵐ x, x ∉ border u.1 := measure_eq_zero_iff_ae_notMem.1 (null_border hu)
  filter_upwards [hae] with x hx
  have c1 : Continuous fun v : sphere (0 : E (d + 1)) 1 => inner ℝ (normal v.1) x :=
    (continuous_normal.comp continuous_subtypeVal).inner continuous_const
  have c2 : Continuous fun v : sphere (0 : E (d + 1)) 1 => v.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne (show inner ℝ (normal u.1) x ≠ u.1 0 from hx) with h | h
  · filter_upwards [c1.continuousAt.eventually_lt c2.continuousAt h] with v hv
    rw [indicator_of_mem (show x ∈ half u.1 from h.le),
      indicator_of_mem (show x ∈ half v.1 from hv.le)]
  · filter_upwards [c2.continuousAt.eventually_lt c1.continuousAt h] with v hv
    rw [indicator_of_notMem (show x ∉ half u.1 from not_le.2 h),
      indicator_of_notMem (show x ∉ half v.1 from not_le.2 hv)]

/-- `h(u)` and `h(-u)` cover the space and have only the border in common. -/
lemma complementary {ρ : E d → ℝ} (hρ : Integrable ρ) {u : E (d + 1)} (hu : u ≠ 0) :
    (∫ x in half u, ρ x) + ∫ x in half (-u), ρ x = ∫ x, ρ x := by
  have e : (half (-u) : Set (E d)) =ᵐ[volume] (half u)ᶜ := by
    have hae : ∀ᵐ x, x ∉ border u := measure_eq_zero_iff_ae_notMem.1 (null_border hu)
    filter_upwards [hae] with x hx
    have hx' : inner ℝ (normal u) x ≠ u 0 := hx
    change inner ℝ (normal (-u)) x ≤ (-u) 0 ↔ ¬ inner ℝ (normal u) x ≤ u 0
    rw [normal_neg, inner_neg_left, PiLp.neg_apply, neg_le_neg_iff, not_le]
    exact ⟨fun h => lt_of_le_of_ne h hx'.symm, le_of_lt⟩
  rw [setIntegral_congr_set e]
  exact integral_add_compl (measurable_half u) hρ

/-- `geo.discrete.ham-sandwich.proof`: let `d ≥ 1` and let `μ_i(A) = ∫_A ρ_i`, `i = 1, …, d`, with
integrable `ρ_i ≥ 0` on `ℝ^d`. There is a hyperplane `⟨w, x⟩ = c`, `w ≠ 0`, such that for each `i`
both closed half-spaces have the measure `μ_i(ℝ^d) / 2`. -/
theorem hamSandwich (hd : 1 ≤ d) (ρ : Fin d → E d → ℝ) (hρ : ∀ i, Integrable (ρ i))
    (h0 : ∀ i x, 0 ≤ ρ i x) :
    ∃ (w : E d) (c : ℝ), w ≠ 0 ∧ ∀ i,
      ∫ x in {x | inner ℝ w x ≤ c}, ρ i x = (∫ x, ρ i x) / 2 ∧
      ∫ x in {x | c ≤ inner ℝ w x}, ρ i x = (∫ x, ρ i x) / 2 := by
  -- two opposite points with the same measures
  obtain ⟨u, hu⟩ := BorsukUlam.borsuk_ulam d hd
    (fun u => WithLp.toLp 2 fun i => ∫ x in half u.1, ρ i x)
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => step1 (hρ i)))
  have hne : u.1 ≠ 0 := ne_zero_of_mem_unit_sphere u
  have eq : ∀ i, ∫ x in half u.1, ρ i x = ∫ x in half (-u.1), ρ i x := fun i =>
    congrArg (fun v : E d => v i) hu
  have sum := fun i => complementary (hρ i) hne
  by_cases hn : normal u.1 = 0
  · -- one of the two sets is empty, so all measures are `0`
    have zero : ∀ i, ∫ x, ρ i x = 0 := by
      intro i
      rcases lt_or_gt_of_ne (first_ne hne hn) with h | h
      · have : half u.1 = ∅ := by
          ext x; simp only [half, hn, inner_zero_left, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact not_le.2 h
        have e := eq i
        rw [this, setIntegral_empty] at e
        rw [← sum i, ← e, this, setIntegral_empty, add_zero]
      · have : half (-u.1) = ∅ := by
          ext x
          simp only [half, normal_neg, hn, neg_zero, inner_zero_left, mem_ofPred_eq,
            mem_empty_iff_false, iff_false, PiLp.neg_apply]
          exact not_le.2 (by linarith)
        have e := eq i
        rw [this, setIntegral_empty] at e
        rw [← sum i, e, this, setIntegral_empty, add_zero]
    have ae0 : ∀ i, ρ i =ᵐ[volume] 0 := fun i =>
      (integral_eq_zero_iff_of_nonneg (h0 i) (hρ i)).1 (zero i)
    have all : ∀ i (s : Set (E d)), ∫ x in s, ρ i x = 0 := fun i s => by
      rw [integral_congr_ae (ae_restrict_of_ae (ae0 i))]; simp
    obtain ⟨w, hw⟩ : ∃ w : E d, w ≠ 0 := by
      refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, fun h => ?_⟩
      have := congrArg norm h
      simp at this
    exact ⟨w, 0, hw, fun i => by rw [all, all, zero i]; simp⟩
  · refine ⟨normal u.1, u.1 0, hn, fun i => ?_⟩
    have e1 := eq i
    have e2 := sum i
    have e3 : half (-u.1) = {x | u.1 0 ≤ inner ℝ (normal u.1) x} := by
      ext x; simp [half, normal_neg]
    rw [← e3]
    change ∫ x in half u.1, ρ i x = _ ∧ _
    constructor <;> linarith

end Arche.Lessons.DiscreteGeometry.HamSandwich


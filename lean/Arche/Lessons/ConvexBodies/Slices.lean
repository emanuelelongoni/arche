import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

namespace Arche.Lessons.ConvexBodies.Slices
open MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### An even log-concave density with the variance `1/12` -/

/-- Two densities whose difference changes its sign once, at `|t| = c`. -/
lemma compare {A B : ℝ → ℝ} {c : ℝ} (iA : Integrable A) (iB : Integrable B)
    (iA2 : Integrable fun t => t ^ 2 * A t) (iB2 : Integrable fun t => t ^ 2 * B t)
    (e : ∫ t, A t = ∫ t, B t) (h : ∀ t, 0 ≤ (t ^ 2 - c ^ 2) * (A t - B t)) :
    ∫ t, t ^ 2 * B t ≤ ∫ t, t ^ 2 * A t := by
  have p := integral_nonneg (μ := volume) h
  have r (t : ℝ) : (t ^ 2 - c ^ 2) * (A t - B t) =
      (t ^ 2 * A t - t ^ 2 * B t) - c ^ 2 * (A t - B t) := by ring
  simp only [r] at p
  have i1 : Integrable fun t => t ^ 2 * A t - t ^ 2 * B t := iA2.sub iB2
  have i2 : Integrable fun t => c ^ 2 * (A t - B t) := (iA.sub iB).const_mul _
  rw [integral_sub i1 i2, integral_sub iA2 iB2,
    integral_const_mul, integral_sub iA iB, e, sub_self, mul_zero, sub_zero] at p
  linarith

/-- The integrals of `ψ(t) = M exp(-2M|t|)`. -/
lemma exponential {M : ℝ} (hM : 0 < M) :
    ∫ t : ℝ, M * Real.exp (-(2 * M * |t|)) = 1 ∧
      ∫ t : ℝ, t ^ 2 * (M * Real.exp (-(2 * M * |t|))) = 1 / (2 * M ^ 2) := by
  constructor
  · rw [integral_const_mul, integral_comp_abs (f := fun t => Real.exp (-(2 * M * t)))]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos (show 0 < 2 * M by positivity)
    simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h
    rw [h]
    field_simp
  · have e (t : ℝ) : t ^ 2 * (M * Real.exp (-(2 * M * |t|))) =
        M * (|t| ^ 2 * Real.exp (-(2 * M * |t|))) := by rw [sq_abs]; ring
    simp only [e]
    rw [integral_const_mul, integral_comp_abs (f := fun t => t ^ 2 * Real.exp (-(2 * M * t)))]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by norm_num)
      (show 0 < 2 * M by positivity)
    have g : Real.Gamma 3 = 2 := by
      rw [show (3:ℝ) = (2:ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [g, show (3:ℝ) - 1 = (2:ℕ) by norm_num, show (3:ℝ) = (3:ℕ) by norm_num,
      Real.rpow_natCast] at h
    simp only [Real.rpow_natCast] at h
    rw [h]
    field_simp

/-- Steps 2 (second part), 3 and 4 for an even log-concave density with total `1`, second
moment `1/12` and bounded support. -/
lemma middle {A : ℝ → ℝ} {R : ℝ} (nn : ∀ t, 0 ≤ A t) (even : ∀ t, A (-t) = A t)
    (I1 : ∫ t, A t = 1) (I2 : ∫ t, t ^ 2 * A t = 1/12) (supp : ∀ t, R < |t| → A t = 0)
    (lc : ∀ a b r : ℝ, 0 < r → r < 1 → A a ^ (1 - r) * A b ^ r ≤ A ((1 - r) * a + r * b)) :
    1 ≤ A 0 ∧ A 0 ≤ √6 := by
  have iA : Integrable A := .of_integral_ne_zero (by rw [I1]; norm_num)
  have iA2 : Integrable fun t => t ^ 2 * A t := .of_integral_ne_zero (by rw [I2]; norm_num)
  -- the middle value is the largest one
  have top (t : ℝ) : A t ≤ A 0 := by
    have h := lc t (-t) (1/2) (by norm_num) (by norm_num)
    rw [even, ← Real.rpow_add' (nn t) (by norm_num)] at h
    ring_nf at h
    simpa using h
  set M := A 0 with hM
  have M0 : 0 < M := by
    by_contra! h
    have z : A = fun _ => 0 := funext fun t => le_antisymm ((top t).trans h) (nn t)
    rw [z] at I1
    simp at I1
  constructor
  · -- Step 3: compare with a constant on an interval
    let c := 1 / (2 * M)
    have c0 : 0 < c := by positivity
    let φ : ℝ → ℝ := (Icc (-c) c).indicator fun _ => M
    have e1 : ∫ t, φ t = 1 := by
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
        smul_eq_mul]
      simp only [c]; field_simp; norm_num
    have m2 : (fun t => t ^ 2 * φ t) = (Icc (-c) c).indicator fun t => t ^ 2 * M := by
      funext t
      by_cases h : t ∈ Icc (-c) c <;> simp [φ, h]
    have e2 : ∫ t, t ^ 2 * φ t = 1 / (12 * M ^ 2) := by
      rw [m2, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_mul_const,
        integral_pow, show (c ^ (2 + 1) - (-c) ^ (2 + 1)) / (((2:ℕ) : ℝ) + 1) * M = 2/3 * c ^ 3 * M by
          push_cast; ring]
      simp only [c]; field_simp; norm_num
    have h := compare (c := c) iA (.of_integral_ne_zero (by rw [e1]; norm_num)) iA2
      (.of_integral_ne_zero (by rw [e2]; positivity)) (I1.trans e1.symm) fun t => by
        by_cases ht : t ∈ Icc (-c) c
        · have q : t ^ 2 ≤ c ^ 2 := sq_le_sq' ht.1 ht.2
          simp only [φ, indicator_of_mem ht]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [top t])
        · have q : c ^ 2 ≤ t ^ 2 := by
            rw [← sq_abs t]
            refine pow_le_pow_left₀ c0.le (not_lt.mp fun l => ht ?_) 2
            exact abs_le.mp l.le
          simp only [φ, indicator_of_notMem ht, sub_zero]
          exact mul_nonneg (by linarith) (nn t)
    rw [I2, e2, div_le_div_iff₀ (by positivity) (by norm_num)] at h
    nlinarith
  · -- Step 4: compare with an exponential function
    let ψ : ℝ → ℝ := fun t => M * Real.exp (-(2 * M * |t|))
    obtain ⟨e1, e2⟩ := exponential M0
    have ψ0 (t) : 0 < ψ t := by positivity
    -- the set of the `t ≥ 0` with `A t ≥ ψ t` is an interval that begins at `0`
    let I : Set ℝ := {t | 0 ≤ t ∧ ψ t ≤ A t}
    have down {s t : ℝ} (ht : t ∈ I) (s0 : 0 < s) (st : s < t) : ψ s ≤ A s := by
      have t0 : 0 < t := s0.trans st
      have h := lc 0 t (s / t) (by positivity) ((div_lt_one t0).mpr st)
      rw [mul_zero, zero_add, div_mul_cancel₀ _ t0.ne'] at h
      refine le_trans ?_ h
      have k := Real.rpow_le_rpow (ψ0 t).le ht.2 (show 0 ≤ s / t by positivity)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k (by positivity))
      simp only [ψ]
      rw [Real.mul_rpow M0.le (Real.exp_pos _).le, ← mul_assoc, ← Real.rpow_add M0,
        sub_add_cancel, Real.rpow_one, ← Real.exp_mul, abs_of_pos t0, abs_of_pos s0]
      congr 2
      field_simp
    have bdd : BddAbove I := ⟨R, fun t ht => by
      by_contra! l
      have := supp t (l.trans_le (le_abs_self t))
      linarith [ht.2, ψ0 t]⟩
    have zero : (0:ℝ) ∈ I := ⟨le_rfl, by simp [ψ, hM]⟩
    let c := sSup I
    have c0 : 0 ≤ c := le_csSup bdd zero
    have eA (t : ℝ) : A |t| = A t := by
      rcases abs_choice t with h | h <;> rw [h]
      exact even t
    have eψ (t : ℝ) : ψ |t| = ψ t := by simp only [ψ, abs_abs]
    have h := compare (A := ψ) (B := A) (c := c) (.of_integral_ne_zero (by rw [e1]; norm_num)) iA
      (.of_integral_ne_zero (by rw [e2]; positivity)) iA2 (e1.trans I1.symm) fun t => by
        rcases lt_trichotomy |t| c with l | l | l
        · have q : t ^ 2 ≤ c ^ 2 := by
            rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) l.le 2
          have k : ψ t ≤ A t := by
            rcases (abs_nonneg t).eq_or_lt with z | z
            · rw [abs_eq_zero.mp z.symm]; exact zero.2
            · obtain ⟨s, hs, ls⟩ := exists_lt_of_lt_csSup ⟨0, zero⟩ l
              rw [← eA, ← eψ]; exact down hs z ls
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · rw [← sq_abs t, l, sub_self, zero_mul]
        · have q : c ^ 2 ≤ t ^ 2 := by
            rw [← sq_abs t]; exact pow_le_pow_left₀ c0 l.le 2
          have k : A t < ψ t := by
            by_contra! k
            rw [← eA, ← eψ] at k
            exact absurd (le_csSup bdd ⟨abs_nonneg t, k⟩) (not_le.mpr l)
          exact mul_nonneg (by linarith) (by linarith)
    rw [I2, e2, div_le_div_iff₀ (by norm_num) (by positivity)] at h
    exact Real.le_sqrt_of_sq_le (by linarith)

/-! ### The cube -/

variable {n : ℕ}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The cube `[-1/2, 1/2]^n`. -/
def Q (n : ℕ) : Set (E n) := {x | ∀ i, x i ∈ Icc (-(1/2) : ℝ) (1/2)}

lemma closedQ : IsClosed (Q n) := by
  have : Q n = ⋂ i, (fun x : E n => x i) ⁻¹' Icc (-(1/2) : ℝ) (1/2) := by ext; simp [Q]
  rw [this]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)

lemma normQ {x : E n} (hx : x ∈ Q n) : ‖x‖ ≤ √n := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => by
        have := hx i; nlinarith [this.1, this.2]
    _ = n := by simp

lemma compactQ : IsCompact (Q n) :=
  Metric.isCompact_of_isClosed_isBounded closedQ
    (isBounded_iff_forall_norm_le.mpr ⟨√n, fun _ => normQ⟩)

lemma negQ {x : E n} : -x ∈ Q n ↔ x ∈ Q n := by
  have h {x : E n} (hx : x ∈ Q n) : -x ∈ Q n := fun i => by
    have := hx i
    exact ⟨by rw [PiLp.neg_apply]; linarith [this.2], by rw [PiLp.neg_apply]; linarith [this.1]⟩
  exact ⟨fun k => by simpa using h k, h⟩

lemma convexQ : Convex ℝ (Q n) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc _ _ (hx i) (hy i) ha hb hab

/-- The measure on one side of the cube. -/
noncomputable abbrev ν : Measure ℝ := volume.restrict (Icc (-(1/2)) (1/2))

instance : IsProbabilityMeasure ν := ⟨by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- An integral over the cube is an integral for the product measure. -/
lemma toPi (f : (Fin n → ℝ) → ℝ) :
    ∫ x in Q n, f x.ofLp = ∫ z, f z ∂Measure.pi fun _ : Fin n => ν := by
  have h := (PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding f
    (univ.pi fun _ => Icc (-(1/2)) (1/2))
  rw [volume_pi, Measure.restrict_pi_pi] at h
  rw [← h]
  congr 2
  ext x; simp only [Q, mem_ofPred_eq, mem_preimage, mem_univ_pi]

lemma volumeQ : ∫ _x in Q n, (1:ℝ) = 1 := by
  rw [toPi (fun _ => 1)]; simp

/-- The mixed moments of the cube. -/
lemma mixed (i j : Fin n) : ∫ z, z i * z j ∂(Measure.pi fun _ : Fin n => ν) =
    if i = j then 1/12 else 0 := by
  have p (z : Fin n → ℝ) : z i * z j =
      ∏ l, ((if l = i then z l else 1) * if l = j then z l else 1) := by
    rw [Finset.prod_mul_distrib]; simp
  simp only [p]
  rw [integral_fintype_prod_eq_prod
    (f := fun l s => (if l = i then s else 1) * if l = j then s else 1)]
  have first : ∫ s, s ∂ν = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num), integral_id]
    norm_num
  have second : ∫ s, s * s ∂ν = 1/12 := by
    simp only [← sq]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      integral_pow]
    norm_num
  split_ifs with h
  · subst h
    rw [Finset.prod_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
    simpa using second
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa [h] using first

/-- Step 1. The second moment of `x · u`. -/
lemma moment {u : E n} (hu : ‖u‖ = 1) : ∫ x in Q n, ⟪u, x⟫ ^ 2 = 1/12 := by
  have e (x : E n) : ⟪u, x⟫ ^ 2 = ∑ i, ∑ j, u i * u j * (x.ofLp i * x.ofLp j) := by
    rw [PiLp.inner_apply, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have int (i j : Fin n) :
      Integrable (fun z : Fin n → ℝ => u i * u j * (z i * z j)) (Measure.pi fun _ => ν) := by
    rw [← Measure.restrict_pi_pi]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)
  simp only [e]
  rw [toPi (fun z => ∑ i, ∑ j, u i * u j * (z i * z j)),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int i j]
  simp only [integral_finsetSum _ fun j _ => int _ j, integral_const_mul, mixed]
  have s := EuclideanSpace.real_norm_sq_eq u
  rw [hu] at s
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← sq]
  rw [← Finset.sum_mul, ← s]
  norm_num

/-! ### The slices -/

/-- The slice at height `t`, moved to the hyperplane `H = u^⊥`. -/
def section' (u : E n) (t : ℝ) : Set (ℝ ∙ u)ᗮ := {y | (y : E n) + t • u ∈ Q n}

/-- The volume of the slice at height `t`. -/
noncomputable def A (u : E n) (t : ℝ) : ℝ := volume.real (section' u t)

/-- The splitting `(t, y) ↦ y + tu` of the space. -/
noncomputable def split (u : E n) (p : ℝ × (ℝ ∙ u)ᗮ) : E n := (p.2 : E n) + p.1 • u

/-- The splitting preserves the volume. -/
lemma split_preserving {u : E n} (hu : ‖u‖ = 1) : MeasurePreserving (split u) := by
  have h := ((ℝ ∙ u).orthogonalDecomposition.symm.measurePreserving.comp
    (WithLp.volume_preserving_toLp (ℝ ∙ u) (ℝ ∙ u)ᗮ)).comp
    ((LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) u hu).measurePreserving.prod
      (MeasurePreserving.id volume))
  convert h using 1
  funext p
  exact add_comm _ _

lemma height {u : E n} (hu : ‖u‖ = 1) (t : ℝ) (y : (ℝ ∙ u)ᗮ) :
    ⟪u, (y : E n) + t • u⟫ = t := by
  rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2,
    inner_smul_right, real_inner_self_eq_norm_sq, hu]
  norm_num

lemma closedSection (u : E n) (t : ℝ) : IsClosed (section' u t) :=
  closedQ.preimage (by fun_prop)

lemma finiteSection (u : E n) (t : ℝ) : volume (section' u t) ≠ ⊤ := by
  refine (Bornology.IsBounded.measure_lt_top (isBounded_iff_forall_norm_le.mpr
    ⟨√n + ‖t • u‖, fun y hy => ?_⟩)).ne
  calc ‖y‖ = ‖((y : E n) + t • u) - t • u‖ := by rw [add_sub_cancel_right]; rfl
    _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact normQ hy)

/-- Step 1. Fubini's theorem for a function of the height. -/
lemma fubini {u : E n} (hu : ‖u‖ = 1) {f : ℝ → ℝ} (cf : Continuous f) :
    ∫ x in Q n, f ⟪u, x⟫ = ∫ t, f t * A u t := by
  have mp := split_preserving hu
  have int : Integrable ((Q n).indicator fun x => f ⟪u, x⟫) :=
    (integrable_indicator_iff closedQ.measurableSet).mpr
      ((Continuous.continuousOn (by fun_prop)).integrableOn_compact compactQ)
  have int' := mp.integrable_comp_of_integrable int
  rw [← integral_indicator closedQ.measurableSet, ← mp.map_eq,
    integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact int.aestronglyMeasurable)]
  rw [Measure.volume_eq_prod] at int' ⊢
  refine (integral_prod _ int').trans (integral_congr_ae (.of_forall fun t => ?_))
  have e (y : (ℝ ∙ u)ᗮ) : (Q n).indicator (fun x => f ⟪u, x⟫) (split u (t, y)) =
      (section' u t).indicator (fun _ => f t) y := by
    by_cases h : y ∈ section' u t
    · rw [indicator_of_mem h, indicator_of_mem (show split u (t, y) ∈ Q n from h)]
      exact congrArg f (height hu t y)
    · rw [indicator_of_notMem h, indicator_of_notMem (show split u (t, y) ∉ Q n from h)]
  change ∫ y, (Q n).indicator (fun x => f ⟪u, x⟫) (split u (t, y)) = _
  simp only [e]
  rw [integral_indicator_const _ (closedSection u t).measurableSet, smul_eq_mul, mul_comm]
  rfl

/-- Step 1. The slices are symmetric. -/
lemma evenA (u : E n) (t : ℝ) : A u (-t) = A u t := by
  have e : section' u (-t) = -section' u t := by
    ext y
    change (y : E n) + -t • u ∈ Q n ↔ ((-y : (ℝ ∙ u)ᗮ) : E n) + t • u ∈ Q n
    rw [← negQ, Submodule.coe_neg]
    congr! 1
    module
  rw [A, A, measureReal_def, measureReal_def, e, Measure.measure_neg]

/-- Step 1. The slices far from the centre are empty. -/
lemma suppA {u : E n} (hu : ‖u‖ = 1) (t : ℝ) (ht : √n < |t|) : A u t = 0 := by
  have e : section' u t = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => not_le.mpr ht ?_
    calc |t| = |⟪u, (y : E n) + t • u⟫| := by rw [height hu]
      _ ≤ ‖u‖ * ‖(y : E n) + t • u‖ := abs_real_inner_le_norm _ _
      _ ≤ √n := by rw [hu, one_mul]; exact normQ hy
  rw [A, e, measureReal_empty]

/-- Step 2. The inequality of Prékopa and Leindler in the hyperplane, for three indicators. -/
lemma logConcave (u : E n) (a b r : ℝ) (r0 : 0 < r) (r1 : r < 1) :
    A u a ^ (1 - r) * A u b ^ r ≤ A u ((1 - r) * a + r * b) := by
  have m (t) := (closedSection u t).measurableSet
  have h := TauCeti.hasPrekopaLeindler_volume (ℝ ∙ u)ᗮ r0.le r1.le
    (f := (section' u a).indicator 1) (g := (section' u b).indicator 1)
    (h := (section' u ((1 - r) * a + r * b)).indicator 1)
    (measurable_one.indicator (m _)) (measurable_one.indicator (m _))
    (measurable_one.indicator (m _)) (by
      intro x y
      by_cases hx : x ∈ section' u a
      · by_cases hy : y ∈ section' u b
        · have k : (1 - r) • x + r • y ∈ section' u ((1 - r) * a + r * b) := by
            have := convexQ hx hy (sub_nonneg.mpr r1.le) r0.le (by ring)
            change (((1 - r) • x + r • y : (ℝ ∙ u)ᗮ) : E n) + ((1 - r) * a + r * b) • u ∈ Q n
            convert this using 1
            push_cast
            module
          rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem k]
          simp
        · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos r0, mul_zero]
          exact zero_le
      · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (sub_pos.mpr r1), zero_mul]
        exact zero_le)
  rw [lintegral_indicator_one (m _), lintegral_indicator_one (m _),
    lintegral_indicator_one (m _)] at h
  have h' := ENNReal.toReal_mono (finiteSection u _) h
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h'

lemma totalA {u : E n} (hu : ‖u‖ = 1) : ∫ t, A u t = 1 := by
  have h := fubini hu (f := fun _ => 1) continuous_const
  simpa only [volumeQ, one_mul] using h.symm

/-- The slice orthogonal to a side is as large as the density is on `[-1/2, 1/2]`. -/
lemma side (i : Fin n) : A (EuclideanSpace.single i (1:ℝ)) 0 = 1 := by
  set u : E n := EuclideanSpace.single i (1:ℝ) with hu
  have nu : ‖u‖ = 1 := by simp [hu]
  have zero (y : (ℝ ∙ u)ᗮ) : (y : E n) i = 0 := by
    have := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
    simpa [hu, EuclideanSpace.inner_single_left] using this
  have coord (y : (ℝ ∙ u)ᗮ) (t : ℝ) (j : Fin n) :
      ((y : E n) + t • u) j = if j = i then t else (y : E n) j := by
    rcases eq_or_ne j i with rfl | h
    · simp [hu, zero y]
    · simp [hu, h]
  have e (t : ℝ) : A u t = (Icc (-(1/2) : ℝ) (1/2)).indicator (fun _ => A u 0) t := by
    by_cases ht : t ∈ Icc (-(1/2) : ℝ) (1/2)
    · rw [indicator_of_mem ht, A, A]
      congr 1
      ext y
      refine forall_congr' fun j => ?_
      rw [coord, coord]
      split_ifs
      · exact ⟨fun _ => by norm_num, fun _ => ht⟩
      · rfl
    · rw [indicator_of_notMem ht, A]
      have : section' u t = ∅ := eq_empty_of_forall_notMem fun y hy => ht (by
        have := hy i
        rwa [coord, ite_eq_left rfl] at this)
      rw [this, measureReal_empty]
  have h := totalA nu
  rw [integral_congr_ae (.of_forall e), integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at h
  linarith

/-- geo.convex-bodies.slices.proof. The slice `{x ∈ Q : x · u = 0}`, as a subset of the
Euclidean space `u^⊥` of dimension `n - 1`, has a volume between `1` and `√6`; it is `1` if `u`
is a vector of the standard basis. -/
theorem slices (n : ℕ) (_hn : 2 ≤ n) :
    (∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
      Module.finrank ℝ (ℝ ∙ u)ᗮ = n - 1 ∧
      1 ≤ volume.real {y : (ℝ ∙ u)ᗮ | (y : E n) ∈ {x ∈ Q n | ⟪x, u⟫ = 0}} ∧
      volume.real {y : (ℝ ∙ u)ᗮ | (y : E n) ∈ {x ∈ Q n | ⟪x, u⟫ = 0}} ≤ √6) ∧
    ∀ i : Fin n, volume.real {y : (ℝ ∙ (EuclideanSpace.single i (1:ℝ) : E n))ᗮ |
      (y : E n) ∈ {x ∈ Q n | ⟪x, EuclideanSpace.single i (1:ℝ)⟫ = 0}} = 1 := by
  have e (u : E n) : volume.real {y : (ℝ ∙ u)ᗮ | (y : E n) ∈ {x ∈ Q n | ⟪x, u⟫ = 0}} =
      A u 0 := by
    rw [A]
    congr 1
    ext y
    have o := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
    change ((y : E n) ∈ Q n ∧ ⟪(y : E n), u⟫ = 0) ↔ (y : E n) + (0:ℝ) • u ∈ Q n
    rw [zero_smul, add_zero]
    exact and_iff_left o
  refine ⟨fun u hu => ⟨?_, ?_⟩, fun i => (e _).trans (side i)⟩
  · have f := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by rintro rfl; simp at hu), finrank_euclideanSpace_fin] at f
    omega
  · rw [e]
    exact middle (R := √n) (fun _ => measureReal_nonneg) (evenA u) (totalA hu)
      ((fubini hu (f := fun t => t ^ 2) (by fun_prop)).symm.trans (moment hu)) (suppA hu)
      (logConcave u)

end Arche.Lessons.ConvexBodies.Slices

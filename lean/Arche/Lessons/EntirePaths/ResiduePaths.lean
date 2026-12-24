import Arche.Lessons.Conformal.Star
import Arche.Lessons.ComplexAnalysis.Residue

open Set Filter Metric Complex MeasureTheory
open scoped Topology Real
noncomputable section
namespace Arche.Lessons.EntirePaths.ResiduePaths
open Arche.Lessons.ComplexAnalysis.Residue (part)

variable {γ : ℝ → ℂ} {α β : ℝ} {a c : ℂ} {f F : ℂ → ℂ} {U : Set ℂ}

/-- The image of the path. -/
abbrev trace (γ : ℝ → ℂ) (α β : ℝ) := γ '' Icc α β

/-- A closed path: continuous on `[α, β]`, with equal ends, and continuously differentiable on
each of finitely many closed intervals `[t i, t (i+1)]` that make up `[α, β]`. -/
structure Closed (γ : ℝ → ℂ) (α β : ℝ) : Prop where
  cont : ContinuousOn γ (Icc α β)
  ends : γ α = γ β
  pieces : ∃ (n : ℕ) (t : ℕ → ℝ), Monotone t ∧ t 0 = α ∧ t n = β ∧
    ∀ i < n, ContDiffOn ℝ 1 γ (Icc (t i) (t (i+1)))

/-- The integral of `f` along `γ`. -/
def along (f : ℂ → ℂ) (γ : ℝ → ℂ) (α β : ℝ) : ℂ := ∫ t in α..β, f (γ t) * deriv γ t

/-- The winding number of `γ` around `a`. -/
def wind (γ : ℝ → ℂ) (α β : ℝ) (a : ℂ) : ℂ := (2*π*I)⁻¹ * along (fun z => (z-a)⁻¹) γ α β

/-- Inside one piece the derivative is continuous, and it is integrable over the piece. -/
lemma onePiece {u v : ℝ} (d : ContDiffOn ℝ 1 γ (Icc u v)) (h : u ≤ v) :
    (∀ t ∈ Ioo u v, HasDerivAt γ (deriv γ t) t) ∧ ContinuousOn (deriv γ) (Ioo u v) ∧
    IntervalIntegrable (deriv γ) volume u v := by
  rcases h.eq_or_lt with rfl | h
  · simp
  have n (t : ℝ) (ht : t ∈ Ioo u v) : Icc u v ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have D : ContinuousOn (derivWithin γ (Icc u v)) (Icc u v) :=
    d.continuousOn_derivWithin (uniqueDiffOn_Icc h) le_rfl
  have e (t : ℝ) (ht : t ∈ Ioo u v) : derivWithin γ (Icc u v) t = deriv γ t :=
    derivWithin_of_mem_nhds (n t ht)
  refine ⟨fun t ht => ((d.differentiableOn one_ne_zero).differentiableAt (n t ht)).hasDerivAt,
    (D.mono Ioo_subset_Icc_self).congr fun t ht => (e t ht).symm, ?_⟩
  refine (D.intervalIntegrable_of_Icc h.le).congr_uIoo ?_
  rw [uIoo_of_le h.le]
  exact e

/-- What the pieces give together: the derivative is integrable, and there is an open set without
finitely many points on which it exists and is continuous. -/
lemma regular (p : Closed γ α β) : α ≤ β ∧ IntervalIntegrable (deriv γ) volume α β ∧
    ∃ (S : Set ℝ) (V : Set ℝ), S.Countable ∧ IsOpen V ∧ Ioo α β \ S ⊆ V ∧
      (∀ t ∈ V, HasDerivAt γ (deriv γ t) t) ∧ ContinuousOn (deriv γ) V := by
  obtain ⟨n, t, mt, rfl, rfl, h⟩ := p.pieces
  have P := fun i (hi : i < n) => onePiece (h i hi) (mt i.le_succ)
  refine ⟨mt n.zero_le, IntervalIntegrable.trans_iterate fun i hi => (P i hi).2.2,
    t '' Iic n, ⋃ i ∈ Iio n, Ioo (t i) (t (i+1)), ((finite_Iic n).image t).countable,
    isOpen_biUnion fun _ _ => isOpen_Ioo, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hS⟩
    classical
    have ex : ∃ i, x ≤ t i := ⟨n, hx.2.le⟩
    have pos : Nat.find ex ≠ 0 := fun e => by
      have := Nat.find_spec ex; rw [e] at this; exact absurd hx.1 this.not_gt
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero pos
    have hn : j+1 ≤ n := (le_of_eq hj.symm).trans (Nat.find_min' ex hx.2.le)
    refine mem_iUnion₂.2 ⟨j, hn, not_le.1 (Nat.find_min ex (hj ▸ j.lt_succ_self)), ?_⟩
    refine lt_of_le_of_ne (by simpa [hj] using Nat.find_spec ex) ?_
    rintro rfl
    exact hS ⟨j+1, hn, rfl⟩
  · intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
    exact (P i hi).1 x hx
  · intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
    exact ((P i hi).2.1.continuousAt (isOpen_Ioo.mem_nhds hx)).continuousWithinAt

lemma integrable (p : Closed γ α β) {g : ℝ → ℂ} (hg : ContinuousOn g (Icc α β)) :
    IntervalIntegrable (fun t => g t * deriv γ t) volume α β := by
  obtain ⟨le, i, _⟩ := regular p
  exact i.continuousOn_mul (by rwa [uIcc_of_le le])

/-- A function with an antiderivative has the integral zero over a closed path. -/
lemma antiderivative (p : Closed γ α β) (hf : ContinuousOn f (trace γ α β))
    (hF : ∀ z ∈ trace γ α β, HasDerivAt F (f z) z) : along f γ α β = 0 := by
  obtain ⟨le, _, S, V, cS, _, sub, dV, _⟩ := regular p
  have m {t} (ht : t ∈ Icc α β) : γ t ∈ trace γ α β := mem_image_of_mem γ ht
  have := integral_eq_of_hasDerivAt_off_countable_of_le (fun t => F (γ t))
    (fun t => f (γ t) * deriv γ t) le cS
    (fun t ht => (hF _ (m ht)).continuousAt.comp_continuousWithinAt (p.cont t ht))
    (fun t ht => (hF _ (m (Ioo_subset_Icc_self ht.1))).comp t (dV t (sub ht)))
    (integrable p (hf.comp p.cont fun t ht => m ht))
  rw [along, this, p.ends, sub_self]

lemma inverseCont (p : Closed γ α β) (ha : a ∉ trace γ α β) :
    ContinuousOn (fun t => (γ t - a)⁻¹) (Icc α β) :=
  (p.cont.sub continuousOn_const).inv₀ fun t ht e => ha ⟨t, ht, sub_eq_zero.1 e⟩

/-- Step 1: the winding number is an integer. -/
lemma integer (p : Closed γ α β) (ha : a ∉ trace γ α β) : ∃ n : ℤ, wind γ α β a = n := by
  obtain ⟨le, _, S, V, cS, oV, sub, dV, cV⟩ := regular p
  let u := fun s => (γ s - a)⁻¹ * deriv γ s
  let φ := fun t => ∫ s in α..t, u s
  have iu : IntervalIntegrable u volume α β := integrable p (inverseCont p ha)
  have cφ : ContinuousOn φ (Icc α β) := by
    have := intervalIntegral.continuousOn_primitive_interval' iu left_mem_uIcc
    rwa [uIcc_of_le le] at this
  have dφ (t : ℝ) (ht : t ∈ Ioo α β \ S) : HasDerivAt φ (u t) t := by
    have cu : ContinuousOn u (Ioo α β ∩ V) :=
      ((inverseCont p ha).mono (inter_subset_left.trans Ioo_subset_Icc_self)).mul
        (cV.mono inter_subset_right)
    have o : IsOpen (Ioo α β ∩ V) := isOpen_Ioo.inter oV
    have mt : t ∈ Ioo α β ∩ V := ⟨ht.1, sub ht⟩
    refine intervalIntegral.integral_hasDerivAt_right (iu.mono_set ?_)
      (cu.stronglyMeasurableAtFilter o t mt) (cu.continuousAt (o.mem_nhds mt))
    rw [uIcc_of_le le, uIcc_of_le ht.1.1.le]
    exact Icc_subset_Icc_right ht.1.2.le
  -- `(γ - a) e^{-φ}` has the derivative zero except at finitely many points
  have C := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => (γ t - a) * exp (-φ t)) (fun _ => (0:ℂ)) le cS
    ((p.cont.sub continuousOn_const).mul cφ.neg.cexp) (fun t ht => by
      have ne : γ t - a ≠ 0 := fun e => ha ⟨t, Ioo_subset_Icc_self ht.1, sub_eq_zero.1 e⟩
      convert ((dV t (sub ht)).sub_const a).mul (dφ t ht).neg.cexp using 1
      simp only [u]; field_simp; ring) (by simp)
  have ne : γ α - a ≠ 0 := fun e => ha ⟨α, left_mem_Icc.2 le, sub_eq_zero.1 e⟩
  have zero : φ α = 0 := intervalIntegral.integral_same
  rw [intervalIntegral.integral_zero, ← p.ends, zero, neg_zero, exp_zero, mul_one] at C
  have one : exp (φ β) = 1 := by
    have : exp (-φ β) = 1 := by
      apply mul_left_cancel₀ ne; rw [mul_one]; exact (sub_eq_zero.1 C.symm)
    rw [exp_neg] at this; exact inv_eq_one.1 this
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 one
  refine ⟨n, ?_⟩
  rw [wind, show along (fun z => (z-a)⁻¹) γ α β = φ β from rfl, hn]
  field_simp [two_pi_I_ne_zero]

/-- Step 2: `n(γ, a)` depends continuously on `a`. -/
lemma continuous (p : Closed γ α β) (ha : a ∉ trace γ α β) : ContinuousAt (wind γ α β) a := by
  obtain ⟨le, i, _⟩ := regular p
  -- the image is compact, so it has a positive distance from `a`
  have K : IsClosed (trace γ α β) := (isCompact_Icc.image_of_continuousOn p.cont).isClosed
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.1 K.isOpen_compl a ha
  have far {b : ℂ} (hb : b ∈ ball a (r/2)) {t : ℝ} (ht : t ∈ Icc α β) : r/2 ≤ ‖γ t - b‖ := by
    have h1 : r ≤ ‖γ t - a‖ := not_lt.1 fun h => sub (mem_ball_iff_norm.2 h) ⟨t, ht, rfl⟩
    have h2 := mem_ball_iff_norm.1 hb
    have := norm_add_le (γ t - b) (b - a)
    rw [sub_add_sub_cancel] at this
    linarith
  have ma : a ∈ ball a (r/2) := mem_ball_self (by positivity)
  let L := ∫ t in α..β, ‖deriv γ t‖
  -- uniform convergence of `1/(γ-b)`, integrated
  have bound : ∀ b ∈ ball a (r/2), ‖along (fun z => (z-b)⁻¹) γ α β -
      along (fun z => (z-a)⁻¹) γ α β‖ ≤ ‖b - a‖ * (r/2 * (r/2))⁻¹ * L := by
    intro b hb
    have hb' : b ∉ trace γ α β := fun ⟨t, ht, e⟩ => by
      have := far hb ht; rw [e, sub_self, norm_zero] at this; linarith
    rw [along, along, ← intervalIntegral.integral_sub (integrable p (inverseCont p hb'))
      (integrable p (inverseCont p ha)), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le le (.of_forall fun t ht => ?_)
      (i.norm.const_mul _)
    have ht := Ioc_subset_Icc_self ht
    have n1 := far hb ht
    have n2 := far ma ht
    have z1 : γ t - b ≠ 0 := norm_pos_iff.1 (by linarith)
    have z2 : γ t - a ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [← sub_mul, norm_mul, inv_sub_inv z1 z2, sub_sub_sub_cancel_left, norm_div, norm_mul,
      div_eq_mul_inv]
    gcongr
  have lim : Tendsto (fun b => ‖b - a‖ * (r/2 * (r/2))⁻¹ * L) (𝓝 a) (𝓝 0) := by
    have : Continuous fun b : ℂ => ‖b - a‖ * (r/2 * (r/2))⁻¹ * L := by fun_prop
    simpa using this.tendsto a
  refine ContinuousAt.mul continuousAt_const (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (eventually_of_mem (ball_mem_nhds a (by positivity)) bound) lim

/-- Step 2: a continuous function with integer values is constant on a connected set. -/
lemma fixed (p : Closed γ α β) {A : Set ℂ} (hA : IsPreconnected A)
    (dis : Disjoint A (trace γ α β)) {a b : ℂ} (ha : a ∈ A) (hb : b ∈ A) :
    wind γ α β a = wind γ α β b := by
  have off {x} (hx : x ∈ A) : x ∉ trace γ α β := disjoint_left.1 dis hx
  choose! m hm using fun x (hx : x ∈ A) => integer p (off hx)
  have cm : ContinuousOn m A := by
    have : ContinuousOn (fun x => ((m x : ℤ) : ℂ)) A :=
      ContinuousOn.congr (fun x hx => (continuous p (off hx)).continuousWithinAt)
        fun x hx => (hm x hx).symm
    have re : ContinuousOn (fun x => ((m x : ℤ) : ℝ)) A := by
      simpa [Function.comp_def] using continuous_re.comp_continuousOn this
    exact Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 re
  rw [hm a ha, hm b hb, hA.constant cm ha hb]

/-- Step 2, the end: a point outside `U`. -/
lemma outside (p : Closed γ α β) (o : IsOpen U) (s : StarConvex ℝ c U)
    (m : trace γ α β ⊆ U) (ha : a ∉ U) : wind γ α β a = 0 := by
  have d : DifferentiableOn ℂ (fun z => (z-a)⁻¹) U := fun z hz =>
    ((differentiableAt_id.sub_const a).inv (sub_ne_zero.2 fun e => ha (e ▸ hz))).differentiableWithinAt
  rw [wind, antiderivative p (d.continuousOn.mono m) fun z hz =>
    Conformal.Star.primitive o s d z (m hz), mul_zero]

/-- Step 3: the powers with exponent below `-1` have an antiderivative. -/
lemma principal (p : Closed γ α β) (ha : a ∉ trace γ α β) (m : ℕ) (b : ℕ → ℂ) :
    along (part m b a) γ α β = 2*π*I * (b 0 * wind γ α β a) := by
  have ne {z} (hz : z ∈ trace γ α β) : z - a ≠ 0 := fun e => ha (sub_eq_zero.1 e ▸ hz)
  have cp (k : ℕ) : ContinuousOn (fun z => b k * (z-a)^(-(k:ℤ)-1)) (trace γ α β) :=
    fun z hz => (ComplexAnalysis.Residue.termDiff _ _
      (sub_ne_zero.1 (ne hz))).continuousAt.continuousWithinAt
  have sum : along (part m b a) γ α β =
      ∑ k ∈ Finset.range (m+1), along (fun z => b k * (z-a)^(-(k:ℤ)-1)) γ α β := by
    simp only [along, part, Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum fun k _ =>
      integrable p ((cp k).comp p.cont fun t ht => mem_image_of_mem γ ht)
  rw [sum, Finset.sum_eq_single_of_mem 0 (by simp)]
  · have : along (fun z => b 0 * (z-a)^(-((0:ℕ):ℤ)-1)) γ α β =
        b 0 * along (fun z => (z-a)⁻¹) γ α β := by
      simp [along, mul_assoc]
    rw [this, wind]; field_simp [two_pi_I_ne_zero]
  · intro k _ hk
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    refine antiderivative p (F := fun z => b k * ((z-a)^(-(k:ℤ)) / (-k))) (cp k) fun z hz => ?_
    have := ((hasDerivAt_zpow (-(k:ℤ)) (z-a) (.inl (ne hz))).comp z
      ((hasDerivAt_id z).sub_const a)).div_const (-k : ℂ) |>.const_mul (b k)
    refine this.congr_deriv ?_
    push_cast; field_simp

/-- Step 3: without the principal parts `f` extends to a holomorphic function on `U`. -/
lemma remainder (o : IsOpen U) {s : Finset ℂ}
    (hf : DifferentiableOn ℂ f (U \ s)) (m : ℂ → ℕ) (b : ℂ → ℕ → ℂ) (H : ℂ → ℂ → ℂ)
    (hh : ∀ a ∈ s, AnalyticAt ℂ (H a) a ∧ ∀ᶠ z in 𝓝[≠] a, f z = part (m a) (b a) a z + H a z) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      ∀ z ∉ s, g z = f z - ∑ a ∈ s, part (m a) (b a) a z := by
  classical
  let P := fun a => part (m a) (b a) a
  have dP (t : Finset ℂ) {z : ℂ} (h : z ∉ t) : DifferentiableAt ℂ (fun w => ∑ i ∈ t, P i w) z :=
    DifferentiableAt.fun_sum fun i hi => ComplexAnalysis.Residue.partDiff _ _
      fun e => h (e ▸ hi)
  -- the suitable value at a point `a` of `s` is `H a a` minus the other parts
  let g := fun z => if z ∈ s then H z z - ∑ i ∈ s.erase z, P i z else f z - ∑ i ∈ s, P i z
  have off {z} (h : z ∉ s) : g z = f z - ∑ i ∈ s, P i z := ite_eq_right h
  refine ⟨g, fun z hz => DifferentiableAt.differentiableWithinAt ?_, fun z h => off h⟩
  by_cases h : z ∈ s
  · refine ((hh z h).1.differentiableAt.sub (dP (s.erase z) (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_nhdsWithin_iff.1 (hh z h).2,
      (s.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (show z ∉ s.erase z by simp)]
      with w e hw
    by_cases hn : w = z
    · subst hn; exact ite_eq_left h
    · rw [off fun h' => hw (Finset.mem_erase.2 ⟨hn, h'⟩), e hn, ← Finset.add_sum_erase s _ h]
      simp only [P, Pi.sub_apply]; ring
  · have n : U \ s ∈ 𝓝 z := (o.sdiff s.finite_toSet.isClosed).mem_nhds ⟨hz, h⟩
    refine ((hf.differentiableAt n).sub (dP s h)).congr_of_eventuallyEq ?_
    filter_upwards [n] with w hw using off hw.2

/-- `ana.complex.residue-paths.proof`. The coefficient with index zero of a principal part is the
residue. -/
theorem residuePaths (o : IsOpen U) (_hc : c ∈ U) (star : StarConvex ℝ c U)
    (p : Closed γ α β) (m : trace γ α β ⊆ U) :
    ((∀ a ∉ trace γ α β, ∃ n : ℤ, wind γ α β a = n) ∧
      (∀ A : Set ℂ, IsPreconnected A → Disjoint A (trace γ α β) →
        ∀ a ∈ A, ∀ b ∈ A, wind γ α β a = wind γ α β b) ∧
      ∀ a ∉ U, wind γ α β a = 0) ∧
    ∀ (s : Finset ℂ) (f : ℂ → ℂ), (∀ a ∈ s, a ∈ U ∧ a ∉ trace γ α β) →
      DifferentiableOn ℂ f (U \ s) →
      ∀ (k : ℂ → ℕ) (b : ℂ → ℕ → ℂ) (H : ℂ → ℂ → ℂ),
      (∀ a ∈ s, AnalyticAt ℂ (H a) a ∧ ∀ᶠ z in 𝓝[≠] a, f z = part (k a) (b a) a z + H a z) →
      along f γ α β = 2*π*I * ∑ a ∈ s, wind γ α β a * b a 0 := by
  refine ⟨⟨fun a ha => integer p ha, fun A hA d a ha b hb => fixed p hA d ha hb,
    fun a ha => outside p o star m ha⟩, ?_⟩
  intro s f hs hf k b H hh
  obtain ⟨g, dg, eg⟩ := remainder o hf k b H hh
  have G : along g γ α β = 0 := antiderivative p (dg.continuousOn.mono m) fun z hz =>
    Conformal.Star.primitive o star dg z (m hz)
  have off (t : ℝ) (ht : t ∈ Icc α β) : γ t ∉ s := fun h => (hs _ h).2 (mem_image_of_mem γ ht)
  have cP (a : ℂ) (ha : a ∈ s) : ContinuousOn (fun t => part (k a) (b a) a (γ t)) (Icc α β) :=
    fun t ht => (ComplexAnalysis.Residue.partDiff _ _ fun e => off t ht
      (by rw [e]; exact ha)).continuousAt.comp_continuousWithinAt (p.cont t ht)
  have ig : IntervalIntegrable (fun t => g (γ t) * deriv γ t) volume α β :=
    integrable p (dg.continuousOn.comp p.cont fun t ht => m (mem_image_of_mem γ ht))
  have iP : IntervalIntegrable (fun t => ∑ a ∈ s, part (k a) (b a) a (γ t) * deriv γ t)
      volume α β := by
    convert IntervalIntegrable.sum s fun a ha => integrable p (cP a ha) using 1
    ext t; simp
  have split : along f γ α β = along g γ α β + ∑ a ∈ s, along (part (k a) (b a) a) γ α β := by
    simp only [along]
    rw [← intervalIntegral.integral_finsetSum fun a ha => integrable p (cP a ha),
      ← intervalIntegral.integral_add ig
        iP]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (regular p).1] at ht
    rw [eg _ (off t ht), ← Finset.sum_mul]; ring
  rw [split, G, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [principal p (hs a ha).2]; ring

end Arche.Lessons.EntirePaths.ResiduePaths

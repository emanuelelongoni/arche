import Mathlib
import Arche.Lessons.HilbertSpaces.KernelOperator
import Arche.Lessons.HilbertSpaces.CompactOperators
import Arche.Lessons.HilbertSpaces.Spectral
import Arche.Lessons.First.L2Spectral.Normal
import Arche.Lessons.Next.N14Ergodic.Rectangles
import Arche.Lessons.Next.N14Ergodic.TwoCopiesForward

/-!
Steps 3 and 4 of `ana.orbit-means.two-copies.proof`: the operator `K` on `L²(μ)` whose kernel is
the function of a set `E` of pairs. It is compact, it commutes with `f ↦ f ∘ T` if `T × T` does not
change `E`, and all its values are constant if `T` turns no function.

The inner product of Mathlib is linear in the second place, so `⟨f, g⟩` of the text is `⟪g, f⟫`.
-/

open MeasureTheory Filter Set Function Module
open scoped ENNReal Topology InnerProductSpace ComplexConjugate symmDiff
noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.TwoCopiesOperator
open Arche.Lessons.HilbertSpaces Arche.Lessons.HilbertSpaces.KernelOperator
open Arche.Lessons.HilbertSpaces.CompactOperators
open TwoCopiesForward Rectangles

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

/-- The function `F` of a set `E` of pairs, with the values `1` and `0`. -/
def ker (E : Set (X × X)) : X × X → ℂ := E.indicator fun _ => 1

lemma ker_memLp {E : Set (X × X)} (hE : MeasurableSet E) : MemLp (ker E) 2 (μ.prod μ) :=
  (memLp_const (1 : ℂ)).indicator hE.nullMeasurableSet

/-- The operator `(Kg)(x) = ∫ F(x,y) g(y) dy`. -/
abbrev K (μ : Measure X) [IsProbabilityMeasure μ] {E : Set (X × X)} (hE : MeasurableSet E) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := op (ker E) (ker_memLp (μ := μ) hE)

/-! ### Step 3 -/

/-- For a finite disjoint union of rectangles the image lies in a space of finite dimension. -/
lemma gridRank {R : Set (X × X)} (g : Grid R) : ∀ hR : MeasurableSet R,
    ∃ V : Submodule ℂ (Lp ℂ 2 μ), FiniteDimensional ℂ V ∧ ∀ f, K μ hR f ∈ V := by
  induction g with
  | empty =>
    refine fun hR => ⟨⊥, inferInstance, fun f => ?_⟩
    rw [Submodule.mem_bot]
    refine Lp.ext ?_
    filter_upwards [op_apply (ker_memLp hR) f, Lp.coeFn_zero ℂ 2 μ] with x h1 h2
    rw [h1, h2]
    simp [value, ker]
  | @add R A B gR ha hb d ih =>
    intro hR
    obtain ⟨V, fV, hV⟩ := ih gR.measurableSet
    let a : Lp ℂ 2 μ := indicatorConstLp 2 ha (measure_ne_top μ A) 1
    refine ⟨V ⊔ Submodule.span ℂ {a}, inferInstance, fun f => ?_⟩
    have e : K μ hR f = K μ gR.measurableSet f + (∫ y in B, f y ∂μ) • a := by
      refine Lp.ext ?_
      filter_upwards [op_apply (ker_memLp hR) f, op_apply (ker_memLp gR.measurableSet) f,
        Lp.coeFn_add (K μ gR.measurableSet f) ((∫ y in B, f y ∂μ) • a),
        Lp.coeFn_smul (∫ y in B, f y ∂μ) a,
        indicatorConstLp_coeFn (p := 2) (hs := ha) (hμs := measure_ne_top μ A) (c := (1 : ℂ))]
        with x h1 h2 h3 h4 h5
      rw [h1, h3, Pi.add_apply, h2, h4, Pi.smul_apply, h5]
      have int : Integrable f μ := (Lp.memLp f).integrable one_le_two
      have s : (fun y => ker (R ∪ A ×ˢ B) (x, y) * f y) = fun y =>
          ker R (x, y) * f y + A.indicator (fun _ => (1 : ℂ)) x * B.indicator f y := by
        funext y
        unfold ker
        rw [indicator_union_of_disjoint d]
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy, indicator, add_mul]
      have i1 : Integrable (fun y => ker R (x, y) * f y) μ := by
        have : (fun y => ker R (x, y) * f y) = (Prod.mk x ⁻¹' R).indicator f := by
          funext y
          by_cases h : (x, y) ∈ R <;> simp [ker, h, indicator]
        rw [this]
        exact int.indicator (measurable_prodMk_left gR.measurableSet)
      unfold value
      rw [s, integral_add i1 ((int.indicator hb).const_mul _), integral_const_mul,
        integral_indicator hb, smul_eq_mul, mul_comm (∫ y in B, f y ∂μ)]
    rw [e]
    exact Submodule.add_mem_sup (hV f)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))

/-- `∬ |1_E - 1_R|²` is the measure of the pairs in exactly one of the two sets. -/
lemma distance {E R : Set (X × X)} (hE : MeasurableSet E) (hR : MeasurableSet R) :
    eLpNorm (ker E - ker R) 2 (μ.prod μ) ^ 2 = (μ.prod μ) (E ∆ R) := by
  rw [square ((ker_memLp hE).sub (ker_memLp hR)).aestronglyMeasurable,
    ← lintegral_indicator_one (hE.symmDiff hR)]
  refine lintegral_congr fun p => ?_
  by_cases h : p ∈ E <;> by_cases k : p ∈ R <;> simp [ker, h, k, mem_symmDiff]

/-- Step 3: `K` is a compact operator. -/
theorem compact {E : Set (X × X)} (hE : MeasurableSet E) : CompactSeq (K μ hE).toLinearMap := by
  refine (characterization _).mpr fun ε hε => ?_
  obtain ⟨R, g, s⟩ := approximate (μ.prod μ) hE (ENNReal.ofReal ε ^ 2)
    (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hε) 2)
  obtain ⟨V, fV, hV⟩ := gridRank (μ := μ) g g.measurableSet
  refine ⟨K μ g.measurableSet, ?_, ?_⟩
  · have le : LinearMap.range (K μ g.measurableSet).toLinearMap ≤ V := by
      rintro _ ⟨f, rfl⟩
      exact hV f
    exact Submodule.finiteDimensional_of_le le
  · rw [op_sub]
    refine (op_norm _).trans (ENNReal.toReal_le_of_le_ofReal hε.le ?_)
    rw [← distance hE g.measurableSet] at s
    exact (not_lt.mp fun lt => (ENNReal.pow_lt_pow_left two_ne_zero lt).not_gt s)

/-- Step 3: `K U = U K` if `T × T` does not change the set. -/
theorem commute (ht : MeasurePreserving T μ μ) {E : Set (X × X)} (hE : MeasurableSet E)
    (inv : Prod.map T T ⁻¹' E = E) (g : Lp ℂ 2 μ) :
    K μ hE (U ht 1 g) = U ht 1 (K μ hE g) := by
  refine Lp.ext ?_
  have hg := (ht.iterate 1).quasiMeasurePreserving.ae (op_apply (ker_memLp hE) g)
  filter_upwards [op_apply (ker_memLp hE) (U ht 1 g), U_apply ht 1 (K μ hE g), hg]
    with x h1 h2 h3
  rw [h1, h2, h3]
  simp only [iterate_one, value]
  have k (y : X) : ker E (T x, T y) = ker E (x, y) := by
    have : (T x, T y) ∈ E ↔ (x, y) ∈ E := by
      conv_rhs => rw [← inv]
      rfl
    by_cases h : (x, y) ∈ E <;> simp [ker, this, h]
  have m : AEStronglyMeasurable (fun y => ker E (T x, y) * g y) (μ.map T) := by
    rw [ht.map_eq]
    refine AEStronglyMeasurable.mul ?_ (Lp.aestronglyMeasurable g)
    exact ((measurable_const.indicator hE).comp measurable_prodMk_left).aestronglyMeasurable
  have c := integral_map ht.measurable.aemeasurable m
  rw [ht.map_eq] at c
  rw [c]
  refine integral_congr_ae ?_
  filter_upwards [U_apply ht 1 g] with y hy
  rw [hy, k, iterate_one]

/-- Step 3: the operator `K*` has the kernel `F(y,x)`. -/
theorem adjoint {E : Set (X × X)} (hE : MeasurableSet E) (f g : Lp ℂ 2 μ) :
    ⟪g, K μ hE f⟫_ℂ = ⟪K μ (measurable_swap hE) g, f⟫_ℂ := by
  rw [double (ker_memLp hE),
    integral_integral_swap (f := fun s t => ker E (s, t) * (conj (g s) * f t))
      (integrableSquare (ker_memLp hE) (Lp.memLp f) (Lp.memLp g)),
    ← inner_conj_symm, double (ker_memLp (measurable_swap hE)), ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  beta_reduce
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have e : ker (Prod.swap ⁻¹' E) (t, s) = ker E (s, t) := rfl
  have r : conj (ker E (s, t)) = ker E (s, t) := by
    by_cases h : (s, t) ∈ E <;> simp [ker, h]
  simp only [map_mul, RCLike.conj_conj, e, r]
  ring

/-! ### Step 4 -/

/-- An eigenvector of `U` in `L²` is a multiple of `1`, by (c). -/
lemma eigenvector (ht : MeasurePreserving T μ μ) (h : Turn T μ) {f : Lp ℂ 2 μ} {l : ℂ}
    (ne : f ≠ 0) (e : U ht 1 f = l • f) : f ∈ Submodule.span ℂ {one μ} := by
  have hl : ‖l‖ = 1 := by
    have n := congrArg norm e
    rw [LinearIsometry.norm_map, norm_smul] at n
    exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr ne) (by rw [one_mul]; exact n)).symm
  have sm := Lp.stronglyMeasurable f
  obtain ⟨c, hc⟩ := h f l sm.measurable (Lp.memLp f) hl (by
    filter_upwards [U_apply ht 1 f, Lp.coeFn_smul l f] with x h1 h2
    rw [e, h2] at h1
    simpa using h1.symm)
  refine Submodule.mem_span_singleton.mpr ⟨c, Lp.ext ?_⟩
  filter_upwards [hc, Lp.coeFn_smul c (one μ), one_apply (μ := μ)] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]

/-- A space `V` of finite dimension that `U` maps to itself has a basis of eigenvectors of `U`, so
by (c) it consists of constants. -/
lemma invariantSpace (ht : MeasurePreserving T μ μ) (h : Turn T μ) (V : Submodule ℂ (Lp ℂ 2 μ))
    [FiniteDimensional ℂ V] (hV : ∀ f ∈ V, U ht 1 f ∈ V) : V ≤ Submodule.span ℂ {one μ} := by
  let S : Module.End ℂ V := (U ht 1).toLinearMap.restrict hV
  have iso : S.adjoint * S = 1 := by
    refine LinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    rw [mul_apply_eq_comp, LinearMap.adjoint_inner_right, one_apply_eq_self]
    exact (U ht 1).inner_map_map y x
  obtain ⟨-, ⟨b, hb⟩, -⟩ :=
    (Arche.Lessons.First.L2Spectral.Normal.normal (n := finrank ℂ V) rfl S).2.2.2.2 iso
  have each (i) : (b i : Lp ℂ 2 μ) ∈ Submodule.span ℂ {one μ} := by
    obtain ⟨c, hc⟩ := hb i
    refine eigenvector ht h (l := c) (fun z => hc.2 (Subtype.ext z)) ?_
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hc.1)
  intro f hf
  have s := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
  rw [← show _ = f from s, Submodule.coe_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (each i)

/-- Step 4: if (c) holds, all functions `Kg` are constant almost everywhere. -/
theorem step4 (ht : MeasurePreserving T μ μ) (h : Turn T μ) {E : Set (X × X)}
    (hE : MeasurableSet E) (inv : Prod.map T T ⁻¹' E = E) (g : Lp ℂ 2 μ) :
    K μ hE g ∈ Submodule.span ℂ {one μ} := by
  have hE' : MeasurableSet (Prod.swap ⁻¹' E) := measurable_swap hE
  have inv' : Prod.map T T ⁻¹' (Prod.swap ⁻¹' E) = Prod.swap ⁻¹' E := by
    conv_rhs => rw [← inv]
    rfl
  -- `L = K K*` is compact and self-adjoint and commutes with `U`.
  let L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (K μ hE).comp (K μ hE')
  have quad (f u : Lp ℂ 2 μ) : ⟪u, L f⟫_ℂ = ⟪K μ hE' u, K μ hE' f⟫_ℂ := adjoint hE _ u
  have sym : L.toLinearMap.IsSymmetric := fun u f => by
    change ⟪L u, f⟫_ℂ = ⟪u, L f⟫_ℂ
    rw [quad, ← inner_conj_symm, quad, inner_conj_symm]
  have cmp (v : ℕ → Lp ℂ 2 μ) (C : ℝ) (b : ∀ n, ‖v n‖ ≤ C) :
      ∃ z, ∃ d : ℕ → ℕ, StrictMono d ∧ Tendsto (fun n => L (v (d n))) atTop (𝓝 z) :=
    compact hE (fun n => K μ hE' (v n)) (‖K μ hE'‖ * C) fun n =>
      ((K μ hE').le_opNorm _).trans (mul_le_mul_of_nonneg_left (b n) (norm_nonneg _))
  have com (f : Lp ℂ 2 μ) : L (U ht 1 f) = U ht 1 (L f) := by
    change K μ hE (K μ hE' (U ht 1 f)) = U ht 1 (K μ hE (K μ hE' f))
    rw [commute ht hE' inv', commute ht hE inv]
  obtain ⟨-, fin, I, e, r, -, nz, eig, -, -, kern⟩ := Spectral.spectral L sym cmp
  -- All eigenvectors for numbers different from `0` are constant.
  have const (k : ℂ) (hk : k ≠ 0) :
      Module.End.eigenspace L.toLinearMap k ≤ Submodule.span ℂ {one μ} := by
    have := fin k hk
    refine invariantSpace ht h _ fun f hf => ?_
    rw [Module.End.mem_eigenspace_iff] at hf ⊢
    change L f = k • f at hf
    change L (U ht 1 f) = _
    rw [com, hf, map_smul]
  -- So `L` and `K*` vanish on every `f` perpendicular to the constants.
  have zero (f : Lp ℂ 2 μ) (hf : ⟪one μ, f⟫_ℂ = 0) : K μ hE' f = 0 := by
    have l0 : L f = 0 := (kern f).mpr fun i => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (const (r i : ℂ) (Complex.ofReal_ne_zero.mpr (nz i))
          (Module.End.mem_eigenspace_iff.mpr (eig i)))
      rw [← hc, inner_smul_left, hf, mul_zero]
    have := quad f f
    rw [l0, inner_zero_right] at this
    exact inner_self_eq_zero.mp this.symm
  -- So `Kg` is perpendicular to all these `f`, and it is a constant.
  rw [← Submodule.orthogonal_orthogonal (Submodule.span ℂ {one μ}), Submodule.mem_orthogonal]
  intro f hf
  rw [adjoint, zero f (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hf), inner_zero_left]

end Arche.Lessons.Next.N14Ergodic.TwoCopiesOperator

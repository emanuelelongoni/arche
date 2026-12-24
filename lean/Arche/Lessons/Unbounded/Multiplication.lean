import Arche.Lessons.Unbounded.Basics
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Multiplication operators

The Hilbert space `K = ⨁ L²(μ_i)` of the atom `ana.unbounded.spectral`, and in it the operator of
the multiplication by a measurable function `h`, on the largest possible domain.
-/

namespace Arche.Lessons.Unbounded.Multiplication

open MeasureTheory Filter Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {ι : Type*}

/-- `⨁_i L²(μ_i)`: the families with `∑ ‖f_i‖² < ∞`. -/
abbrev K (μ : ι → Measure X) := lp (fun i => Lp ℂ 2 (μ i)) 2

variable {μ : ι → Measure X}

/-- `g_i = h f_i` almost everywhere, for all `i`. -/
def Rel (h : X → ℂ) (f g : K μ) : Prop := ∀ i, (g i : X → ℂ) =ᵐ[μ i] fun x => h x * f i x

theorem Rel.unique {h : X → ℂ} {f g g' : K μ} (r : Rel h f g) (r' : Rel h f g') : g = g' :=
  lp.ext (funext fun i => Lp.ext ((r i).trans (r' i).symm))

theorem Rel.add {h : X → ℂ} {f g f' g' : K μ} (r : Rel h f g) (r' : Rel h f' g') :
    Rel h (f + f') (g + g') := fun i => by
  rw [FunLike.coe_add, FunLike.coe_add]
  filter_upwards [r i, r' i, Lp.coeFn_add (f i) (f' i), Lp.coeFn_add (g i) (g' i)] with x a b c d
  simp only [Pi.add_apply] at c d ⊢
  rw [c, d, a, b]; ring

theorem Rel.smul {h : X → ℂ} {f g : K μ} (c : ℂ) (r : Rel h f g) : Rel h (c • f) (c • g) :=
  fun i => by
    rw [FunLike.coe_smul, FunLike.coe_smul]
    filter_upwards [r i, Lp.coeFn_smul c (f i), Lp.coeFn_smul c (g i)] with x a b d
    simp only [Pi.smul_apply, smul_eq_mul] at b d ⊢
    rw [b, d, a]; ring

theorem Rel.zero (h : X → ℂ) : Rel h (0 : K μ) 0 := fun i => by
  rw [FunLike.coe_zero]
  filter_upwards [Lp.coeFn_zero ℂ 2 (μ i)] with x a
  simp only [Pi.zero_apply] at a ⊢
  rw [a]; simp

theorem norm_two_rpow (x : ℝ) : x ^ (2 : ℝ≥0∞).toReal = x ^ 2 := by
  rw [ENNReal.toReal_ofNat]; exact Real.rpow_two x

theorem summable_sq (f : K μ) : Summable fun i => ‖f i‖ ^ 2 := by
  have h := (memℓp_gen_iff (by norm_num)).1 (lp.memℓp f)
  simpa only [norm_two_rpow] using h

theorem norm_sq (f : K μ) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num) f
  simpa only [norm_two_rpow] using h

theorem memℓp_of_summable {f : ∀ i, Lp ℂ 2 (μ i)} (h : Summable fun i => ‖f i‖ ^ 2) :
    Memℓp f 2 := memℓp_gen (by simpa only [norm_two_rpow] using h)

theorem eLpNorm_sq {u : X → ℂ} {ν : Measure X} (hu : AEStronglyMeasurable u ν) :
    eLpNorm u 2 ν ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := ν) (p := 2) two_ne_zero
  simpa using h hu

theorem norm_sq_eq {ν : Measure X} (g : Lp ℂ 2 ν) :
    ‖g‖ ^ 2 = (∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν).toReal := by
  rw [← eLpNorm_sq (Lp.aestronglyMeasurable g), ENNReal.toReal_pow, Lp.norm_def]

theorem lintegral_lt_top {ν : Measure X} (g : Lp ℂ 2 ν) : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν < ⊤ := by
  rw [← eLpNorm_sq (Lp.aestronglyMeasurable g)]
  exact ENNReal.pow_lt_top (Lp.eLpNorm_lt_top g)

/-- The largest possible domain, in terms of integrals: `h f` is in the direct sum exactly if
`∑_i ∫ |h f_i|² dμ_i < ∞`. -/
theorem exists_rel_iff {h : X → ℂ} (hm : Measurable h) (f : K μ) :
    (∃ g, Rel h f g) ↔ ∑' i, ∫⁻ x, ‖h x * f i x‖ₑ ^ 2 ∂μ i < ⊤ := by
  constructor
  · rintro ⟨g, r⟩
    have e : ∀ i, ∫⁻ x, ‖h x * f i x‖ₑ ^ 2 ∂μ i = ENNReal.ofReal (‖g i‖ ^ 2) := fun i => by
      rw [norm_sq_eq, ENNReal.ofReal_toReal (lintegral_lt_top _).ne]
      exact lintegral_congr_ae ((r i).mono fun x hx => by simp only [hx])
    simp only [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (summable_sq g)]
    exact ENNReal.ofReal_lt_top
  · intro H
    have hi : ∀ i, MemLp (fun x => h x * f i x) 2 (μ i) := fun i => by
      have := (le_tsum _ i).trans_lt H
      rw [← eLpNorm_sq (u := fun x => h x * f i x)
        (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))] at this
      refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 fun hc => ?_)
      rw [hc] at this
      simp at this
    refine ⟨⟨fun i => (hi i).toLp, memℓp_of_summable ?_⟩, fun i => (hi i).coeFn_toLp⟩
    have := ENNReal.summable_toReal H.ne
    refine this.congr fun i => ?_
    rw [norm_sq_eq]
    congr 1
    exact lintegral_congr_ae ((hi i).coeFn_toLp.mono fun x hx => by simp only [hx])

/-- The multiplication by a bounded function is defined everywhere. -/
theorem exists_rel_of_bounded {h : X → ℂ} (hm : Measurable h) {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C)
    (f : K μ) : ∃ g, Rel h f g := by
  have hi : ∀ i, MemLp (fun x => h x * f i x) 2 (μ i) := fun i =>
    (Lp.memLp (f i)).of_le_mul (c := C) (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (ae_of_all _ fun x => by rw [norm_mul]; gcongr; exact hC x)
  refine ⟨⟨fun i => (hi i).toLp, memℓp_of_summable ?_⟩, fun i => (hi i).coeFn_toLp⟩
  refine ((summable_sq f).mul_left (C ^ 2)).of_nonneg_of_le (fun i => by positivity) fun i => ?_
  rw [← mul_pow]
  gcongr
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(hi i).coeFn_toLp] with x hx
  rw [hx, norm_mul]; gcongr; exact hC x

/-- The operator `f ↦ h f` in `K`. Its domain consists of all `f` for which `h f` is in `K`. -/
noncomputable def mult (h : X → ℂ) (μ : ι → Measure X) : K μ →ₗ.[ℂ] K μ where
  domain :=
    { carrier := {f | ∃ g, Rel h f g}
      add_mem' := fun ⟨g, r⟩ ⟨g', r'⟩ => ⟨g + g', r.add r'⟩
      zero_mem' := ⟨0, Rel.zero h⟩
      smul_mem' := fun c _ ⟨g, r⟩ => ⟨c • g, r.smul c⟩ }
  toFun :=
    { toFun := fun f => f.2.choose
      map_add' := fun f f' =>
        (f + f').2.choose_spec.unique (f.2.choose_spec.add f'.2.choose_spec)
      map_smul' := fun c f => (c • f).2.choose_spec.unique (f.2.choose_spec.smul c) }

theorem mem_mult {h : X → ℂ} {f : K μ} : f ∈ (mult h μ).domain ↔ ∃ g, Rel h f g := Iff.rfl

theorem mult_rel {h : X → ℂ} (f : (mult h μ).domain) : Rel h (f : K μ) (mult h μ f) :=
  f.2.choose_spec

theorem mult_eq {h : X → ℂ} {f g : K μ} (r : Rel h f g) :
    ∃ hf : f ∈ (mult h μ).domain, mult h μ ⟨f, hf⟩ = g :=
  ⟨⟨g, r⟩, (mult_rel ⟨f, ⟨g, r⟩⟩).unique r⟩

end Arche.Lessons.Unbounded.Multiplication

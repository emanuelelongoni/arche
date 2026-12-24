import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic

/-!
# Periodic functions of several variables

The sum of the translates of a function on `ℝⁿ` by the integral vectors is periodic, and its
Fourier coefficients are integrals over `ℝⁿ`. This is the part of the first step of
nt.tate.poisson.proof that does not mention the number field.
-/

open Set Filter Topology MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace Arche.Lessons.TateThesis.Torus

variable {n : Type*} [Fintype n]

/-- An integral vector as a real vector. -/
def vec (m : n → ℤ) : n → ℝ := fun i => m i

/-- The character `e^{-2πi (k,s)}`. -/
def ch (k : n → ℤ) (s : n → ℝ) : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (∑ i, k i * s i : ℝ))

/-- The half-open unit cube. -/
def cube (n : Type*) : Set (n → ℝ) := {x | ∀ i, x i ∈ Ioc 0 1}

/-- On every bounded set the translates are dominated by a convergent series. -/
def Dominated (G : (n → ℝ) → ℂ) : Prop :=
  ∀ R : ℝ, ∃ u : (n → ℤ) → ℝ, Summable u ∧ ∀ s, ‖s‖ ≤ R → ∀ m, ‖G (s + vec m)‖ ≤ u m

lemma continuous_ch (k : n → ℤ) : Continuous (ch k) := by unfold ch; fun_prop

lemma norm_ch (k : n → ℤ) (s : n → ℝ) : ‖ch k s‖ = 1 := by
  rw [ch, show -2 * Real.pi * Complex.I * ((∑ i, k i * s i : ℝ) : ℂ) =
    ((-2 * Real.pi * ∑ i, k i * s i : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ch_add_vec (k m : n → ℤ) (s : n → ℝ) : ch k (s + vec m) = ch k s := by
  rw [ch, ch, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-∑ i, k i * m i, ?_⟩
  simp only [Pi.add_apply, vec, mul_add, Finset.sum_add_distrib]
  push_cast; ring

lemma mFourier_eq (k : n → ℤ) (s : n → ℝ) :
    UnitAddTorus.mFourier (-k) (fun i => (s i : UnitAddCircle)) = ch k s := by
  change ∏ i, AddCircle.fourier ((-k) i) (s i : UnitAddCircle) = _
  rw [Finset.prod_congr rfl fun i _ => AddCircle.fourier_coe_apply, ← Complex.exp_sum, ch]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

/-- The translates of the cube cover the space, each point once. -/
lemma existsUnique_cube (x : n → ℝ) : ∃! m : n → ℤ, x - vec m ∈ cube n := by
  refine ⟨fun i => ⌈x i⌉ - 1, fun i => ?_, fun m hm => funext fun i => ?_⟩
  · simp only [Pi.sub_apply, vec, mem_Ioc]
    push_cast
    constructor <;> linarith [Int.ceil_lt_add_one (x i), Int.le_ceil (x i)]
  · have h := hm i
    simp only [Pi.sub_apply, vec, mem_Ioc] at h
    have : ⌈x i⌉ = m i + 1 := Int.ceil_eq_iff.2 (by push_cast; constructor <;> linarith)
    rw [this]; ring

lemma measurableSet_cube : MeasurableSet (cube n) := by
  have : cube n = univ.pi fun _ => Ioc 0 1 := by ext; simp [cube]
  rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- The integral over `ℝⁿ` is the sum of the integrals over the translates of the cube. -/
lemma hasSum_cube {f : (n → ℝ) → ℂ} (hf : Integrable f) :
    HasSum (fun m : n → ℤ => ∫ s in cube n, f (s + vec m)) (∫ s, f s) := by
  let A : (n → ℤ) → Set (n → ℝ) := fun m => (· - vec m) ⁻¹' cube n
  have h1 : ⋃ m, A m = univ := eq_univ_of_forall fun x =>
    mem_iUnion.2 (existsUnique_cube x).exists
  have h2 : Pairwise (Function.onFun Disjoint A) := fun m m' hne =>
    Set.disjoint_left.2 fun x hx hx' => hne ((existsUnique_cube x).unique hx hx')
  have h3 := hasSum_integral_iUnion (f := f) (μ := volume) (s := A)
    (fun m => measurableSet_cube.preimage (measurable_id.sub_const _)) h2 (by rw [h1]; exact hf.integrableOn)
  rw [h1, setIntegral_univ] at h3
  refine h3.congr_fun fun m => ?_
  have := (measurePreserving_sub_right volume (vec m)).setIntegral_preimage_emb
    (MeasurableEquiv.subRight (vec m)).measurableEmbedding (fun s => f (s + vec m)) (cube n)
  simp only [sub_add_cancel] at this
  exact this.symm

variable {G : (n → ℝ) → ℂ}

/-- The sum of the translates. -/
def per (G : (n → ℝ) → ℂ) (s : n → ℝ) : ℂ := ∑' m : n → ℤ, G (s + vec m)

lemma continuous_per (hG : Continuous G) (hd : Dominated G) : Continuous (per G) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨u, hu, h⟩ := hd (‖x‖ + 1)
  have := continuousOn_tsum (f := fun m s => G (s + vec m)) (s := Metric.closedBall 0 (‖x‖ + 1))
    (fun m => (hG.comp (continuous_id.add continuous_const)).continuousOn) hu
    fun m s hs => h s (by simpa using hs) m
  exact this.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simp))

lemma per_add (m : n → ℤ) (s : n → ℝ) : per G (s + vec m) = per G s := by
  rw [per, per, ← Equiv.tsum_eq (Equiv.addLeft m) (fun k => G (s + vec k))]
  refine tsum_congr fun k => ?_
  congr 1
  funext i
  simp only [Pi.add_apply, vec, Equiv.coe_addLeft]
  push_cast; ring

/-- The projection of `ℝⁿ` onto the torus. -/
def proj (n : Type*) : C(n → ℝ, UnitAddTorus n) :=
  ⟨fun s i => (s i : UnitAddCircle), by fun_prop⟩

lemma isQuotientMap_proj : IsQuotientMap (proj n) :=
  (IsOpenQuotientMap.piMap fun _ : n =>
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ)))).isQuotientMap

lemma factors : Function.FactorsThrough (per G) (proj n) := fun s t h => by
    have h' (i) : ∃ k : ℤ, k • (1 : ℝ) = t i - s i := by
      have := (QuotientAddGroup.eq_iff_sub_mem.1 (congrFun h i).symm)
      exact AddSubgroup.mem_zmultiples_iff.1 this
    choose k hk using h'
    have : t = s + vec k := by
      funext i; have := hk i; simp [vec] at *; linarith
    change per G s = per G t
    rw [this, per_add]

/-- The sum of the translates as a function on the torus. -/
def perT (hG : Continuous G) (hd : Dominated G) : C(UnitAddTorus n, ℂ) :=
  isQuotientMap_proj.lift ⟨per G, continuous_per hG hd⟩ factors

lemma perT_proj (hG : Continuous G) (hd : Dominated G) (s : n → ℝ) :
    perT hG hd (proj n s) = per G s :=
  DFunLike.congr_fun (isQuotientMap_proj.lift_comp (f := proj n) ⟨per G, continuous_per hG hd⟩ factors) s

lemma finite_cube : IsFiniteMeasure (volume.restrict (cube n)) := ⟨by
  have : cube n = univ.pi fun _ => Ioc 0 1 := by ext; simp [cube]
  rw [Measure.restrict_apply_univ, this, volume_pi_pi]; simp⟩

lemma norm_le_of_mem_cube {s : n → ℝ} (hs : s ∈ cube n) : ‖s‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_of_pos (hs i).1]; exact (hs i).2

/-- Sum and integral over the cube may be exchanged. -/
lemma hasSum_translates {H : (n → ℝ) → ℂ} (hH : Continuous H) (hd : Dominated H) :
    HasSum (fun m : n → ℤ => ∫ s in cube n, H (s + vec m)) (∫ s in cube n, per H s) := by
  obtain ⟨u, hu, h⟩ := hd 1
  have := finite_cube (n := n)
  have all {P : (n → ℝ) → Prop} (hP : ∀ s ∈ cube n, P s) :
      ∀ᵐ s ∂volume.restrict (cube n), P s :=
    (ae_restrict_iff' measurableSet_cube).2 (Eventually.of_forall hP)
  refine hasSum_integral_of_dominated_convergence (fun m _ => u m)
    (fun m => (hH.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (fun m => all fun s hs => h s (norm_le_of_mem_cube hs) m)
    (Eventually.of_forall fun _ => hu) (integrable_const _) (all fun s hs => ?_)
  exact (Summable.of_norm_bounded hu (h s (norm_le_of_mem_cube hs))).hasSum

lemma integral_cube_per {H : (n → ℝ) → ℂ} (hH : Continuous H) (hd : Dominated H)
    (hi : Integrable H) : ∫ s in cube n, per H s = ∫ s, H s :=
  (hasSum_translates hH hd).unique (hasSum_cube hi)

/-- The Fourier coefficients of the sum of the translates are integrals over `ℝⁿ`. -/
lemma coefficient (hG : Continuous G) (hd : Dominated G) (hi : Integrable G) (k : n → ℤ) :
    UnitAddTorus.mFourierCoeff (perT hG hd) k = ∫ s, ch k s * G s := by
  have hH : Continuous fun s => ch k s * G s := (continuous_ch k).mul hG
  have nH (s) : ‖ch k s * G s‖ = ‖G s‖ := by rw [norm_mul, norm_ch, one_mul]
  have hi' : Integrable fun s => ch k s * G s :=
    hi.norm.mono' hH.aestronglyMeasurable (Eventually.of_forall fun s => (nH s).le)
  have hd' : Dominated fun s => ch k s * G s := fun R => by
    obtain ⟨u, hu, h⟩ := hd R
    exact ⟨u, hu, fun s hs m => (nH _).trans_le (h s hs m)⟩
  have e (s) : per (fun s => ch k s * G s) s = ch k s * per G s := by
    simp only [per, ch_add_vec, tsum_mul_left]
  have c : {x : n → ℝ | ∀ i, x i ∈ Ioc ((0 : n → ℝ) i) ((0 : n → ℝ) i + 1)} = cube n := by
    ext x; simp [cube]
  have f (s : n → ℝ) : (UnitAddTorus.mFourier (-k) fun i => (s i : UnitAddCircle)) •
      (perT hG hd fun i => (s i : UnitAddCircle)) = per (fun s => ch k s * G s) s := by
    rw [mFourier_eq, e, smul_eq_mul]
    exact congrArg (ch k s * ·) (perT_proj hG hd s)
  have h1 : ∫ s in cube n, per (fun s => ch k s * G s) s = ∫ s, ch k s * G s :=
    integral_cube_per hH hd' hi'
  have h2 := UnitAddTorus.mFourierCoeff_eq_integral (perT hG hd) k 0
  rw [c] at h2
  rw [h2, ← h1]
  exact congrArg (fun F : (n → ℝ) → ℂ => ∫ s in cube n, F s) (funext f)

/-- If the Fourier coefficients form an absolutely convergent series, the sum of the translates
is its Fourier series, and at the origin this is Poisson's formula. -/
theorem poisson (hG : Continuous G) (hd : Dominated G) (hi : Integrable G)
    (hs : Summable fun k : n → ℤ => ∫ s, ch k s * G s) :
    ∑' m : n → ℤ, G (vec m) = ∑' k : n → ℤ, ∫ s, ch k s * G s := by
  have e : UnitAddTorus.mFourierCoeff (perT hG hd) = fun k => ∫ s, ch k s * G s :=
    funext (coefficient hG hd hi)
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := perT hG hd)
    (by rw [e]; exact hs) (proj n 0)
  have h0 (k : n → ℤ) : UnitAddTorus.mFourier k (proj n 0) = 1 := by
    have := mFourier_eq (-k) 0
    rw [neg_neg] at this
    refine Eq.trans this ?_
    simp [ch]
  rw [perT_proj] at h
  simp only [h0, smul_eq_mul, mul_one, e] at h
  rw [h.tsum_eq, per]
  simp only [zero_add]

end Arche.Lessons.TateThesis.Torus

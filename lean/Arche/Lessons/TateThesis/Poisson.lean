import Arche.Lessons.TateThesis.Transform
import Arche.Lessons.TateThesis.Torus
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Poisson's summation formula on the adeles: the finite places choose a lattice
-/

open Set Filter Topology MeasureTheory IsDedekindDomain NumberField NumberField.mixedEmbedding
open SchwartzMap Module
open scoped Classical RestrictedProduct NumberField.AdeleRing nonZeroDivisors
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.Adeles.ClassNumber Arche.Lessons.TateThesis.Shared
open Arche.Lessons.TateThesis.Finite Arche.Lessons.TateThesis.Infinite
open Arche.Lessons.TateThesis.Transform Arche.Lessons.TateThesis.Torus
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.Poisson

variable {K : Type*} [Field K] [NumberField K]

/-- The elements of a fractional ideal. -/
abbrev El (I : Frac K) := {x : K // x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)}

/-- A number as an element of `K∞`. -/
abbrev ι (x : K) : mixedSpace K := mixedEmbedding K x

/-- Step 1. A Schwartz function decays faster than every power, so its values on a lattice and on
all translates of it by bounded vectors are dominated by one convergent series. -/
lemma decay (g : 𝓢(mixedSpace K, ℂ)) (J : Frac K) (R : ℝ) :
    ∃ u : El J → ℝ, Summable u ∧ ∀ c, ‖c‖ ≤ R → ∀ x : El J, ‖g (c + ι x.1)‖ ≤ u x := by
  let b := fractionalIdealLatticeBasis K J
  let Λ := Submodule.span ℤ (Set.range b)
  let f : El J → Λ := fun x => ⟨ι x.1, (mem_span_fractionalIdealLatticeBasis K J).2 ⟨x.1, x.2, rfl⟩⟩
  have hf : Function.Injective f := fun x y h =>
    Subtype.ext ((mixedEmbedding_injective K) (congrArg Subtype.val h))
  obtain ⟨k, hk⟩ := exists_nat_gt (Module.finrank ℤ Λ : ℝ)
  have s1 := (ZLattice.summable_norm_rpow Λ (-(k : ℝ)) (by linarith)).comp_injective hf
  let C := 2 ^ k * ((Finset.Iic (k, 0)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) g
  have hC (x) : (1 + ‖x‖) ^ k * ‖g x‖ ≤ C := by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl g x
    rwa [norm_iteratedFDeriv_zero] at this
  have hC0 : 0 ≤ C := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hC 0)
  let A := (1 + |R|) ^ k * C
  have s2 : Summable fun x : El J => if x.1 = 0 then C else 0 :=
    summable_of_hasFiniteSupport ((Set.finite_singleton (⟨0, FractionalIdeal.zero_mem _⟩ : El J)).subset
      fun x hx => by
        by_contra h
        exact hx (ite_eq_right fun h' => h (Subtype.ext h')))
  refine ⟨fun x => A * ‖f x‖ ^ (-(k : ℝ)) + if x.1 = 0 then C else 0, (s1.mul_left A).add s2,
    fun c hc x => ?_⟩
  beta_reduce
  by_cases h : x.1 = 0
  · rw [ite_eq_left h]
    have h1 : ‖g (c + ι x.1)‖ ≤ C := by
      refine le_trans (le_mul_of_one_le_left (norm_nonneg _) ?_) (hC _)
      exact one_le_pow₀ (by linarith [norm_nonneg (c + ι x.1)])
    have : 0 ≤ A * ‖f x‖ ^ (-(k : ℝ)) := mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  · rw [ite_eq_right h, add_zero]
    have hz : 0 < ‖f x‖ := by
      have h1 : ι x.1 ≠ 0 := fun h' => h ((map_eq_zero (mixedEmbedding K)).1 h')
      exact (norm_pos_iff (a := ι x.1)).2 h1
    have h1 : ‖f x‖ ≤ (1 + |R|) * (1 + ‖c + ι x.1‖) := by
      have h2 : ‖ι x.1‖ ≤ ‖c + ι x.1‖ + ‖c‖ := by
        simpa using norm_sub_le (c + ι x.1) c
      have h3 : ‖c‖ ≤ |R| := hc.trans (le_abs_self R)
      change ‖ι x.1‖ ≤ _
      nlinarith [norm_nonneg (c + ι x.1), abs_nonneg R]
    rw [Real.rpow_neg hz.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hz k)]
    calc ‖g (c + ι x.1)‖ * ‖f x‖ ^ k
        ≤ ‖g (c + ι x.1)‖ * ((1 + |R|) * (1 + ‖c + ι x.1‖)) ^ k := by gcongr
      _ = (1 + |R|) ^ k * ((1 + ‖c + ι x.1‖) ^ k * ‖g (c + ι x.1)‖) := by rw [mul_pow]; ring
      _ ≤ A := mul_le_mul_of_nonneg_left (hC _) (by positivity)

lemma summable_lattice (g : 𝓢(mixedSpace K, ℂ)) (J : Frac K) (c : mixedSpace K) :
    Summable fun x : El J => ‖g (c + ι x.1)‖ := by
  obtain ⟨u, hu, h⟩ := decay g J ‖c‖
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h c le_rfl) hu

section
variable (I : Frac K)

/-- The indices of a basis of `I`. -/
abbrev Ix := Module.Free.ChooseBasisIndex ℤ I

/-- A basis `ω_j` of `I` over `ℤ`. -/
abbrev om : Basis (Ix I) ℚ K := basisOfFractionalIdeal K I

/-- The basis of `I` as a basis of the real space `K∞`. -/
abbrev bas : Basis (Ix I) ℝ (mixedSpace K) := fractionalIdealLatticeBasis K I

lemma isBasisOf_om : IsBasisOf (om I) I := fun x => by
  have h := mem_span_basisOfFractionalIdeal K (I := I) (x := x)
  rw [(om I).mem_span_iff_repr_mem ℤ] at h
  exact h.symm.trans (forall_congr' fun i => ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩)

/-- The integral vectors correspond to the elements of the ideal. -/
def coords {ω : Basis (Ix I) ℚ K} {J : Frac K} (h : IsBasisOf ω J) : (Ix I → ℤ) ≃ El J :=
  Equiv.ofBijective (fun k => ⟨∑ i, k i • ω i, h.sum_mem k⟩) ⟨fun k l hkl => by
    have h1 : ∑ i, (k i : ℚ) • ω i = ∑ i, (l i : ℚ) • ω i := by
      simpa only [Int.cast_smul_eq_zsmul] using congrArg Subtype.val hkl
    funext i
    have h2 := congrArg (fun x => ω.repr x i) h1
    simp only [ω.repr_sum_self] at h2
    exact_mod_cast h2, fun x => by
    obtain ⟨k, hk⟩ := h.eq_sum x.2
    exact ⟨k, Subtype.ext hk.symm⟩⟩

/-- The linear map `s ↦ ∑ s_j ω_j` from `ℝⁿ` to `K∞`. -/
def Lin : (Ix I → ℝ) ≃L[ℝ] mixedSpace K := (bas I).equivFunL.symm

lemma Lin_apply (s : Ix I → ℝ) : Lin I s = ∑ j, s j • ι (om I j) := by
  refine ((bas I).equivFun_symm_apply s).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [fractionalIdealLatticeBasis_apply]

/-- The covolume of the lattice `I`, for the measure on `K∞`, is `√|d| N(I)`. -/
lemma covolume : mu K (ZSpan.fundamentalDomain (bas I)) =
    ENNReal.ofReal (√|(discr K : ℝ)| * N I) := by
  rw [mu, smul_apply, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, smul_eq_mul]
  have h1 : ((NNReal.sqrt ‖discr K‖₊ : NNReal) : ENNReal) = ENNReal.ofReal √|(discr K : ℝ)| := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (Real.sqrt_nonneg _)]
    congr 1
    apply NNReal.eq
    simp [Int.norm_eq_abs]
  have h2 : (2 : ENNReal) ^ r₂ K * 2⁻¹ ^ r₂ K = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  rw [h1, ENNReal.ofReal_mul (Real.sqrt_nonneg _), N,
    show ∀ a b c d : ENNReal, a * (b * (c * d)) = (a * c) * (d * b) from fun a b c d => by ring, h2,
    one_mul]

/-- The change of variables `x = ∑ s_j ω_j`. -/
lemma map_Lin : (volume : Measure (Ix I → ℝ)).map (Lin I) =
    ENNReal.ofReal (√|(discr K : ℝ)| * N I)⁻¹ • mu K := by
  let ν := (volume : Measure (Ix I → ℝ)).map (Lin I)
  have : ν.IsAddHaarMeasure := (Lin I).isAddHaarMeasure_map volume
  have h1 : ν = Measure.addHaarScalarFactor ν (mu K) • mu K := Measure.isAddLeftInvariant_eq_smul _ _
  have h2 : ν (ZSpan.fundamentalDomain (bas I)) = 1 := by
    have e : (Lin I) ⁻¹' ZSpan.fundamentalDomain (bas I) = univ.pi fun _ => Ico 0 1 := by
      ext s
      have : ⇑((bas I).repr (Lin I s)) = s := (bas I).equivFun.apply_symm_apply s
      simp only [mem_preimage, ZSpan.mem_fundamentalDomain, this, mem_univ_pi]
    rw [Measure.map_apply (Lin I).continuous.measurable (ZSpan.fundamentalDomain_measurableSet _),
      e, volume_pi_pi]
    simp
  have pos : 0 < √|(discr K : ℝ)| * N I := mul_pos (Real.sqrt_pos.2
    (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K)))) (N_pos I)
  change ν = _
  rw [h1]
  rw [h1, smul_apply, covolume, ENNReal.smul_def, smul_eq_mul] at h2
  rw [ENNReal.smul_def, ENNReal.eq_inv_of_mul_eq_one_left h2, ENNReal.ofReal_inv_of_pos pos]

lemma integral_Lin (f : mixedSpace K → ℂ) :
    ∫ s, f (Lin I s) = ((√|(discr K : ℝ)| * N I)⁻¹ : ℝ) * ∫ x, f x ∂mu K := by
  have h := (Lin I).toHomeomorph.measurableEmbedding.integral_map (μ := volume) f
  refine h.symm.trans ?_
  change ∫ x, f x ∂(volume.map (Lin I)) = _
  rw [map_Lin, integral_smul_measure, ENNReal.toReal_ofReal
    (inv_nonneg.2 (mul_nonneg (Real.sqrt_nonneg _) (N_pos I).le)), Complex.real_smul]

/-- For the dual basis `η_j` and `y = ∑ k_j η_j` we have `T(y ∑ s_j ω_j) = ∑ k_j s_j`. -/
lemma T_dual (k : Ix I → ℤ) (s : Ix I → ℝ) :
    T (Lin I s * ι (coords I (isBasisOf_om I).dual k).1) = ∑ i, k i * s i := by
  have T_sum (f : Ix I → mixedSpace K) : T (∑ i, f i) = ∑ i, T (f i) :=
    map_sum (AddMonoidHom.mk' T T_add) f _
  rw [Lin_apply, Finset.sum_mul, T_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, T_smul, ← map_mul, T_mixedEmbedding, mul_comm]
  congr 1
  change ((Algebra.trace ℚ K (om I j * ∑ i, k i • (om I).traceDual i) : ℚ) : ℝ) = _
  rw [Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_zsmul, Basis.trace_mul_traceDual]
  simp

end

/-- `∫ g(x) e^{-2πi T((x - c) y)} dx = ĝ(y) e^{2πi T(cy)}`. -/
lemma integral_shift (g : 𝓢(mixedSpace K, ℂ)) (c y : mixedSpace K) :
    ∫ x, g (c + x) * chi (x * y) ∂mu K = F g y * Complex.exp (2 * Real.pi * Complex.I * T (c * y)) := by
  have h2 (x : mixedSpace K) : g (c + x) * chi (x * y) =
      (fun x => g x * chi (x * y) * chi (-(c * y))) (c + x) := by
    beta_reduce
    rw [mul_assoc, ← chi_add]; congr 2; ring
  have h3 : T (-(c * y)) = - T (c * y) := by
    rw [← neg_one_smul ℝ, T_smul]; ring
  have h4 : chi (-(c * y)) = Complex.exp (2 * Real.pi * Complex.I * T (c * y)) := by
    rw [chi, h3]; congr 1; push_cast; ring
  rw [F_apply, ← h4, ← integral_mul_const,
    ← integral_add_left_eq_self (fun x => g x * chi (x * y) * chi (-(c * y))) c]
  exact congrArg (fun f : mixedSpace K → ℂ => ∫ s, f s ∂mu K) (funext h2)

/-- Step 1. Poisson's formula for an ideal. The function `h(s) = ∑_m g(c + ∑ (s_j + m_j) ω_j)` is
continuous and periodic, its Fourier coefficients are `ĝ(y) e^{2πi T(cy)} / (√|d| N(I))`, and they
form an absolutely convergent series. -/
theorem poisson_ideal (g : 𝓢(mixedSpace K, ℂ)) (I : Frac K) (c : mixedSpace K) :
    ∑' x : El I, g (c + ι x.1) = ((√|(discr K : ℝ)| * N I)⁻¹ : ℝ) *
      ∑' y : El (dualFrac I), F g (ι y.1) * Complex.exp (2 * Real.pi * Complex.I * T (c * ι y.1)) := by
  let G : (Ix I → ℝ) → ℂ := fun s => g (c + Lin I s)
  let E₁ := coords I (isBasisOf_om I)
  let E₂ := coords I (isBasisOf_om I).dual
  have hG : Continuous G := g.continuous.comp (continuous_const.add (Lin I).continuous)
  have lv (m : Ix I → ℤ) : Lin I (vec m) = ι (E₁ m).1 := by
    change _ = mixedEmbedding K (∑ i, m i • om I i)
    rw [Lin_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, vec, Int.cast_smul_eq_zsmul]
  have hd : Dominated G := fun R => by
    obtain ⟨u, hu, h⟩ := decay g I (‖c‖ + ‖(Lin I : (Ix I → ℝ) →L[ℝ] mixedSpace K)‖ * |R|)
    refine ⟨fun m => u (E₁ m), hu.comp_injective E₁.injective, fun s hs m => ?_⟩
    have := h (c + Lin I s) ((norm_add_le _ _).trans (by
      gcongr
      refine ((Lin I : (Ix I → ℝ) →L[ℝ] mixedSpace K).le_opNorm s).trans ?_
      gcongr; exact hs.trans (le_abs_self R))) (E₁ m)
    simp only [G, map_add, lv, ← add_assoc]
    exact this
  have hi : Integrable G := by
    have h1 : Integrable (fun x => g (c + x)) (mu K) :=
      (g.integrable (μ := mu K)).comp_add_left c
    have h2 : Integrable (fun x => g (c + x)) (volume.map (Lin I)) := by
      rw [map_Lin]; exact h1.smul_measure ENNReal.ofReal_ne_top
    exact ((Lin I).toHomeomorph.measurableEmbedding.integrable_map_iff).1 h2
  -- the Fourier coefficients
  have coef (k : Ix I → ℤ) : ∫ s, ch k s * G s = ((√|(discr K : ℝ)| * N I)⁻¹ : ℝ) *
      (F g (ι (E₂ k).1) * Complex.exp (2 * Real.pi * Complex.I * T (c * ι (E₂ k).1))) := by
    have h1 (s) : ch k s * G s =
        (fun x => g (c + x) * chi (x * ι (E₂ k).1)) (Lin I s) := by
      simp only [G, chi]
      rw [T_dual, ch, mul_comm]
    rw [← integral_shift, ← integral_Lin I (fun x => g (c + x) * chi (x * ι (E₂ k).1))]
    exact congrArg (fun F : (Ix I → ℝ) → ℂ => ∫ s, F s) (funext h1)
  have hs : Summable fun k : Ix I → ℤ => ∫ s, ch k s * G s := by
    simp only [coef]
    refine Summable.mul_left _ (Summable.of_norm ?_)
    have := (summable_lattice (F g) (dualFrac I) 0).comp_injective E₂.injective
    refine this.congr fun k => ?_
    rw [norm_mul, show 2 * Real.pi * Complex.I * (T (c * ι (E₂ k).1) : ℂ) =
      ((2 * Real.pi * T (c * ι (E₂ k).1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    simp
  have h := Torus.poisson hG hd hi hs
  rw [← E₁.tsum_eq, ← E₂.tsum_eq, ← tsum_mul_left]
  simp only [G, lv, coef] at h
  exact h

/-! ### Step 2. The formula on the adeles -/

/-- An element of `K` as an adele. -/
abbrev ad (x : K) : 𝔸[K] := algebraMap K 𝔸[K] x

lemma tensor_ad (g : 𝓢(mixedSpace K, ℂ)) (φ : 𝔸ᶠ[K] → ℂ) (x : K) :
    tensor g φ (ad x) = g (ι x) * φ (fin x) := by
  have h1 : Transform.inf (algebraMap K 𝔸[K] x).1 = mixedEmbedding K x :=
    (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K).symm
  rw [tensor, h1]; rfl

/-- Step 2. By the approximation we may take `c ∈ K`. -/
lemma ind_eq (c : 𝔸ᶠ[K]) (I : Frac K) : ∃ c₀ : K, ind c I = ind (fin c₀) I := by
  obtain ⟨c₀, h⟩ := approx_ideal I c
  refine ⟨c₀, funext fun x => ?_⟩
  have : x - c ∈ hat I ↔ x - fin c₀ ∈ hat I := by
    rw [← sub_add_sub_cancel x c (fin c₀)]
    exact ((hat I).add_mem_cancel_right h).symm
  simp only [ind, this]

/-- Step 2. For `x ∈ K` we have `φ(x) = 1` if and only if `x - c ∈ I`. -/
lemma ind_fin (c₀ : K) (I : Frac K) (x : K) : ind (fin c₀) I (fin x) =
    if x - c₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) then 1 else 0 := by
  have : fin x - fin c₀ ∈ hat I ↔ x - c₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← fin_mem_hat, fin, fin, fin, map_sub]
  simp only [ind, this]

/-- The elements `c + x` with `x ∈ I`. -/
lemma shift_inj (c₀ : K) (I : Frac K) : Function.Injective fun x : El I => c₀ + x.1 :=
  fun _ _ h => Subtype.ext (add_left_cancel h)

lemma support_shift (c₀ : K) (I : Frac K) (h : K → ℂ) (x : K)
    (hx : x ∉ range fun x : El I => c₀ + x.1) : h x * ind (fin c₀) I (fin x) = 0 := by
  rw [ind_fin, ite_eq_right fun h' => hx ⟨⟨_, h'⟩, add_sub_cancel _ _⟩, mul_zero]

lemma value_shift (c₀ : K) (I : Frac K) (h : K → ℂ) (x : El I) :
    h (c₀ + x.1) * ind (fin c₀) I (fin (c₀ + x.1)) = h (c₀ + x.1) := by
  rw [ind_fin, add_sub_cancel_left, ite_eq_left x.2, mul_one]

lemma tsum_shift (c₀ : K) (I : Frac K) (h : K → ℂ) :
    ∑' x : K, h x * ind (fin c₀) I (fin x) = ∑' x : El I, h (c₀ + x.1) := by
  rw [← (shift_inj c₀ I).tsum_eq (f := fun x => h x * ind (fin c₀) I (fin x))
    (Function.support_subset_iff'.2 (support_shift c₀ I h))]
  exact tsum_congr (value_shift c₀ I h)

/-- Both sums converge absolutely. -/
theorem summable_S {f : 𝔸[K] → ℂ} (hf : f ∈ S K) : Summable fun x : K => ‖f (ad x)‖ := by
  suffices Summable fun x : K => f (ad x) from this.norm
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, φ, h, rfl⟩ := hf
    simp only [tensor_ad]
    refine induction_LC (P := fun φ => Summable fun x : K => g (ι x) * φ (fin x))
      ?_ ?_ ?_ ?_ h
    · simp
    · intro c I
      obtain ⟨c₀, h⟩ := ind_eq c I
      rw [h, ← (shift_inj c₀ I).summable_iff (support_shift c₀ I fun x => g (ι x))]
      refine Summable.of_norm ((summable_lattice g I (ι c₀)).congr fun x => ?_)
      rw [Function.comp_apply, value_shift c₀ I (fun x => g (ι x)),
        show ι (c₀ + x.1) = ι c₀ + ι x.1 from map_add _ _ _]
    · intro φ ψ _ _ h1 h2
      simpa only [mul_add] using h1.add h2
    · intro a φ _ h1
      simpa only [mul_left_comm] using h1.mul_left a
  | zero => simp
  | add f g _ _ h1 h2 => exact h1.add h2
  | smul c f _ h1 => exact h1.mul_left c

/-- Step 2. The case where `φ` is `1` on `c + Î` and `0` elsewhere. The left side is
`∑_{x ∈ I} f_∞(c + x)`, and the right side is that of Step 1. -/
theorem poisson_ind (g : 𝓢(mixedSpace K, ℂ)) (c : 𝔸ᶠ[K]) (I : Frac K) :
    ∑' x : K, tensor g (ind c I) (ad x) = ∑' y : K, hatA (tensor g (ind c I)) (ad y) := by
  obtain ⟨c₀, h⟩ := ind_eq c I
  have r (y : K) : hatA (tensor g (ind c I)) (ad y) = ((√|(discr K : ℝ)| * N I)⁻¹ : ℝ) *
      ((F g (ι y) * Complex.exp (2 * Real.pi * Complex.I * T (ι c₀ * ι y))) *
        ind (fin (0 : K)) (dualFrac I) (fin y)) := by
    have h1 : psi (fin c₀ * fin y) = Complex.exp (2 * Real.pi * Complex.I * T (ι c₀ * ι y)) := by
      rw [fin_mul, psi_fin, e, ← map_mul, T_mixedEmbedding]
      push_cast; rfl
    have h2 : (0 : 𝔸ᶠ[K]) = fin (0 : K) := (map_zero _).symm
    rw [(hatA_tensor g (IsLC_ind c I) _).2, tensor_ad, h, hatF_ind, h1, h2]
    ring
  have l (x : K) : tensor g (ind c I) (ad x) = g (ι x) * ind (fin c₀) I (fin x) := by
    rw [tensor_ad, h]
  rw [tsum_congr l, tsum_congr r, tsum_mul_left, tsum_shift c₀ I (fun x => g (ι x)),
    tsum_shift 0 (dualFrac I)
      (fun y => F g (ι y) * Complex.exp (2 * Real.pi * Complex.I * T (ι c₀ * ι y)))]
  simp only [zero_add, map_add]
  exact poisson_ideal g I (ι c₀)

/-- Step 2. The first formula. Both sides are linear in `f`. -/
theorem poisson_adeles {f : 𝔸[K] → ℂ} (hf : f ∈ S K) :
    ∑' x : K, f (ad x) = ∑' y : K, hatA f (ad y) := by
  have add {f g : 𝔸[K] → ℂ} (hf : f ∈ S K) (hg : g ∈ S K)
      (h1 : ∑' x : K, f (ad x) = ∑' y : K, hatA f (ad y))
      (h2 : ∑' x : K, g (ad x) = ∑' y : K, hatA g (ad y)) :
      ∑' x : K, (f + g) (ad x) = ∑' y : K, hatA (f + g) (ad y) := by
    rw [hatA_add hf hg]
    simp only [Pi.add_apply]
    rw [(summable_S hf).of_norm.tsum_add (summable_S hg).of_norm,
      (summable_S (hatA_mem hf).1).of_norm.tsum_add (summable_S (hatA_mem hg).1).of_norm, h1, h2]
  have smul (c : ℂ) {f : 𝔸[K] → ℂ} (hf : f ∈ S K)
      (h1 : ∑' x : K, f (ad x) = ∑' y : K, hatA f (ad y)) :
      ∑' x : K, (c • f) (ad x) = ∑' y : K, hatA (c • f) (ad y) := by
    rw [hatA_smul hf]
    simp only [Pi.smul_apply, smul_eq_mul, tsum_mul_left, h1]
  have zero : ∑' x : K, (0 : 𝔸[K] → ℂ) (ad x) = ∑' y : K, hatA (0 : 𝔸[K] → ℂ) (ad y) := by
    have e : hatA (0 : 𝔸[K] → ℂ) = 0 := by
      simpa using hatA_smul (Submodule.zero_mem (S K)) 0
    rw [e]
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, φ, h, rfl⟩ := hf
    refine induction_LC (P := fun φ => ∑' x : K, tensor g φ (ad x) =
      ∑' y : K, hatA (tensor g φ) (ad y)) ?_ (poisson_ind g) ?_ ?_ h
    · have e : tensor g (fun _ => 0) = 0 := funext fun x => mul_zero _
      rw [e]; exact zero
    · intro φ ψ h1 h2 p1 p2
      have e : tensor g (fun x => φ x + ψ x) = tensor g φ + tensor g ψ :=
        funext fun x => mul_add _ _ _
      rw [e]; exact add (tensor_mem h1) (tensor_mem h2) p1 p2
    · intro a φ h1 p1
      have e : tensor g (fun x => a * φ x) = a • tensor g φ := funext fun x => mul_left_comm _ _ _
      rw [e]; exact smul a (tensor_mem h1) p1
  | zero => exact zero
  | add f g hf hg h1 h2 => exact add hf hg h1 h2
  | smul c f hf h1 => exact smul c hf h1

/-- Step 3. The second formula is the first one for `f_a(x) = f(ax)`. -/
theorem poisson_idele {f : 𝔸[K] → ℂ} (hf : f ∈ S K) (a : 𝔸[K]ˣ) :
    ∑' x : K, f (a.1 * ad x) = ((ideleAbs a)⁻¹ : ℝ) * ∑' y : K, hatA f (a⁻¹.1 * ad y) := by
  obtain ⟨h1, h2⟩ := dilate hf a
  have h3 := poisson_adeles h1
  simp only [h2] at h3
  rw [← tsum_mul_left]
  exact h3

lemma summable_idele {f : 𝔸[K] → ℂ} (hf : f ∈ S K) (a : 𝔸[K]ˣ) :
    Summable fun x : K => ‖f (a.1 * ad x)‖ := by
  have h := summable_S (f := fun x => f (a.1 * x)) (dilate hf a).1
  exact h

/-- nt.tate.poisson.proof. For a Schwartz function on the adeles both sums over the field
converge absolutely and are equal, and Step 3 applies this to `f_a(x) = f(ax)` for an idele. -/
theorem poisson (K : Type*) [Field K] [NumberField K] (f : 𝔸[K] → ℂ) (hf : f ∈ S K) :
    (Summable (fun x : K => ‖f (algebraMap K 𝔸[K] x)‖) ∧
      Summable (fun y : K => ‖hatA f (algebraMap K 𝔸[K] y)‖) ∧
      ∑' x : K, f (algebraMap K 𝔸[K] x) = ∑' y : K, hatA f (algebraMap K 𝔸[K] y)) ∧
    ∀ a : 𝔸[K]ˣ, Summable (fun x : K => ‖f (a.1 * algebraMap K 𝔸[K] x)‖) ∧
      Summable (fun y : K => ‖hatA f (a⁻¹.1 * algebraMap K 𝔸[K] y)‖) ∧
      ∑' x : K, f (a.1 * algebraMap K 𝔸[K] x) =
        ((ideleAbs a)⁻¹ : ℝ) * ∑' y : K, hatA f (a⁻¹.1 * algebraMap K 𝔸[K] y) := by
  have hf' := (hatA_mem hf).1
  exact ⟨⟨summable_S hf, summable_S hf', poisson_adeles hf⟩, fun a =>
    ⟨summable_idele hf a, summable_idele hf' a⁻¹, poisson_idele hf a⟩⟩

end Arche.Lessons.TateThesis.Poisson

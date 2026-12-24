import Arche.Lessons.CStarAlgebras.Coburn
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic

/-!
Multiplication by a continuous function on `L²` of the circle, and the Toeplitz operators `T_f`
on the sequence space. The circle carries the coordinate `t ↦ e^{it}` with `t` in `ℝ/2πℤ`.
-/

namespace Arche.Lessons.CStarAlgebras.ToeplitzOperators

open Coburn MeasureTheory Real ContinuousLinearMap

noncomputable section

instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- The angles. -/
abbrev Angles := AddCircle (2 * π)

/-- The normalised measure. -/
abbrev μ : Measure Angles := AddCircle.haarAddCircle

/-- `L²` of the circle. -/
abbrev L2 := Lp ℂ 2 μ

/-- A continuous function on the circle as a function of the angle. -/
def lift (f : C(Circle, ℂ)) : C(Angles, ℂ) :=
  f.comp ⟨AddCircle.homeomorphCircle', AddCircle.homeomorphCircle'.continuous⟩

theorem lift_coe (f : C(Circle, ℂ)) (t : ℝ) : lift f (t : Angles) = f (Circle.exp t) := rfl

theorem lift_norm (f : C(Circle, ℂ)) (x : Angles) : ‖lift f x‖ ≤ ‖f‖ := f.norm_coe_le_norm _

theorem mul_memLp (f : C(Circle, ℂ)) (h : L2) : MemLp (fun x => lift f x * h x) 2 μ :=
  (Lp.memLp h).of_le_mul ((lift f).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h))
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (lift_norm f x) (norm_nonneg _))

/-- The multiplication by `f` on `L²`. -/
def multiply (f : C(Circle, ℂ)) : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun h => (mul_memLp f h).toLp
      map_add' := fun g h => by
        refine Lp.ext ?_
        filter_upwards [(mul_memLp f (g + h)).coeFn_toLp, (mul_memLp f g).coeFn_toLp,
          (mul_memLp f h).coeFn_toLp, Lp.coeFn_add g h,
          Lp.coeFn_add (mul_memLp f g).toLp (mul_memLp f h).toLp] with x a b c d e
        rw [a, e, Pi.add_apply, b, c, d, Pi.add_apply, mul_add]
      map_smul' := fun c h => by
        refine Lp.ext ?_
        filter_upwards [(mul_memLp f (c • h)).coeFn_toLp, (mul_memLp f h).coeFn_toLp,
          Lp.coeFn_smul c h, Lp.coeFn_smul c (mul_memLp f h).toLp] with x a b d e
        rw [a, RingHom.id_apply, e, Pi.smul_apply, b, d, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    ‖f‖ fun h => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(mul_memLp f h).coeFn_toLp] with x a
      refine (congrArg norm a).trans_le ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (lift_norm f x) (norm_nonneg _)

theorem multiply_ae (f : C(Circle, ℂ)) (h : L2) :
    multiply f h =ᵐ[μ] fun x => lift f x * h x := (mul_memLp f h).coeFn_toLp

theorem multiply_norm (f : C(Circle, ℂ)) : ‖multiply f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- `f ↦` (multiplication by `f`) is a homomorphism. -/
def multiplyHom : C(Circle, ℂ) →⋆ₐ[ℂ] (L2 →L[ℂ] L2) where
  toFun := multiply
  map_one' := by
    ext1 h; refine Lp.ext ?_
    filter_upwards [multiply_ae 1 h] with x a
    rw [a]; exact one_mul _
  map_mul' f g := by
    ext1 h; refine Lp.ext ?_
    change _ =ᵐ[μ] multiply f (multiply g h)
    filter_upwards [multiply_ae (f * g) h, multiply_ae f (multiply g h), multiply_ae g h]
      with x a b c
    rw [a, b, c, ← mul_assoc]; rfl
  map_zero' := by
    ext1 h; refine Lp.ext ?_
    change _ =ᵐ[μ] (0 : L2)
    filter_upwards [multiply_ae 0 h, Lp.coeFn_zero ℂ 2 μ] with x a b
    rw [a, b]; exact zero_mul _
  map_add' f g := by
    ext1 h; refine Lp.ext ?_
    change _ =ᵐ[μ] (multiply f h + multiply g h : L2)
    filter_upwards [multiply_ae (f + g) h, multiply_ae f h, multiply_ae g h,
      Lp.coeFn_add (multiply f h) (multiply g h)] with x a b c d
    rw [a, d, Pi.add_apply, b, c, ← add_mul]; rfl
  commutes' c := by
    ext1 h; refine Lp.ext ?_
    have r : algebraMap ℂ (L2 →L[ℂ] L2) c h = c • h := by
      rw [Algebra.algebraMap_eq_smul_one]; rfl
    rw [r]
    filter_upwards [multiply_ae (algebraMap ℂ C(Circle, ℂ) c) h, Lp.coeFn_smul c h] with x a b
    rw [a, b]; rfl
  map_star' f := by
    refine (eq_adjoint_iff _ _).mpr fun g h => ?_
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [multiply_ae (star f) g, multiply_ae f h] with x a b
    rw [a, b, RCLike.inner_apply, RCLike.inner_apply, map_mul]
    have : (starRingEnd ℂ) (lift (star f) x) = lift f x := Complex.conj_conj _
    rw [this]; ring

/-- A function that acts as zero is zero. -/
theorem multiplyHom_injective : Function.Injective multiplyHom := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h1 : MemLp (fun _ : Angles => (1 : ℂ)) 2 μ := memLp_const 1
  have e : multiply f h1.toLp = 0 := DFunLike.congr_fun hf _
  have z : (lift f : Angles → ℂ) =ᵐ[μ] fun _ => 0 := by
    have a := multiply_ae f h1.toLp
    rw [e] at a
    filter_upwards [a, h1.coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with x a b c
    rw [b, c, mul_one] at a
    exact a.symm
  have z' := (Continuous.ae_eq_iff_eq μ (lift f).continuous continuous_const).mp z
  ext w
  obtain ⟨x, rfl⟩ := AddCircle.homeomorphCircle'.surjective w
  exact congrFun z' x

/-- The multiplication by `f` has the norm `max |f|`. -/
theorem multiplyHom_norm (f : C(Circle, ℂ)) : ‖multiplyHom f‖ = ‖f‖ :=
  NonUnitalStarAlgHom.norm_map multiplyHom multiplyHom_injective f

/-- `z ↦ z^j`. -/
def power (j : ℤ) : C(Circle, ℂ) := ⟨fun z => ((z ^ j : Circle) : ℂ), by fun_prop⟩

theorem power_apply (j : ℤ) (z : Circle) : power j z = (z : ℂ) ^ j := Circle.coe_zpow z j

theorem lift_power (j : ℤ) : lift (power j) = AddCircle.fourier j := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    change ((Circle.exp t ^ j : Circle) : ℂ) = AddCircle.fourier j (t : Angles)
    rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, AddCircle.toCircle_apply_mk,
      div_self two_pi_pos.ne', one_mul]

/-- `f̂(j) = (1/2π) ∫₀^{2π} f(e^{it}) e^{-ijt} dt`. -/
def coefficient (f : C(Circle, ℂ)) (j : ℤ) : ℂ :=
  1 / (2 * π) * ∫ t in (0 : ℝ)..2 * π, f (Circle.exp t) * Complex.exp (-(Complex.I * j * t))

theorem coefficient_eq (f : C(Circle, ℂ)) (j : ℤ) :
    coefficient f j = AddCircle.fourierCoeff (lift f) j := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, coefficient, Complex.real_smul]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  change f (Circle.exp t) * _ = AddCircle.fourier (-j) (t : Angles) • f (Circle.exp t)
  rw [AddCircle.fourier_coe_apply, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  field_simp

theorem powers_orthonormal :
    Orthonormal ℂ fun n : ℕ => (AddCircle.fourierLp 2 (n : ℤ) : L2) :=
  (AddCircle.orthonormal_fourier (T := 2 * π)).comp (fun n : ℕ => (n : ℤ)) Nat.cast_injective

/-- The copy of the sequence space in `L²`, with `z^k` in the place of `e_k`. -/
def embed : Seq →ₗᵢ[ℂ] L2 := powers_orthonormal.orthogonalFamily.linearIsometry

theorem embed_e (k : ℕ) : embed (e k) = AddCircle.fourierLp 2 (k : ℤ) := by
  have h : HasSum (fun n => e k n • (AddCircle.fourierLp 2 (n : ℤ) : L2)) (embed (e k)) :=
    powers_orthonormal.orthogonalFamily.hasSum_linearIsometry (e k)
  refine h.unique ?_
  convert hasSum_single k fun n hn => ?_ using 1
  · rw [e_apply, ite_eq_left rfl, one_smul]
  · rw [e_apply, ite_eq_right hn, zero_smul]

/-- `T_f u = P (f u)`: the projection on the copy of the sequence space is `embed embed*`. -/
def toeplitz (f : C(Circle, ℂ)) : Seq →L[ℂ] Seq :=
  adjoint embed.toContinuousLinearMap ∘L multiplyHom f ∘L embed.toContinuousLinearMap

/-- Step 3. `⟨T_f e_k, e_l⟩ = f̂(l - k)`. -/
theorem toeplitz_coefficient (f : C(Circle, ℂ)) (k l : ℕ) :
    inner ℂ (e l) (toeplitz f (e k)) = coefficient f ((l : ℤ) - k) := by
  refine (adjoint_inner_right embed.toContinuousLinearMap (e l)
    (multiply f (embed (e k)))).trans ?_
  change inner ℂ (embed (e l)) (multiply f (embed (e k))) = _
  rw [embed_e, embed_e, L2.inner_def, coefficient_eq, AddCircle.fourierCoeff]
  refine integral_congr_ae ?_
  filter_upwards [multiply_ae f (AddCircle.fourierLp 2 (k : ℤ)),
    AddCircle.coeFn_fourierLp (T := 2 * π) 2 (k : ℤ),
    AddCircle.coeFn_fourierLp (T := 2 * π) 2 (l : ℤ)] with x a b c
  rw [a, b, c, RCLike.inner_apply, neg_sub, sub_eq_add_neg, AddCircle.fourier_add,
    AddCircle.fourier_neg, smul_eq_mul]
  ring

/-- An operator on the sequence space is determined by its values at the standard basis. -/
theorem ext_basis {A B : Seq →L[ℂ] Seq} (h : ∀ k, A (e k) = B (e k)) : A = B := by
  ext1 x
  have s : HasSum (fun k => x k • e k) x := by
    have := lp.hasSum_single (p := 2) (by norm_num) x
    refine this.congr_fun fun k => ?_
    rw [e, ← lp.single_smul]; simp
  have a := s.mapL A
  have b := s.mapL B
  refine a.unique (b.congr_fun fun k => ?_)
  rw [map_smul, map_smul, h]

theorem ext_matrix {A B : Seq →L[ℂ] Seq}
    (h : ∀ k l, inner ℂ (e l) (A (e k)) = inner ℂ (e l) (B (e k))) : A = B := by
  refine ext_basis fun k => ?_
  ext l
  rw [← inner_e, ← inner_e]
  exact h k l

/-- `f ↦ T_f` is linear. -/
def toeplitzLinear : C(Circle, ℂ) →ₗ[ℂ] (Seq →L[ℂ] Seq) where
  toFun := toeplitz
  map_add' f g := by
    simp only [toeplitz, map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  map_smul' c f := by
    simp only [toeplitz, map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      RingHom.id_apply]

/-- Step 3. `‖T_f‖ ≤ max |f|`. -/
theorem toeplitz_norm_le (f : C(Circle, ℂ)) : ‖toeplitz f‖ ≤ ‖f‖ := by
  have j : ‖embed.toContinuousLinearMap‖ ≤ 1 := embed.norm_toContinuousLinearMap_le
  have j' : ‖adjoint embed.toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact j
  calc _ ≤ ‖adjoint embed.toContinuousLinearMap‖ *
        (‖multiplyHom f‖ * ‖embed.toContinuousLinearMap‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖f‖ * 1) := by gcongr; exact (multiplyHom_norm f).le
    _ = ‖f‖ := by ring

/-- `T_{z^j} e_k = e_{k+j}` for `k + j ≥ 0`, and `0` otherwise, coordinate by coordinate. -/
theorem toeplitz_power (j : ℤ) (k l : ℕ) :
    toeplitz (power j) (e k) l = if (l : ℤ) - k = j then 1 else 0 := by
  rw [← inner_e, toeplitz_coefficient, coefficient_eq, lift_power, AddCircle.fourierCoeff_fourier,
    Pi.single_apply]

/-- `T_{z^{m-n}} e_k = S^m S*^n e_k` for `k ≥ n`. -/
theorem toeplitz_power_e {k n : ℕ} (h : n ≤ k) (m : ℕ) :
    toeplitz (power ((m : ℤ) - n)) (e k) = IsometryPolynomials.mono shift (m, n) (e k) := by
  ext l
  rw [toeplitz_power, mono_shift_e h, e_apply]
  congr 1
  exact propext ⟨fun h => by omega, fun h => by omega⟩

theorem toeplitz_power_nat (m : ℕ) : toeplitz (power m) = shift ^ m := by
  refine ext_basis fun k => ?_
  have := toeplitz_power_e (Nat.zero_le k) m
  rw [Nat.cast_zero, sub_zero] at this
  rw [this]; simp [IsometryPolynomials.mono]

theorem toeplitz_power_neg (n : ℕ) : toeplitz (power (-n)) = star shift ^ n := by
  refine ext_basis fun k => ?_
  have m0 : star shift ^ n = IsometryPolynomials.mono shift (0, n) := by
    simp [IsometryPolynomials.mono]
  rw [m0]
  rcases le_or_gt n k with h | h
  · have := toeplitz_power_e h 0
    rwa [Nat.cast_zero, zero_sub] at this
  · rw [mono_shift_e_lt h]
    ext l
    rw [toeplitz_power, ite_eq_right (by omega)]; rfl

end

end Arche.Lessons.CStarAlgebras.ToeplitzOperators

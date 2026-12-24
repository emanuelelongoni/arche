import Arche.Lessons.CliffordAlgebras.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Complex.Basic

namespace Arche.Lessons.CliffordAlgebras.Dirac

open CliffordAlgebra Defs Quaternion

noncomputable section

universe v

variable {n : ℕ} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The partial derivative in the direction of the `i`-th standard basis vector. -/
def partialD (i : Fin n) (u : E n → M) (x : E n) : M :=
  lineDeriv ℝ u x (EuclideanSpace.single i 1)

/-- The Laplace operator, the sum of the second partial derivatives. -/
def laplace (u : E n → M) (x : E n) : M := ∑ i, partialD i (partialD i u) x

/-- The Dirac operator `Du = ∑ e_i ∂_i u` for a module over `C_n`. -/
def dirac [Module (C n) M] (u : E n → M) (x : E n) : M := ∑ i, (e i : C n) • partialD i u x

/-- The same operator for a module over `C'_n`, whose generators have the square `1`. -/
def dirac' [Module (C' n) M] (u : E n → M) (x : E n) : M := ∑ i, (e' i : C' n) • partialD i u x

lemma partialD_eq {u : E n → M} {x : E n} (h : DifferentiableAt ℝ u x) (i : Fin n) :
    partialD i u x = fderiv ℝ u x (EuclideanSpace.single i 1) := h.lineDeriv_eq_fderiv

lemma partialD_congr {u v : E n → M} {x : E n} (h : u =ᶠ[nhds x] v) (i : Fin n) :
    partialD i u x = partialD i v x := h.lineDeriv_eq

section Second
variable {U : Set (E n)} (hU : IsOpen U) {u : E n → M} (hu : ContDiffOn ℝ 2 u U)
include hU hu

lemma near {x : E n} (hx : x ∈ U) (i : Fin n) :
    partialD i u =ᶠ[nhds x] fun y => fderiv ℝ u y (EuclideanSpace.single i 1) := by
  filter_upwards [hU.mem_nhds hx] with y hy
  exact partialD_eq ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) i

lemma diffFderiv {x : E n} (hx : x ∈ U) : DifferentiableAt ℝ (fderiv ℝ u) x :=
  ((hu.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)

lemma diffPartial {x : E n} (hx : x ∈ U) (i : Fin n) : DifferentiableAt ℝ (partialD i u) x :=
  ((diffFderiv hU hu hx).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq
    (near hU hu hx i)

lemma second {x : E n} (hx : x ∈ U) (i l : Fin n) :
    partialD i (partialD l u) x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) := by
  rw [partialD_congr (near hU hu hx l), partialD_eq
    ((diffFderiv hU hu hx).clm_apply (differentiableAt_const _)),
    fderiv_clm_apply (diffFderiv hU hu hx) (differentiableAt_const _)]
  simp

/-- The second derivatives are continuous, so they do not depend on the order. -/
lemma symmetric {x : E n} (hx : x ∈ U) (i l : Fin n) :
    partialD i (partialD l u) x = partialD l (partialD i u) x := by
  rw [second hU hu hx, second hU hu hx]
  exact ((hu.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)) _ _

/-- The double sum of the proof, for linear maps `c_i` with `c_i² = s` that anticommute. The terms
on the diagonal give `s Δu`; the terms with the indices `(i, l)` and `(l, i)` cancel. -/
lemma square [FiniteDimensional ℝ M] (s : ℝ) (c : Fin n → M →ₗ[ℝ] M)
    (sq : ∀ i m, c i (c i m) = s • m) (anti : ∀ i l, i ≠ l → ∀ m, c i (c l m) = -c l (c i m))
    {x : E n} (hx : x ∈ U) :
    ∑ i, c i (partialD i (fun y => ∑ l, c l (partialD l u y)) x) = s • laplace u x := by
  -- multiplication by a generator is linear, so it commutes with partial derivatives
  have comm (i : Fin n) : partialD i (fun y => ∑ l, c l (partialD l u y)) x =
      ∑ l, c l (partialD i (partialD l u) x) := by
    have d (l : Fin n) := ((c l).toContinuousLinearMap.hasFDerivAt (x := partialD l u x)).comp x
      (diffPartial hU hu hx l).hasFDerivAt
    have t := HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => d l
    rw [partialD_eq (u := fun y => ∑ l, c l (partialD l u y)) t.differentiableAt,
      show fderiv ℝ (fun y => ∑ l, c l (partialD l u y)) x = _ from t.fderiv]
    refine (map_sum (ContinuousLinearMap.apply ℝ M (EuclideanSpace.single i (1 : ℝ))) _ _).trans ?_
    exact Finset.sum_congr rfl fun l _ => by
      rw [partialD_eq (diffPartial hU hu hx l)]; rfl
  simp only [comm, map_sum]
  set T : Fin n → Fin n → M := fun i l => c i (c l (partialD i (partialD l u) x)) with hT
  have off (i l : Fin n) (h : i ≠ l) : T i l + T l i = 0 := by
    simp only [hT]; rw [anti i l h, symmetric hU hu hx i l]; simp
  have dia (i : Fin n) : T i i = s • partialD i (partialD i u) x := sq _ _
  have dbl : (2 : ℝ) • ∑ i, ∑ l, T i l = (2 : ℝ) • (s • laplace u x) := by
    calc (2 : ℝ) • ∑ i, ∑ l, T i l = ∑ i, ∑ l, (T i l + T l i) := by
          simp only [Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun i l => T l i), two_smul]
      _ = ∑ i, (T i i + T i i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i (fun l _ h => off i l h.symm) (by simp)]
      _ = _ := by
          simp only [dia, laplace, Finset.smul_sum, two_smul]
  exact smul_right_injective M (two_ne_zero (α := ℝ)) dbl

end Second

section Operators
variable [FiniteDimensional ℝ M] {U : Set (E n)} (hU : IsOpen U) {u : E n → M}
  (hu : ContDiffOn ℝ 2 u U)
include hU hu

/-- `D(Du) = -Δu`. -/
theorem dirac_sq [Module (C n) M] [IsScalarTower ℝ (C n) M] {x : E n} (hx : x ∈ U) :
    dirac (dirac u) x = -laplace u x := by
  have h := square hU hu (-1) (fun i => Algebra.lsmul ℝ ℝ M (e i : C n))
    (fun i m => by simp [Algebra.lsmul_coe, smul_smul, e_sq])
    (fun i l h m => by simp [Algebra.lsmul_coe, smul_smul, e_anticomm h]) hx
  rw [neg_smul, one_smul] at h
  exact h

/-- `D(Du) = Δu` for generators with the square `1`. -/
theorem dirac'_sq [Module (C' n) M] [IsScalarTower ℝ (C' n) M] {x : E n} (hx : x ∈ U) :
    dirac' (dirac' u) x = laplace u x := by
  have h := square hU hu 1 (fun i => Algebra.lsmul ℝ ℝ M (e' i : C' n))
    (fun i m => by simp [Algebra.lsmul_coe, smul_smul, e'_sq])
    (fun i l h m => by simp [Algebra.lsmul_coe, smul_smul, e'_anticomm h]) hx
  rw [one_smul] at h
  exact h

end Operators

/-- If `Du = 0` on `U`, then `Δu = 0` on `U`. -/
theorem harmonic [FiniteDimensional ℝ M] [Module (C n) M] [IsScalarTower ℝ (C n) M]
    {U : Set (E n)} (hU : IsOpen U) {u : E n → M} (hu : ContDiffOn ℝ 2 u U)
    (h0 : ∀ x ∈ U, dirac u x = 0) {x : E n} (hx : x ∈ U) : laplace u x = 0 := by
  have h := dirac_sq hU hu hx
  have z : dirac (dirac u) x = 0 := by
    have ev : dirac u =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy using h0 y hy
    exact Finset.sum_eq_zero fun i _ => by
      rw [partialD_congr ev, partialD_eq (differentiableAt_const _)]; simp
  rw [z] at h; exact neg_eq_zero.mp h.symm

/-! ### The examples `n = 1` and `n = 3` -/

lemma partialD_map {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ M]
    (L : M →ₗ[ℝ] N) {u : E n → M} {x : E n} (h : DifferentiableAt ℝ u x) (i : Fin n) :
    partialD i (fun y => L (u y)) x = L (partialD i u x) := by
  have d := (L.toContinuousLinearMap.hasFDerivAt (x := u x)).comp x h.hasFDerivAt
  rw [partialD_eq (u := fun y => L (u y)) d.differentiableAt, partialD_eq h,
    show fderiv ℝ (fun y => L (u y)) x = _ from d.fderiv]
  rfl

/-- The module over `C_n` that a homomorphism of algebras `C_n → A` defines on `A`. -/
abbrev viaHom {A : Type*} [Ring A] [Algebra ℝ A] (φ : C n →ₐ[ℝ] A) : Module (C n) A :=
  Module.compHom A φ.toRingHom

/-- For `n = 1` and `M = ℂ`, where `e_1` acts as `i`, the operator is `i d/dx`. -/
theorem one_dim : ∃ φ : C 1 →ₐ[ℝ] ℂ, φ (e 0) = Complex.I ∧
    ∀ (u : ℝ → ℂ) (t : ℝ), DifferentiableAt ℝ u t →
      @dirac 1 ℂ _ _ (viaHom φ) (fun x => u (x 0)) (EuclideanSpace.single 0 t) =
        Complex.I * deriv u t := by
  let L : E 1 →ₗ[ℝ] ℂ := (Complex.I • Complex.ofRealCLM.toLinearMap).comp (EuclideanSpace.proj 0).toLinearMap
  have hL (v : E 1) : L v = Complex.I * (v 0 : ℝ) := rfl
  let φ : C 1 →ₐ[ℝ] ℂ := lift (negForm 1) ⟨L, fun v => by
    rw [hL, negForm_apply, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    push_cast [Complex.coe_algebraMap]
    linear_combination ((v 0 : ℝ) : ℂ) ^ 2 * Complex.I_mul_I⟩
  have hφ : φ (e 0) = Complex.I := by
    change φ (ι _ _) = _
    simp only [φ, lift_ι_apply]
    rw [hL]; simp
  refine ⟨φ, hφ, fun u t h => ?_⟩
  change ∑ i : Fin 1, φ (e i) * _ = _
  rw [Fin.sum_univ_one, hφ]
  congr 1
  simp [partialD, lineDeriv, deriv_comp_const_add (f := u)]

/-- The divergence of a vector field. -/
def div (F : E 3 → E 3) (x : E 3) : ℝ := ∑ i, partialD i (fun y => F y i) x

/-- The gradient of a function. -/
def grad (f : E 3 → ℝ) (x : E 3) : E 3 := WithLp.toLp 2 fun i => partialD i f x

/-- The curl of a vector field. -/
def curl (F : E 3 → E 3) (x : E 3) : E 3 :=
  !₂[partialD 1 (fun y => F y 2) x - partialD 2 (fun y => F y 1) x,
    partialD 2 (fun y => F y 0) x - partialD 0 (fun y => F y 2) x,
    partialD 0 (fun y => F y 1) x - partialD 1 (fun y => F y 0) x]

/-- A vector as a pure quaternion. -/
def pure : E 3 →ₗ[ℝ] ℍ where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' v w := by ext <;> simp
  map_smul' c v := by ext <;> simp

/-- A real number as a quaternion. -/
def real : ℝ →ₗ[ℝ] ℍ := Algebra.linearMap ℝ ℍ

/-- Left multiplication by `i, j, k` makes the quaternions a module over `C_3`. -/
theorem pure_lift : ∃ Ψ : C 3 →ₐ[ℝ] ℍ, ∀ v, Ψ (ι (negForm 3) v) = pure v :=
  ⟨lift (negForm 3) ⟨pure, fun v => by
    rw [negForm_apply, EuclideanSpace.norm_sq_eq]
    generalize hr : -∑ i, ‖v i‖ ^ 2 = r
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hr
    ext <;> simp [pure] <;> linarith⟩, fun v => by rw [lift_ι_apply]⟩

lemma partialD_split {f : E 3 → ℝ} {F : E 3 → E 3} {x : E 3} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) (i : Fin 3) :
    partialD i (fun y => real (f y) + pure (F y)) x =
      ⟨partialD i f x, partialD i (fun y => F y 0) x, partialD i (fun y => F y 1) x,
        partialD i (fun y => F y 2) x⟩ := by
  have p := partialD_map ((real.coprod pure)) (hf.prodMk hF) i
  have q (j : Fin 3) := partialD_map (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap hF i
  have r1 := partialD_map (LinearMap.fst ℝ ℝ (E 3)) (hf.prodMk hF) i
  have r2 := partialD_map (LinearMap.snd ℝ ℝ (E 3)) (hf.prodMk hF) i
  simp only [LinearMap.coprod_apply, LinearMap.fst_apply, LinearMap.snd_apply] at p r1 r2
  rw [p, ← r1, ← r2]
  have q' (j : Fin 3) : partialD i (fun y => F y j) x = partialD i F x j := q j
  rw [q', q', q']
  ext <;> simp [real, pure]

/-- `Du = -div F + (grad f + curl F)` for `u = f + F` with values in the quaternions. -/
theorem three_dim (Ψ : C 3 →ₐ[ℝ] ℍ) (hΨ : ∀ v, Ψ (ι (negForm 3) v) = pure v)
    {f : E 3 → ℝ} {F : E 3 → E 3} {x : E 3} (hf : DifferentiableAt ℝ f x)
    (hF : DifferentiableAt ℝ F x) :
    @dirac 3 ℍ _ _ (viaHom Ψ) (fun y => real (f y) + pure (F y)) x =
      -real (div F x) + pure (grad f x + curl F x) := by
  change ∑ i : Fin 3, Ψ (ι _ _) * _ = _
  simp only [hΨ, partialD_split hf hF, Fin.sum_univ_three]
  ext <;> simp [real, pure, div, grad, curl, Fin.sum_univ_three] <;> ring

/-- `curl curl F = grad div F - ΔF`, read off from `D²u = -Δu` for `u = F`. -/
theorem curl_curl {U : Set (E 3)} (hU : IsOpen U) {F : E 3 → E 3} (hF : ContDiffOn ℝ 2 F U)
    {x : E 3} (hx : x ∈ U) : curl (curl F) x = grad (div F) x - laplace F x := by
  obtain ⟨Ψ, hΨ⟩ := pure_lift
  let inst : Module (C 3) ℍ := viaHom Ψ
  have tower : IsScalarTower ℝ (C 3) ℍ := ⟨fun r a m => by
    change Ψ (r • a) * m = r • (Ψ a * m); simp⟩
  have pc : ContDiffOn ℝ 2 (fun y => pure (F y)) U :=
    pure.toContinuousLinearMap.contDiff.comp_contDiffOn hF
  have main := dirac_sq hU pc hx
  have dF {y} (hy : y ∈ U) : DifferentiableAt ℝ F y :=
    (hF.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  -- the first application of `D`, near `x`
  have first : dirac (fun y => pure (F y)) =ᶠ[nhds x]
      fun y => real (-div F y) + pure (curl F y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have t := three_dim Ψ hΨ (f := fun _ => 0) (differentiableAt_const _) (dF hy)
    have g0 : grad (fun _ : E 3 => (0 : ℝ)) y = 0 := by
      ext i; simp [grad, partialD_eq (differentiableAt_const (0 : ℝ))]
    simpa [g0] using t
  have comp (j : Fin 3) : ContDiffOn ℝ 2 (fun y => F y j) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hF
  have dd (i j : Fin 3) : DifferentiableAt ℝ (partialD i fun y => F y j) x :=
    diffPartial hU (comp j) hx i
  have dDiv : DifferentiableAt ℝ (div F) x := by
    unfold div; exact DifferentiableAt.fun_sum fun i _ => dd i i
  have dCurl : DifferentiableAt ℝ (curl F) x := by
    rw [differentiableAt_piLp]
    intro j; fin_cases j
    · exact (dd 1 2).sub (dd 2 1)
    · exact (dd 2 0).sub (dd 0 2)
    · exact (dd 0 1).sub (dd 1 0)
  have again : dirac (dirac fun y => pure (F y)) x =
      -real (div (curl F) x) + pure (grad (fun y => -div F y) x + curl (curl F) x) := by
    rw [← three_dim Ψ hΨ (f := fun y => -div F y) dDiv.neg dCurl]
    exact Finset.sum_congr rfl fun i _ => by rw [partialD_congr first]
  have lap : laplace (fun y => pure (F y)) x = pure (laplace F x) := by
    unfold laplace
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← partialD_map pure (diffPartial hU hF hx i)]
    apply partialD_congr
    filter_upwards [hU.mem_nhds hx] with y hy using partialD_map pure (dF hy) i
  have gneg : grad (fun y => -div F y) x = -grad (div F) x := by
    ext i
    exact partialD_map (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) dDiv i
  rw [again, lap, gneg] at main
  have im (j : Fin 3) : -grad (div F) x j + curl (curl F) x j = -laplace F x j := by
    fin_cases j
    · simpa [real, pure] using congrArg (fun q : ℍ => q.imI) main
    · simpa [real, pure] using congrArg (fun q : ℍ => q.imJ) main
    · simpa [real, pure] using congrArg (fun q : ℍ => q.imK) main
  ext j
  simp only [PiLp.sub_apply]
  linarith [im j]

/-- ring.clifford.dirac.proof. For a module `M` over `C_n` of finite real dimension and a function
`u` of class `C²` on an open set, `D(Du) = -Δu`, and `Du = 0` implies `Δu = 0`. For generators with
the square `1` the square is `Δ`. For `n = 1` and `M = ℂ` the operator is `i d/dx`; for `n = 3` and
`M = ℍ` it is `-div F + (grad f + curl F)`, and the rule for `curl curl` follows. -/
theorem dirac_theorem :
    (∀ (n : ℕ) (M : Type v) [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
      [Module (C n) M] [IsScalarTower ℝ (C n) M] (U : Set (E n)), IsOpen U →
      ∀ u : E n → M, ContDiffOn ℝ 2 u U →
        (∀ x ∈ U, dirac (dirac u) x = -laplace u x) ∧
        ((∀ x ∈ U, dirac u x = 0) → ∀ x ∈ U, laplace u x = 0)) ∧
    (∀ (n : ℕ) (M : Type v) [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
      [Module (C' n) M] [IsScalarTower ℝ (C' n) M] (U : Set (E n)), IsOpen U →
      ∀ u : E n → M, ContDiffOn ℝ 2 u U → ∀ x ∈ U, dirac' (dirac' u) x = laplace u x) ∧
    (∃ φ : C 1 →ₐ[ℝ] ℂ, φ (e 0) = Complex.I ∧
      ∀ (u : ℝ → ℂ) (t : ℝ), DifferentiableAt ℝ u t →
        @dirac 1 ℂ _ _ (viaHom φ) (fun x => u (x 0)) (EuclideanSpace.single 0 t) =
          Complex.I * deriv u t) ∧
    (∃ Ψ : C 3 →ₐ[ℝ] ℍ, (∀ v, Ψ (ι (negForm 3) v) = pure v) ∧
      ∀ (f : E 3 → ℝ) (F : E 3 → E 3) (x : E 3), DifferentiableAt ℝ f x → DifferentiableAt ℝ F x →
        @dirac 3 ℍ _ _ (viaHom Ψ) (fun y => real (f y) + pure (F y)) x =
          -real (div F x) + pure (grad f x + curl F x)) ∧
    (∀ (U : Set (E 3)), IsOpen U → ∀ F : E 3 → E 3, ContDiffOn ℝ 2 F U →
      ∀ x ∈ U, curl (curl F) x = grad (div F) x - laplace F x) := by
  refine ⟨?_, ?_, one_dim, ?_, fun U hU F hF x hx => curl_curl hU hF hx⟩
  · intro n M _ _ _ _ _ U hU u hu
    exact ⟨fun x hx => dirac_sq hU hu hx, fun h0 x hx => harmonic hU hu h0 hx⟩
  · intro n M _ _ _ _ _ U hU u hu x hx
    exact dirac'_sq hU hu hx
  · obtain ⟨Ψ, hΨ⟩ := pure_lift
    exact ⟨Ψ, hΨ, fun f F x hf hF => three_dim Ψ hΨ hf hF⟩

end
end Arche.Lessons.CliffordAlgebras.Dirac

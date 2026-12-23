import Arche.Lessons.Potential.Ball

/-!
# Kelvin's transform

`D u i` is the partial derivative and `Lap u` the sum of the pure second derivatives. The chain
rule and the product rule for `Lap` are applied to the coordinates of the inversion.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Potential.Kelvin
open Arche.Lessons.Pde Arche.Lessons.Pde.MeanValue Arche.Lessons.Potential.Ball
variable {n : ℕ} {U : Set (E n)} {u : E n → ℝ} {x : E n}

/-- The Laplace operator. -/
def Lap (u : E n → ℝ) (x : E n) : ℝ := ∑ i, D (D u i) i x

/-- The inversion `x* = x / |x|²`. -/
def star (x : E n) : E n := (‖x‖ ^ 2)⁻¹ • x

/-- Kelvin's transform. -/
def K (u : E n → ℝ) (x : E n) : ℝ := ‖x‖ ^ (2 - (n : ℤ)) * u (star x)

/-! ### Rules for partial derivatives -/

lemma Dcongr {f g : E n → ℝ} (h : f =ᶠ[𝓝 x] g) (i : Fin n) : D f i x = D g i x := by
  unfold D; rw [h.fderiv_eq]

lemma Dmul {f g : E n → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin n) : D (fun y => f y * g y) i x = D f i x * g x + f x * D g i x := by
  unfold D
  rw [fderiv_fun_mul hf hg]
  simp
  ring

lemma Dadd {f g : E n → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin n) : D (fun y => f y + g y) i x = D f i x + D g i x := by
  unfold D
  rw [fderiv_fun_add hf hg]
  simp

lemma Dsum {f : Fin n → E n → ℝ} (hf : ∀ j, DifferentiableAt ℝ (f j) x) (i : Fin n) :
    D (fun y => ∑ j, f j y) i x = ∑ j, D (f j) i x := by
  unfold D
  rw [fderiv_fun_sum fun j _ => hf j]
  simp

lemma Dcoord (i j : Fin n) : D (fun y : E n => y j) i x = if i = j then 1 else 0 := by
  unfold D
  have : HasFDerivAt (fun y : E n => y j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  rw [this.fderiv]
  simp [e, eq_comm]

lemma diffD {f : E n → ℝ} (h : ContDiffAt ℝ 2 f x) (i : Fin n) : DifferentiableAt ℝ (D f i) x :=
  (PoissonBall.dSmooth (k := 1) (v := e i) h).differentiableAt one_ne_zero

lemma near {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F}
    (h : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (h.eventually (by simp)).mono fun _ hy => hy.differentiableAt two_ne_zero

/-- The product rule for the Laplace operator. -/
lemma lapMul {f g : E n → ℝ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Lap (fun y => f y * g y) x =
      f x * Lap g x + 2 * ∑ i, D f i x * D g i x + g x * Lap f x := by
  have t (i : Fin n) : D (D (fun y => f y * g y) i) i x =
      f x * D (D g i) i x + 2 * (D f i x * D g i x) + g x * D (D f i) i x := by
    have eq : D (fun y => f y * g y) i =ᶠ[𝓝 x] fun y => D f i y * g y + f y * D g i y := by
      filter_upwards [near hf, near hg] with y h1 h2
      exact Dmul h1 h2 i
    have df := hf.differentiableAt two_ne_zero
    have dg := hg.differentiableAt two_ne_zero
    rw [Dcongr eq, Dadd ((diffD hf i).fun_mul dg) (df.fun_mul (diffD hg i)), Dmul (diffD hf i) dg,
      Dmul df (diffD hg i)]
    ring
  simp only [Lap, t, Finset.sum_add_distrib, Finset.mul_sum]

/-- The chain rule for a partial derivative. -/
lemma Dcomp {f : E n → E n} (hu : DifferentiableAt ℝ u (f x)) (hf : DifferentiableAt ℝ f x)
    (i : Fin n) : D (fun y => u (f y)) i x = ∑ j, D u j (f x) * D (fun y => f y j) i x := by
  have c := (hu.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have p (j : Fin n) : D (fun y => f y j) i x = (fderiv ℝ f x (e i)) j := by
    have : HasFDerivAt (fun y => f y j) ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ f x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hf.hasFDerivAt
    unfold D
    rw [this.fderiv]
    rfl
  unfold D at p ⊢
  erw [c]
  change fderiv ℝ u (f x) (fderiv ℝ f x (e i)) = _
  rw [expandD]
  exact Finset.sum_congr rfl fun j _ => by rw [p]; ring

/-- The chain rule for the Laplace operator, as displayed in Step 3. -/
lemma lapComp {f : E n → E n} (hu : ContDiffAt ℝ 2 u (f x)) (hf : ContDiffAt ℝ 2 f x) :
    Lap (fun y => u (f y)) x =
      (∑ j, ∑ k, D (D u j) k (f x) *
        ∑ i, D (fun y => f y j) i x * D (fun y => f y k) i x) +
      ∑ j, D u j (f x) * Lap (fun y => f y j) x := by
  have cj (j : Fin n) : ContDiffAt ℝ 2 (fun y => f y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hf
  have df := hf.differentiableAt two_ne_zero
  have t (i : Fin n) : D (D (fun y => u (f y)) i) i x =
      ∑ j, ((∑ k, D (D u j) k (f x) * D (fun y => f y k) i x) * D (fun y => f y j) i x +
        D u j (f x) * D (D (fun y => f y j) i) i x) := by
    have eq : D (fun y => u (f y)) i =ᶠ[𝓝 x]
        fun y => ∑ j, D u j (f y) * D (fun y => f y j) i y := by
      filter_upwards [near hf, hf.continuousAt.eventually (near hu)] with y h1 h2
      exact Dcomp h2 h1 i
    have d1 (j : Fin n) : DifferentiableAt ℝ (fun y => D u j (f y)) x :=
      DifferentiableAt.comp x (diffD hu j) df
    rw [Dcongr eq, Dsum fun j => (d1 j).fun_mul (diffD (cj j) i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Dmul (d1 j) (diffD (cj j) i), Dcomp (diffD hu j) df]
  simp only [Lap, t, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.sum_comm]

/-! ### Powers of the distance -/

lemma powSmooth (h : x ≠ 0) (s : ℤ) : ContDiffAt ℝ 2 (fun y : E n => ‖y‖ ^ s) x := by
  have c : ContDiffAt ℝ 2 (fun y : E n => ‖y‖) x := contDiffAt_id.norm ℝ h
  rcases s with k | k
  · simpa using c.pow k
  · simp only [zpow_negSucc]
    exact (c.pow (k + 1)).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr h))

/-- `∂ᵢ|x|ˢ = s xᵢ |x|ˢ⁻²`. -/
lemma powD (h : x ≠ 0) (s : ℤ) (i : Fin n) :
    D (fun y : E n => ‖y‖ ^ s) i x = s * (x i * ‖x‖ ^ (s - 2)) := by
  have nz := norm_ne_zero_iff.mpr h
  have a := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).sqrt (by simpa using h)
  have b := (hasDerivAt_zpow s ‖x‖ (Or.inl nz)).comp_hasFDerivAt x
    (a.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp [Real.sqrt_sq (norm_nonneg _)]) : HasFDerivAt (fun y : E n => ‖y‖) _ x)
  unfold D
  erw [b.fderiv]
  simp [e, innerSL_apply_apply, EuclideanSpace.inner_single_right, Real.sqrt_sq (norm_nonneg _)]
  rw [show s - 1 = (s - 2) + 1 by ring, zpow_add_one₀ nz]
  field_simp

lemma sumSq (x : E n) : ∑ i, x i * x i = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma coordSmooth (j : Fin n) : ContDiffAt ℝ 2 (fun y : E n => y j) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt

/-- `Δ|x|ˢ = s (s + n - 2) |x|ˢ⁻²`. -/
lemma powLap (h : x ≠ 0) (s : ℤ) :
    Lap (fun y : E n => ‖y‖ ^ s) x = s * (s + n - 2) * ‖x‖ ^ (s - 2) := by
  have nz := norm_ne_zero_iff.mpr h
  have t (i : Fin n) : D (D (fun y : E n => ‖y‖ ^ s) i) i x =
      s * ‖x‖ ^ (s - 2) + s * (s - 2) * ‖x‖ ^ (s - 2 - 2) * (x i * x i) := by
    have eq : D (fun y : E n => ‖y‖ ^ s) i =ᶠ[𝓝 x]
        fun y => (s : ℝ) * (y i * ‖y‖ ^ (s - 2)) := by
      filter_upwards [isOpen_ne.mem_nhds h] with y hy
      exact powD hy s i
    have dc := (coordSmooth (x := x) i).differentiableAt two_ne_zero
    have dp := (powSmooth h (s - 2)).differentiableAt two_ne_zero
    have c0 : D (fun _ : E n => (s : ℝ)) i x = 0 := by simp [D]
    rw [Dcongr eq, Dmul (differentiableAt_const _) (dc.fun_mul dp), Dmul dc dp, Dcoord, powD h, c0]
    simp
    ring
  simp only [Lap, t, Finset.sum_add_distrib, ← Finset.mul_sum, sumSq]
  rw [show s - 2 = (s - 2 - 2) + 2 by ring, zpow_add₀ nz]
  simp
  ring

/-! ### Step 1 -/

lemma starNorm (x : E n) : ‖star x‖ = ‖x‖⁻¹ := by
  by_cases h : x = 0
  · simp [star, h]
  · have := norm_ne_zero_iff.mpr h
    rw [star, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

lemma starStar (x : E n) : star (star x) = x := by
  by_cases h : x = 0
  · simp [star, h]
  · have := norm_ne_zero_iff.mpr h
    rw [star, starNorm, star, smul_smul]
    convert one_smul ℝ x using 2
    field_simp

/-- ana.potential.kelvin.proof, Step 1. -/
lemma twice (u : E n → ℝ) (h : x ≠ 0) : K (K u) x = u x := by
  have := norm_ne_zero_iff.mpr h
  rw [K, K, starStar, starNorm, ← mul_assoc, ← mul_zpow, mul_inv_cancel₀ this, one_zpow, one_mul]

/-! ### Step 2 -/

lemma starCoord (j : Fin n) :
    (fun y : E n => star y j) = fun y => y j * ‖y‖ ^ (-2 : ℤ) := by
  ext y
  simp only [star, PiLp.smul_apply, smul_eq_mul]
  rw [mul_comm]
  rfl

lemma starSmooth (h : x ≠ 0) : ContDiffAt ℝ 2 (star (n := n)) x := by
  have : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  exact ((contDiffAt_id.norm_sq ℝ).inv this).smul contDiffAt_id

/-- The matrix of first derivatives of the inversion. -/
lemma starD (h : x ≠ 0) (i j : Fin n) : D (fun y => star y j) i x =
    ‖x‖ ^ (-2 : ℤ) * ((if i = j then 1 else 0) - 2 * (x i * x j) / ‖x‖ ^ 2) := by
  have nz := norm_ne_zero_iff.mpr h
  rw [starCoord, Dmul ((coordSmooth j).differentiableAt two_ne_zero)
    ((powSmooth h _).differentiableAt two_ne_zero), Dcoord, powD h,
    show (-2 : ℤ) - 2 = -2 + -2 by rfl, zpow_add₀ nz, show (‖x‖ ^ (-2 : ℤ)) = (‖x‖ ^ 2)⁻¹ from rfl]
  push_cast
  field_simp
  ring

/-- The reflection matrix `S` is orthogonal: `SᵀS = 1`. -/
lemma orthogonal (h : x ≠ 0) (j k : Fin n) :
    ∑ i, ((if i = j then (1 : ℝ) else 0) - 2 * (x i * x j) / ‖x‖ ^ 2) *
      ((if i = k then 1 else 0) - 2 * (x i * x k) / ‖x‖ ^ 2) = if j = k then 1 else 0 := by
  have nz := norm_ne_zero_iff.mpr h
  have t (i : Fin n) : ((if i = j then (1 : ℝ) else 0) - 2 * (x i * x j) / ‖x‖ ^ 2) *
      ((if i = k then 1 else 0) - 2 * (x i * x k) / ‖x‖ ^ 2) =
      (if i = j then (if i = k then (1 : ℝ) else 0) else 0) -
      (if i = j then 2 * (x i * x k) / ‖x‖ ^ 2 else 0) -
      (if i = k then 2 * (x i * x j) / ‖x‖ ^ 2 else 0) +
      4 * (x j * x k) / ‖x‖ ^ 4 * (x i * x i) := by
    split_ifs <;> field_simp <;> ring
  simp only [t, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sumSq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

/-- ana.potential.kelvin.proof, Step 2, the products of the gradients. -/
lemma gradients (h : x ≠ 0) (j k : Fin n) :
    ∑ i, D (fun y => star y j) i x * D (fun y => star y k) i x =
      if j = k then ‖x‖ ^ (-4 : ℤ) else 0 := by
  have nz := norm_ne_zero_iff.mpr h
  have t (i : Fin n) : D (fun y => star y j) i x * D (fun y => star y k) i x =
      ‖x‖ ^ (-4 : ℤ) * (((if i = j then (1 : ℝ) else 0) - 2 * (x i * x j) / ‖x‖ ^ 2) *
      ((if i = k then 1 else 0) - 2 * (x i * x k) / ‖x‖ ^ 2)) := by
    rw [starD h, starD h, show (-4 : ℤ) = -2 + -2 by rfl, zpow_add₀ nz]
    ring
  simp only [t, ← Finset.mul_sum, orthogonal h]
  split_ifs <;> simp

/-- ana.potential.kelvin.proof, Step 2, the Laplace operator of the coordinates. -/
lemma starLap (h : x ≠ 0) (j : Fin n) :
    Lap (fun y => star y j) x = -2 * (n - 2) * (x j * ‖x‖ ^ (-4 : ℤ)) := by
  have c : Lap (fun y : E n => y j) x = 0 := by
    have (i : Fin n) : D (fun y : E n => y j) i = fun _ => if i = j then 1 else 0 :=
      funext fun _ => Dcoord i j
    simp only [Lap, this]
    simp [D]
  rw [starCoord, lapMul (coordSmooth j) (powSmooth h _), powLap h, c]
  simp only [Dcoord, powD h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  norm_num
  ring

/-! ### Step 3 -/

/-- `x · (∇u)(x*)`. -/
def radial (u : E n → ℝ) (x : E n) : ℝ := ∑ j, x j * D u j (star x)

/-- ana.potential.kelvin.proof, Step 3. -/
lemma lapStar (h : x ≠ 0) (hu : ContDiffAt ℝ 2 u (star x)) :
    Lap (fun y => u (star y)) x =
      ‖x‖ ^ (-4 : ℤ) * Lap u (star x) - 2 * (n - 2) * ‖x‖ ^ (-4 : ℤ) * radial u x := by
  rw [lapComp hu (starSmooth h)]
  simp only [gradients h, starLap h]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Lap, radial, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Step 4 -/

/-- The reflection carries `x` to `-x`: `x · ∇v = -|x|⁻² x · (∇u)(x*)`. -/
lemma radialStar (h : x ≠ 0) (hu : ContDiffAt ℝ 2 u (star x)) :
    ∑ i, x i * D (fun y => u (star y)) i x = -‖x‖ ^ (-2 : ℤ) * radial u x := by
  have nz := norm_ne_zero_iff.mpr h
  have s (j : Fin n) : ∑ i, x i * D (fun y => star y j) i x = -‖x‖ ^ (-2 : ℤ) * x j := by
    have t (i : Fin n) : x i * D (fun y => star y j) i x = ‖x‖ ^ (-2 : ℤ) *
        ((if i = j then x i else 0) - 2 * x j / ‖x‖ ^ 2 * (x i * x i)) := by
      rw [starD h]
      split_ifs <;> ring
    simp only [t, ← Finset.mul_sum, Finset.sum_sub_distrib, sumSq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    field_simp
    ring
  simp only [Dcomp (hu.differentiableAt two_ne_zero) ((starSmooth h).differentiableAt two_ne_zero),
    Finset.mul_sum]
  rw [Finset.sum_comm, radial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show -‖x‖ ^ (-2 : ℤ) * (x j * D u j (star x)) =
    D u j (star x) * (-‖x‖ ^ (-2 : ℤ) * x j) by ring, ← s j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma Ksmooth (h : x ≠ 0) (hu : ContDiffAt ℝ 2 u (star x)) : ContDiffAt ℝ 2 (K u) x :=
  (powSmooth h _).mul (hu.comp x (starSmooth h))

/-- ana.potential.kelvin.proof, Step 4. The terms with first derivatives cancel. -/
theorem lapK (h : x ≠ 0) (hu : ContDiffAt ℝ 2 u (star x)) :
    Lap (K u) x = ‖x‖ ^ (-2 - (n : ℤ)) * Lap u (star x) := by
  have nz := norm_ne_zero_iff.mpr h
  have g0 : Lap (fun y : E n => ‖y‖ ^ (2 - (n : ℤ))) x = 0 := by
    rw [powLap h]; push_cast; ring
  have cross : ∑ i, D (fun y : E n => ‖y‖ ^ (2 - (n : ℤ))) i x * D (fun y => u (star y)) i x =
      (n - 2) * ‖x‖ ^ (-(n : ℤ) - 2) * radial u x := by
    have t (i : Fin n) :
        D (fun y : E n => ‖y‖ ^ (2 - (n : ℤ))) i x * D (fun y => u (star y)) i x =
        (2 - n) * ‖x‖ ^ (-(n : ℤ)) * (x i * D (fun y => u (star y)) i x) := by
      rw [powD h, show 2 - (n : ℤ) - 2 = -n by ring]
      push_cast; ring
    simp only [t, ← Finset.mul_sum, radialStar h hu]
    rw [show -(n : ℤ) - 2 = -n + -2 by ring, zpow_add₀ nz]
    ring
  change Lap (fun y => ‖y‖ ^ (2 - (n : ℤ)) * u (star y)) x = _
  have cu : ContDiffAt ℝ 2 (fun y => u (star y)) x := hu.comp x (starSmooth h)
  rw [lapMul (powSmooth h _) cu, g0, cross, lapStar h hu,
    show -2 - (n : ℤ) = (2 - n) + -4 by ring, show -(n : ℤ) - 2 = (2 - n) + -4 by ring,
    zpow_add₀ nz]
  ring

lemma starImage (h0 : U ⊆ {0}ᶜ) {x : E n} : x ∈ star '' U ↔ x ≠ 0 ∧ star x ∈ U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun e => h0 hy ?_, by rwa [starStar]⟩
    have := starStar y
    rw [e] at this
    simpa [star] using this.symm
  · exact fun h => ⟨_, h.2, starStar x⟩

lemma starOpen (op : IsOpen U) (h0 : U ⊆ {0}ᶜ) : IsOpen (star '' U) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨nx, sx⟩ := (starImage h0).mp hx
  filter_upwards [isOpen_ne.mem_nhds nx, (starSmooth nx).continuousAt.eventually (op.mem_nhds sx)]
    with y h1 h2
  exact (starImage h0).mpr ⟨h1, h2⟩

lemma harmK (h0 : U ⊆ {0}ᶜ) (hu : Harm U u) : Harm (star '' U) (K u) := by
  intro x hx
  obtain ⟨nx, sx⟩ := (starImage h0).mp hx
  refine ⟨Ksmooth nx (hu _ sx).1, ?_⟩
  change Lap (K u) x = 0
  rw [lapK nx (hu _ sx).1, show Lap u (star x) = 0 from (hu _ sx).2, mul_zero]

/-- ana.potential.kelvin.proof. The inversion is an involution, (a) the transform applied twice
gives `u` back, (b) the formula for the Laplace operator of the transform of every twice
continuously differentiable function, and the equivalence for harmonic functions. -/
theorem kelvin (_hn : 2 ≤ n) (op : IsOpen U) (h0 : U ⊆ {0}ᶜ) (u : E n → ℝ) :
    (∀ x : E n, x ≠ 0 → star (star x) = x) ∧
    (∀ x ∈ U, K (K u) x = u x) ∧
    (ContDiffOn ℝ 2 u U → ContDiffOn ℝ 2 (K u) (star '' U) ∧
      ∀ x ∈ star '' U, Lap (K u) x = ‖x‖ ^ (-2 - (n : ℤ)) * Lap u (star x)) ∧
    (Harm U u ↔ Harm (star '' U) (K u)) := by
  refine ⟨fun x _ => starStar x, fun x hx => twice u (h0 hx), fun hu => ⟨fun x hx => ?_,
    fun x hx => ?_⟩, harmK h0, fun h => ?_⟩
  · obtain ⟨nx, sx⟩ := (starImage h0).mp hx
    exact (Ksmooth nx (hu.contDiffAt (op.mem_nhds sx))).contDiffWithinAt
  · obtain ⟨nx, sx⟩ := (starImage h0).mp hx
    exact lapK nx (hu.contDiffAt (op.mem_nhds sx))
  · have h1 : star '' U ⊆ {0}ᶜ := fun x hx => ((starImage h0).mp hx).1
    have := harmK h1 h
    rw [image_image] at this
    simp only [starStar, image_id'] at this
    exact harmCongr op this fun x hx => (twice u (h0 hx)).symm

end Arche.Lessons.Potential.Kelvin

import Mathlib
import Arche.Lessons.Spacetime.LinearFlow
noncomputable section
open Matrix Set ExteriorAlgebra Topology Filter
open scoped ContDiff Matrix.Norms.Operator
namespace Arche.Lessons.Spacetime.Curvature
-- The topology of a space of matrices is taken from its norm; the two agree.
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

abbrev X (n : ℕ) := Fin n → ℝ
/-- The algebra of the forms with constant coefficients; its product is `∧`. -/
abbrev Λ (n : ℕ) := ExteriorAlgebra ℝ (X n)
variable {n r k : ℕ}

/-! A norm on the finite-dimensional algebra `Λ n`. It is used only to speak of smooth functions
with values in `Λ n`, and these do not depend on the norm. -/
def bas (n : ℕ) : Module.Basis (Finset (Fin n)) ℝ (Λ n) := (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra
scoped instance : NormedRing (Λ n) := NormedRing.induced (Λ n)
  (Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ) (Algebra.leftMulMatrix (bas n))
  (Algebra.leftMulMatrix_injective (bas n))
scoped instance : NormedAlgebra ℝ (Λ n) := NormedAlgebra.induced ℝ (Λ n)
  (Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ) (Algebra.leftMulMatrix (bas n))
scoped instance : FiniteDimensional ℝ (Λ n) := (bas n).finiteDimensional_of_finite

def e (i : Fin n) : X n := Pi.single i 1
def dx (i : Fin n) : Λ n := ι ℝ (e i)

/-- The derivative of a form: `d(∑ f_I dx_I) = ∑ ∂ᵢf_I dxᵢ ∧ dx_I`, see `d_term`. -/
def d (φ : X n → Λ n) (x : X n) : Λ n := ∑ i, dx i * fderiv ℝ φ x (e i)

lemma d_term (f : X n → ℝ) (c : Λ n) (x : X n) (hf : DifferentiableAt ℝ f x) :
    d (fun y => f y • c) x = ∑ i, fderiv ℝ f x (e i) • (dx i * c) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hf.hasFDerivAt.smul_const c).fderiv]; simp

/-- The alternating map `(a₁, …, a_k) ↦ det (aᵢ(vⱼ))`. -/
def alt (v : Fin k → X n) : X n [⋀^Fin k]→ₗ[ℝ] ℝ :=
  (detRowAlternating (R := ℝ) (n := Fin k)).compLinearMap
    (LinearMap.pi fun j => (dotProductBilin ℝ ℝ).flip (v j))
/-- The value of a form at `k` vectors, see `ev_word`. -/
def ev (v : Fin k → X n) : Λ n →ₗ[ℝ] ℝ := liftAlternating (Pi.single k (alt v))

/-- The value of `a₁ ∧ … ∧ a_k` is the determinant. -/
lemma ev_word (v a : Fin k → X n) :
    ev v (ιMulti ℝ k a) = det (of fun i j => a i ⬝ᵥ v j) := by
  rw [ev, liftAlternating_apply_ιMulti, Pi.single_eq_same]; rfl

lemma ev_one (v a : X n) : ev ![v] (ι ℝ a) = a ⬝ᵥ v := by
  have := ev_word ![v] ![a]
  rw [ιMulti_apply] at this
  simpa using this
lemma ev_two (v w a b : X n) : ev ![v, w] (ι ℝ a * ι ℝ b) = (a ⬝ᵥ v) * (b ⬝ᵥ w) - (a ⬝ᵥ w) * (b ⬝ᵥ v) := by
  have := ev_word ![v, w] ![a, b]
  rw [ιMulti_apply] at this
  simpa [det_fin_two, List.ofFn_succ] using this
lemma e_dot (i : Fin n) (v : X n) : e i ⬝ᵥ v = v i := by simp [e]

/-! Matrices of forms -/
abbrev R (n r : ℕ) := Matrix (Fin r) (Fin r) (Λ n)
abbrev B (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

/-- The derivative of a matrix of forms, entry by entry. -/
def dM (A : X n → R n r) (x : X n) : R n r := of fun k l => d (fun y => A y k l) x
/-- The curvature `dA + A ∧ A`. -/
def F (A : X n → R n r) (x : X n) : R n r := dM A x + A x * A x
/-- `d_A σ = dσ + A ∧ σ` for a column of forms. -/
def dA (A : X n → R n r) (σ : X n → Fin r → Λ n) (x : X n) (k : Fin r) : Λ n :=
  d (fun y => σ y k) x + ∑ j, A x k j * σ x j
/-- `∇_v s`, the value of `ds + As` at the vector `v`. -/
def nab (A : X n → R n r) (v : X n) (s : X n → Fin r → ℝ) (x : X n) (k : Fin r) : ℝ :=
  fderiv ℝ (fun y => s y k) x v + ∑ j, ev ![v] (A x k j) * s x j
/-- Matrices of functions as matrices of forms of degree `0`. -/
def up : B r →ₐ[ℝ] R n r := (Algebra.ofId ℝ (Λ n)).mapMatrix
/-- A matrix of forms of degree `1`. -/
def One (M : R n r) : Prop := ∀ k l, M k l ∈ LinearMap.range (ι ℝ : X n →ₗ[ℝ] Λ n)

section entries
variable {K : Type} [NormedRing K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def entry (k l : Fin r) : Matrix (Fin r) (Fin r) K →L[ℝ] K :=
  LinearMap.toContinuousLinearMap (entryLinearMap ℝ K k l)
def sing (k l : Fin r) : K →L[ℝ] Matrix (Fin r) (Fin r) K :=
  LinearMap.toContinuousLinearMap (singleLinearMap ℝ k l)
/-- A matrix of functions is smooth exactly if its entries are. -/
lemma smooth_iff {g : E → Matrix (Fin r) (Fin r) K} {x : E} :
    ContDiffAt ℝ ∞ g x ↔ ∀ k l, ContDiffAt ℝ ∞ (fun y => g y k l) x := by
  constructor
  · intro h k l
    exact (ContinuousLinearMap.contDiff (entry k l)).contDiffAt.comp x h
  · intro h
    have e : g = fun y => ∑ k, ∑ l, sing k l (g y k l) := by
      funext y; exact matrix_eq_sum_single (g y)
    rw [e]
    exact ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
      ContDiffAt.comp (g := sing k l) (f := fun y => g y k l) x
        (ContinuousLinearMap.contDiff (𝕜 := ℝ) (sing (K := K) k l)).contDiffAt (h k l)
lemma fderiv_entry {g : E → Matrix (Fin r) (Fin r) K} {x : E} (h : DifferentiableAt ℝ g x)
    (v : E) (k l : Fin r) : fderiv ℝ (fun y => g y k l) x v = fderiv ℝ g x v k l :=
  congrArg (fun T : E →L[ℝ] K => T v) ((entry (K := K) k l).hasFDerivAt.comp x h.hasFDerivAt).fderiv
end entries

/-- `dxᵢ` times the unit matrix. -/
def D (i : Fin n) : R n r := scalar (Fin r) (dx i)
/-- The derivative, written with products of matrices. -/
def del (A : X n → R n r) (x : X n) : R n r := ∑ i, D i * fderiv ℝ A x (e i)

lemma del_eq {A : X n → R n r} {x : X n} (h : DifferentiableAt ℝ A x) : dM A x = del A x := by
  ext k l
  simp only [dM, of_apply, d, del, Matrix.sum_apply, D, scalar_apply, diagonal_mul, fderiv_entry h]

lemma swap (a b : X n) : ι ℝ a * ι ℝ b = -(ι ℝ b * ι ℝ a) := eq_neg_of_add_eq_zero_left (ι_add_mul_swap a b)
lemma D_swap (i j : Fin n) : (D i * D j : R n r) = -(D j * D i) := by
  simp only [D, ← map_mul, dx]; rw [swap, map_neg]
lemma D_anti {M : R n r} (h : One M) (i : Fin n) : M * D i = -(D i * M) := by
  ext k l
  obtain ⟨a, ha⟩ := h k l
  simp only [D, scalar_apply, mul_diagonal, diagonal_mul, Matrix.neg_apply, ← ha, dx, swap a]
lemma D_up (b : B r) (i : Fin n) : (up b : R n r) * D i = D i * up b := by
  ext k l
  simp only [D, scalar_apply, mul_diagonal, diagonal_mul]
  exact Algebra.commutes (b k l) (dx i : Λ n)

lemma del_add {M N : X n → R n r} {x : X n} (hM : DifferentiableAt ℝ M x)
    (hN : DifferentiableAt ℝ N x) : del (fun y => M y + N y) x = del M x + del N x := by
  simp only [del]
  rw [fderiv_fun_add hM hN, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [_root_.add_apply, mul_add]

lemma prod {M N : X n → R n r} {x : X n} (hM : DifferentiableAt ℝ M x)
    (hN : DifferentiableAt ℝ N x) (v : X n) :
    fderiv ℝ (fun y => M y * N y) x v = M x * fderiv ℝ N x v + fderiv ℝ M x v * N x := by
  have h : HasFDerivAt (fun y => M y * N y) _ x := hM.hasFDerivAt.mul' hN.hasFDerivAt
  rw [h.fderiv]; simp

/-- The product rule for a matrix of forms of degree `1`. -/
lemma leib_one {M N : X n → R n r} {x : X n} (hM : DifferentiableAt ℝ M x)
    (hN : DifferentiableAt ℝ N x) (h : One (M x)) :
    del (fun y => M y * N y) x = del M x * N x - M x * del N x := by
  simp only [del, prod hM hN, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc (M x), D_anti h]; noncomm_ring

/-- The product rule for a matrix of functions. -/
lemma leib_zero {g : X n → B r} {N : X n → R n r} {x : X n}
    (hM : DifferentiableAt ℝ (fun y => (up (g y) : R n r)) x) (hN : DifferentiableAt ℝ N x) :
    del (fun y => up (g y) * N y) x = del (fun y => up (g y)) x * N x + up (g x) * del N x := by
  simp only [del, prod hM hN, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc (up (g x)), D_up]; noncomm_ring

lemma del_smooth {A : X n → R n r} {x : X n} (h : ContDiffAt ℝ ∞ A x) : ContDiffAt ℝ ∞ (del A) x :=
  ContDiffAt.sum fun i _ => contDiffAt_const.mul
    ((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

/-- `d(dω) = 0`. -/
lemma del_del {A : X n → R n r} {x : X n} (h : ContDiffAt ℝ ∞ A x) : del (del A) x = 0 := by
  have h1 := (h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  let S (i j : Fin n) : R n r := fderiv ℝ (fderiv ℝ A) x (e i) (e j)
  have sym (i j) : S i j = S j i := h.isSymmSndFDerivAt (by simp) (e i) (e j)
  have inner (j i : Fin n) : fderiv ℝ (fun y => (D i : R n r) * fderiv ℝ A y (e i)) x (e j) =
      D i * S j i := by
    have a : DifferentiableAt ℝ (fun y => fderiv ℝ A y (e i)) x :=
      h1.clm_apply (differentiableAt_const _)
    have a' : HasFDerivAt (fun y => fderiv ℝ A y (e i)) _ x :=
      (ContinuousLinearMap.apply ℝ (R n r) (e i)).hasFDerivAt.comp x h1.hasFDerivAt
    have c : HasFDerivAt (fun _ : X n => (D i : R n r)) (0 : X n →L[ℝ] R n r) x :=
      hasFDerivAt_const _ _
    rw [prod c.differentiableAt a, a'.fderiv, c.fderiv]
    simp [S]
  have e1 : del (del A) x = ∑ j, ∑ i, D j * (D i * S j i) := by
    unfold del
    refine Finset.sum_congr rfl fun j _ => ?_
    have t (i : Fin n) : DifferentiableAt ℝ (fun y => (D i : R n r) * fderiv ℝ A y (e i)) x :=
      (differentiableAt_const (D i)).fun_mul (h1.clm_apply (differentiableAt_const (e i)))
    rw [fderiv_fun_sum fun i _ => t i, _root_.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [inner]
  have z : (∑ j, ∑ i, (D j * (D i * S j i) : R n r)) + ∑ j, ∑ i, D j * (D i * S j i) = 0 := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc, D_swap, sym]; noncomm_ring
  rw [e1]
  rw [← two_smul ℝ] at z
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

/-- Step 1. The computation of the square, for the columns of a matrix. -/
lemma square {A S : X n → R n r} {x : X n} (hA : ContDiffAt ℝ ∞ A x) (hS : ContDiffAt ℝ ∞ S x)
    (h : One (A x)) : del (fun y => del S y + A y * S y) x + A x * (del S x + A x * S x) =
      (del A x + A x * A x) * S x := by
  have a := hA.differentiableAt (by simp)
  have s := hS.differentiableAt (by simp)
  rw [del_add ((del_smooth hS).differentiableAt (by simp)) (a.fun_mul s), del_del hS, leib_one a s h]
  noncomm_ring

/-! Values at vectors -/

/-- The values of the entries. -/
def evM (v : Fin k → X n) : R n r →L[ℝ] B r := LinearMap.toContinuousLinearMap (ev v).mapMatrix
lemma evM_apply (v : Fin k → X n) (M : R n r) (i j : Fin r) : evM v M i j = ev v (M i j) := rfl

lemma evM_mul (v w : X n) {M N : R n r} (hM : One M) (hN : One N) :
    evM ![v, w] (M * N) = evM ![v] M * evM ![w] N - evM ![w] M * evM ![v] N := by
  ext i j
  simp only [evM_apply, Matrix.mul_apply, Matrix.sub_apply, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨a, ha⟩ := hM i l
  obtain ⟨b, hb⟩ := hN l j
  rw [← ha, ← hb, ev_two, ev_one, ev_one, ev_one, ev_one]

lemma evM_D (v w : X n) (i : Fin n) {N : R n r} (hN : One N) :
    evM ![v, w] (D i * N) = v i • evM ![w] N - w i • evM ![v] N := by
  ext k l
  obtain ⟨b, hb⟩ := hN k l
  simp only [evM_apply, D, scalar_apply, diagonal_mul, Matrix.sub_apply, Matrix.smul_apply, ← hb, dx,
    ev_two, ev_one, e_dot, smul_eq_mul]

lemma evM_up_D (v : X n) (i : Fin n) (b : B r) : evM ![v] (D i * up b : R n r) = v i • b := by
  ext k l
  simp only [evM_apply, D, scalar_apply, diagonal_mul, Matrix.smul_apply]
  change ev ![v] (dx i * algebraMap ℝ (Λ n) (b k l)) = _
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, dx, ev_one, e_dot, smul_eq_mul, smul_eq_mul,
    mul_comm]

lemma evM_up (v : X n) (M : R n r) (b : B r) : evM ![v] (M * up b) = evM ![v] M * b := by
  ext k l
  simp only [evM_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ev ![v] (M k j * algebraMap ℝ (Λ n) (b j l)) = _
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma vec_sum (v : X n) : v = ∑ i, v i • e i := by
  have := (Pi.basisFun ℝ (Fin n)).sum_repr v
  simpa [e] using this.symm

lemma fderiv_sum' {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (T : X n →L[ℝ] G) (v : X n) :
    ∑ i, v i • T (e i) = T v := by
  conv_rhs => rw [vec_sum v, map_sum]
  simp

/-- The projection to the forms of degree `1`. -/
def proj : R n r →L[ℝ] R n r := LinearMap.toContinuousLinearMap ((ι ℝ).comp ιInv).mapMatrix
lemma proj_one (M : R n r) : One (proj M) := fun k l => ⟨ιInv (M k l), rfl⟩
lemma proj_eq {M : R n r} (h : One M) : proj M = M := by
  ext k l
  obtain ⟨a, ha⟩ := h k l
  change ι ℝ (ιInv (M k l)) = M k l
  rw [← ha, ι_leftInverse]
/-- The partial derivatives of a form of degree `1` have degree `1`. -/
lemma fderiv_one {M : X n → R n r} {x : X n} (hM : DifferentiableAt ℝ M x)
    (h : ∀ᶠ y in 𝓝 x, One (M y)) (v : X n) : One (fderiv ℝ M x v) := by
  have e : M =ᶠ[𝓝 x] fun y => proj (M y) := h.mono fun y hy => (proj_eq hy).symm
  have f : HasFDerivAt (fun y => proj (M y)) _ x := proj.hasFDerivAt.comp x hM.hasFDerivAt
  rw [e.fderiv_eq, f.fderiv]
  exact proj_one _

lemma fderiv_evM {M : X n → R n r} {x : X n} (hM : DifferentiableAt ℝ M x) (w : Fin k → X n)
    (v : X n) : fderiv ℝ (fun y => evM w (M y)) x v = evM w (fderiv ℝ M x v) := by
  have f : HasFDerivAt (fun y => evM w (M y)) _ x := (evM w).hasFDerivAt.comp x hM.hasFDerivAt
  rw [f.fderiv]; rfl

/-- Step 1. `dA(v, w) = ∂_v A_w - ∂_w A_v`. -/
lemma evM_del {M : X n → R n r} {x : X n} (hM : DifferentiableAt ℝ M x)
    (h : ∀ᶠ y in 𝓝 x, One (M y)) (v w : X n) : evM ![v, w] (del M x) =
      fderiv ℝ (fun y => evM ![w] (M y)) x v - fderiv ℝ (fun y => evM ![v] (M y)) x w := by
  rw [del, map_sum]
  simp only [evM_D _ _ _ (fderiv_one hM h _), ← fderiv_evM hM]
  rw [Finset.sum_sub_distrib, fderiv_sum', fderiv_sum']

lemma up_diff {g : X n → B r} {x : X n} (h : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => (up (g y) : R n r)) x :=
  ContDiffAt.comp (g := LinearMap.toContinuousLinearMap (up : B r →ₐ[ℝ] R n r).toLinearMap) x
    (ContinuousLinearMap.contDiff _).contDiffAt h

lemma fderiv_up {g : X n → B r} {x : X n} (h : DifferentiableAt ℝ g x) (v : X n) :
    fderiv ℝ (fun y => (up (g y) : R n r)) x v = up (fderiv ℝ g x v) := by
  have f : HasFDerivAt (fun y => (up (g y) : R n r)) _ x :=
    (LinearMap.toContinuousLinearMap (up : B r →ₐ[ℝ] R n r).toLinearMap).hasFDerivAt.comp x
      h.hasFDerivAt
  rw [f.fderiv]; rfl

/-- `dg(v) = ∂_v g`. -/
lemma evM_del_up {g : X n → B r} {x : X n} (h : DifferentiableAt ℝ g x) (v : X n) :
    evM ![v] (del (fun y => (up (g y) : R n r)) x) = fderiv ℝ g x v := by
  rw [del, map_sum]
  simp only [fderiv_up h, evM_up_D, fderiv_sum']

/-- The derivative of a matrix of functions has degree `1`. -/
lemma del_up_one {g : X n → B r} {x : X n} (h : DifferentiableAt ℝ g x) :
    One (del (fun y => (up (g y) : R n r)) x) := by
  intro k l
  simp only [del, Matrix.sum_apply, fderiv_up h]
  refine Submodule.sum_mem _ fun i _ => ?_
  simp only [D, scalar_apply, diagonal_mul]
  change dx i * algebraMap ℝ (Λ n) _ ∈ _
  rw [← Algebra.commutes, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ ⟨e i, rfl⟩

lemma mul_up_one {M : R n r} (h : One M) (b : B r) : One (M * up b) := by
  intro k l
  rw [Matrix.mul_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  change M k j * algebraMap ℝ (Λ n) _ ∈ _
  rw [← Algebra.commutes, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (h k j)

/-- A form of degree `1` is determined by its values at the vectors of the basis. -/
lemma one_zero {M : R n r} (h : One M) (z : ∀ j, evM ![e j] M = 0) : M = 0 := by
  ext k l
  obtain ⟨a, ha⟩ := h k l
  have : a = 0 := by
    funext j
    have := congrFun (congrFun (z j) k) l
    rw [evM_apply, ← ha, ev_one] at this
    simpa [e] using this
  rw [← ha, this, map_zero]; rfl

/-! The parts of the statement. `U` is open, and `A` is a matrix of smooth forms of degree `1`. -/

/-- Smooth on `U`, entry by entry. -/
def Smooth {K : Type} [NormedRing K] [NormedAlgebra ℝ K] (U : Set (X n))
    (g : X n → Matrix (Fin r) (Fin r) K) : Prop :=
  ∀ k l, ContDiffOn ℝ ∞ (fun x => g x k l) U

section parts
variable {U : Set (X n)} {A : X n → R n r}

lemma at_smooth {K : Type} [NormedRing K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    (ho : IsOpen U) {g : X n → Matrix (Fin r) (Fin r) K} (h : Smooth U g) {x : X n} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ g x := smooth_iff.mpr fun k l => (h k l).contDiffAt (ho.mem_nhds hx)
lemma smooth_on {K : Type} [NormedRing K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    {g : X n → Matrix (Fin r) (Fin r) K} (h : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) : Smooth U g :=
  fun k l x hx => (smooth_iff.mp (h x hx) k l).contDiffWithinAt

lemma F_eq (h : DifferentiableAt ℝ A x) : F A x = del A x + A x * A x := by rw [F, del_eq h]

/-- Step 1, part (a), for forms of all degrees. -/
theorem partA (ho : IsOpen U) (sA : Smooth U A) (one : ∀ x ∈ U, One (A x))
    (σ : X n → Fin r → Λ n) (sσ : ∀ k, ContDiffOn ℝ ∞ (fun x => σ x k) U) {x : X n} (hx : x ∈ U)
    (k : Fin r) : dA A (dA A σ) x k = ∑ j, F A x k j * σ x j := by
  let S : X n → R n r := fun y => of fun i _ => σ y i
  have hS (y : X n) (hy : y ∈ U) : ContDiffAt ℝ ∞ S y :=
    smooth_iff.mpr fun i _ => (sσ i).contDiffAt (ho.mem_nhds hy)
  have key (y : X n) (hy : y ∈ U) (i l : Fin r) :
      dA A σ y i = (del S y + A y * S y) i l := by
    rw [← del_eq ((hS y hy).differentiableAt (by simp))]
    simp [dA, dM, S, Matrix.mul_apply]
  have a := at_smooth ho sA hx
  have sq := square a (hS x hx) (one x hx)
  have T : ContDiffAt ℝ ∞ (fun y => del S y + A y * S y) x :=
    (del_smooth (hS x hx)).add (a.mul (hS x hx))
  have near : (fun y => dA A σ y k) =ᶠ[𝓝 x] fun y => (del S y + A y * S y) k k :=
    (ho.eventually_mem hx).mono fun y hy => key y hy k k
  have fin := congrFun (congrFun sq k) k
  rw [← F_eq (a.differentiableAt (by simp)), ← del_eq (T.differentiableAt (by simp))] at fin
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at fin
  have d1 : d (fun y => dA A σ y k) x = d (fun y => (del S y + A y * S y) k k) x := by
    simp only [d, near.fderiv_eq]
  rw [dA, d1]
  simp only [key x hx _ k]
  exact fin

/-- Step 1, the second formula of part (a). -/
theorem partA' (ho : IsOpen U) (sA : Smooth U A) (one : ∀ x ∈ U, One (A x))
    (s : X n → Fin r → ℝ) (ss : ∀ k, ContDiffOn ℝ ∞ (fun x => s x k) U) (v w : X n) {x : X n}
    (hx : x ∈ U) (k : Fin r) : nab A v (nab A w s) x k - nab A w (nab A v s) x k =
      ∑ j, ev ![v, w] (F A x k j) * s x j := by
  let S : X n → B r := fun y => of fun i _ => s y i
  have hS (y : X n) (hy : y ∈ U) : ContDiffAt ℝ ∞ S y :=
    smooth_iff.mpr fun i _ => (ss i).contDiffAt (ho.mem_nhds hy)
  let a (v y : X n) : B r := evM ![v] (A y)
  have ha (v y : X n) (hy : y ∈ U) : ContDiffAt ℝ ∞ (a v) y :=
    (ContinuousLinearMap.contDiff (evM ![v])).contDiffAt.comp y (at_smooth ho sA hy)
  let T (v y : X n) : B r := fderiv ℝ S y v + a v y * S y
  have key (v y : X n) (hy : y ∈ U) (i l : Fin r) : nab A v s y i = T v y i l := by
    have h := fderiv_entry ((hS y hy).differentiableAt (by simp)) v i l
    simp only [T, Matrix.add_apply, ← h, Matrix.mul_apply]; rfl
  have dS := (hS x hx).differentiableAt (by simp)
  have ddS := ((hS x hx).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have dT (v u : X n) : HasFDerivAt (T v) _ x :=
    ((ContinuousLinearMap.apply ℝ (B r) v).hasFDerivAt.comp x ddS.hasFDerivAt).add
      (((ha v x hx).differentiableAt (by simp)).hasFDerivAt.mul' dS.hasFDerivAt)
  have second (v u : X n) : nab A u (nab A v s) x k = (fderiv ℝ (fderiv ℝ S) x u v +
      (a v x * fderiv ℝ S x u + fderiv ℝ (a v) x u * S x) + a u x * T v x) k k := by
    have near : (fun y => nab A v s y k) =ᶠ[𝓝 x] fun y => T v y k k :=
      (ho.eventually_mem hx).mono fun y hy => key v y hy k k
    rw [nab, near.fderiv_eq, fderiv_entry (dT v u).differentiableAt, (dT v u).fderiv]
    simp only [key v x hx _ k, Matrix.add_apply, Matrix.mul_apply (M := a u x)]
    simp [Matrix.add_apply]; rfl
  have sym : fderiv ℝ (fderiv ℝ S) x v w = fderiv ℝ (fderiv ℝ S) x w v :=
    (hS x hx).isSymmSndFDerivAt (by simp) v w
  have dAx := (at_smooth ho sA hx).differentiableAt (by simp)
  have curv : evM ![v, w] (F A x) =
      fderiv ℝ (a w) x v - fderiv ℝ (a v) x w + (a v x * a w x - a w x * a v x) := by
    rw [F_eq dAx, map_add, evM_mul _ _ (one x hx) (one x hx),
      evM_del dAx ((ho.eventually_mem hx).mono fun y hy => one y hy)]
  have fin : evM ![v, w] (F A x) * S x = (fderiv ℝ (fderiv ℝ S) x v w +
      (a w x * fderiv ℝ S x v + fderiv ℝ (a w) x v * S x) + a v x * T w x) -
      (fderiv ℝ (fderiv ℝ S) x w v + (a v x * fderiv ℝ S x w + fderiv ℝ (a v) x w * S x) +
        a w x * T v x) := by
    rw [curv, sym]; simp only [T]; noncomm_ring
  rw [second, second, ← Matrix.sub_apply, ← fin, Matrix.mul_apply]
  rfl

/-- The matrix `g⁻¹Ag + g⁻¹dg`. -/
def gauge (A : X n → R n r) (g : X n → B r) (x : X n) : R n r :=
  up (g x)⁻¹ * A x * up (g x) + up (g x)⁻¹ * dM (fun y => up (g y)) x

lemma up_inv {g : B r} (h : IsUnit g.det) : (up g : R n r) * up g⁻¹ = 1 ∧ (up g⁻¹ : R n r) * up g = 1 := by
  rw [← map_mul, ← map_mul, mul_nonsing_inv _ h, nonsing_inv_mul _ h, map_one]; exact ⟨rfl, rfl⟩

lemma inv_smooth {g : X n → B r} {x : X n} (h : ContDiffAt ℝ ∞ g x) (u : IsUnit (g x).det) :
    ContDiffAt ℝ ∞ (fun y => (g y)⁻¹) x := by
  simp only [nonsing_inv_eq_ringInverse]
  obtain ⟨v, hv⟩ := (isUnit_iff_isUnit_det _).mpr u
  refine ContDiffAt.comp (g := Ring.inverse) x ?_ h
  rw [← hv]; exact contDiffAt_ringInverse ℝ v

/-- Step 2, part (b). -/
theorem partB (ho : IsOpen U) (sA : Smooth U A) (one : ∀ x ∈ U, One (A x)) (g : X n → B r)
    (sg : Smooth U g) (ug : ∀ x ∈ U, IsUnit (g x).det) {x : X n} (hx : x ∈ U) :
    F (gauge A g) x = up (g x)⁻¹ * F A x * up (g x) := by
  let G : X n → R n r := fun y => up (g y)
  have sG (y : X n) (hy : y ∈ U) : ContDiffAt ℝ ∞ G y := up_diff (at_smooth ho sg hy)
  have near : gauge A g =ᶠ[𝓝 x] fun y => up (g y)⁻¹ * A y * up (g y) + up (g y)⁻¹ * del G y :=
    (ho.eventually_mem hx).mono fun y hy => by
      rw [gauge, del_eq ((sG y hy).differentiableAt (by simp))]
  have sI := up_diff (n := n) (inv_smooth (at_smooth ho sg hx) (ug x hx))
  have sA' : ContDiffAt ℝ ∞ (gauge A g) x :=
    (((sI.mul (at_smooth ho sA hx)).mul (sG x hx)).add (sI.mul (del_smooth (sG x hx)))).congr_of_eventuallyEq
      near
  have dA' := sA'.differentiableAt (by simp)
  have dAx := (at_smooth ho sA hx).differentiableAt (by simp)
  have dG := (sG x hx).differentiableAt (by simp)
  -- the equation for `A'` says `dg = gA' - Ag`
  have eqn (y : X n) (hy : y ∈ U) : del G y = G y * gauge A g y - A y * G y := by
    rw [gauge, del_eq ((sG y hy).differentiableAt (by simp)), mul_add, ← mul_assoc, ← mul_assoc,
      ← mul_assoc]
    change _ = up (g y) * up (g y)⁻¹ * A y * G y + up (g y) * up (g y)⁻¹ * del G y - A y * G y
    rw [(up_inv (ug y hy)).1]; noncomm_ring
  have eqn' : (fun y => G y * gauge A g y) =ᶠ[𝓝 x] fun y => del G y + A y * G y :=
    (ho.eventually_mem hx).mono fun y hy => by simp only [eqn y hy]; noncomm_ring
  -- apply `d`
  have apply_d : del G x * gauge A g x + G x * del (gauge A g) x =
      del A x * G x - A x * del G x := by
    rw [← leib_zero dG dA', ← leib_one dAx dG (one x hx)]
    have : del (fun y => G y * gauge A g y) x = del (fun y => del G y + A y * G y) x := by
      simp only [del, eqn'.fderiv_eq]
    rw [this, del_add ((del_smooth (sG x hx)).differentiableAt (by simp)) (dAx.fun_mul dG),
      del_del (sG x hx), zero_add]
  have main : G x * F (gauge A g) x = F A x * G x := by
    rw [F_eq dA', F_eq dAx]
    rw [eqn x hx] at apply_d
    have := eq_sub_of_add_eq' apply_d
    rw [mul_add, this]; noncomm_ring
  rw [mul_assoc, ← main, ← mul_assoc]
  change _ = up (g x)⁻¹ * up (g x) * _
  rw [(up_inv (ug x hx)).2, one_mul]

/-- Step 3, part (c). -/
theorem partC (ho : IsOpen U) (sA : Smooth U A) (one : ∀ x ∈ U, One (A x)) {x : X n} (hx : x ∈ U) :
    dM (F A) x + A x * F A x - F A x * A x = 0 := by
  have a := at_smooth ho sA hx
  have dAx := a.differentiableAt (by simp)
  have near : F A =ᶠ[𝓝 x] fun y => del A y + A y * A y :=
    (ho.eventually_mem hx).mono fun y hy => F_eq ((at_smooth ho sA hy).differentiableAt (by simp))
  have sF : ContDiffAt ℝ ∞ (F A) x := ((del_smooth a).add (a.mul a)).congr_of_eventuallyEq near
  have dF : dM (F A) x = del A x * A x - A x * del A x := by
    rw [del_eq (sF.differentiableAt (by simp))]
    have : del (F A) x = del (fun y => del A y + A y * A y) x := by simp only [del, near.fderiv_eq]
    rw [this, del_add ((del_smooth a).differentiableAt (by simp)) (dAx.fun_mul dAx), del_del a,
      leib_one dAx dAx (one x hx), zero_add]
  rw [dF, F_eq dAx]; noncomm_ring

/-- Step 4. A parallel basis forces curvature zero. -/
lemma flat (ho : IsOpen U) (sA : Smooth U A) (one : ∀ x ∈ U, One (A x)) (g : X n → B r)
    (sg : Smooth U g) (ug : ∀ x ∈ U, IsUnit (g x).det)
    (par : ∀ x ∈ U, dM (fun y => up (g y)) x + A x * up (g x) = 0) {x : X n} (hx : x ∈ U) :
    F A x = 0 := by
  let G : X n → R n r := fun y => up (g y)
  have sG (y : X n) (hy : y ∈ U) : ContDiffAt ℝ ∞ G y := up_diff (at_smooth ho sg hy)
  have p (y : X n) (hy : y ∈ U) : del G y + A y * G y = 0 := by
    rw [← del_eq ((sG y hy).differentiableAt (by simp))]; exact par y hy
  have sq := square (at_smooth ho sA hx) (sG x hx) (one x hx)
  have near : (fun y => del G y + A y * G y) =ᶠ[𝓝 x] fun _ => 0 :=
    (ho.eventually_mem hx).mono fun y hy => p y hy
  have z : del (fun y => del G y + A y * G y) x = 0 := by
    have c : fderiv ℝ (fun y => del G y + A y * G y) x = 0 :=
      near.fderiv_eq.trans (hasFDerivAt_const (0 : R n r) x).fderiv
    rw [del, c]; simp
  rw [z, p x hx, mul_zero, add_zero, ← F_eq ((at_smooth ho sA hx).differentiableAt (by simp))] at sq
  calc F A x = F A x * (up (g x) * up (g x)⁻¹) := by rw [(up_inv (ug x hx)).1, mul_one]
    _ = 0 := by rw [← mul_assoc]; change F A x * G x * _ = 0; rw [← sq, zero_mul]

/-- Step 4. In the bases of `g` the connection has the matrix zero. -/
lemma gauge_zero (g : X n → B r) {x : X n}
    (par : dM (fun y => up (g y)) x + A x * up (g x) = 0) : gauge A g x = 0 := by
  rw [gauge, mul_assoc, ← mul_add, add_comm, par, mul_zero]

/-- Step 4. The columns of `g` are parallel sections. -/
lemma columns (ho : IsOpen U) (g : X n → B r) (sg : Smooth U g) {x : X n} (hx : x ∈ U)
    (par : dM (fun y => up (g y)) x + A x * up (g x) = 0) (v : X n) (k l : Fin r) :
    nab A v (fun y i => g y i l) x k = 0 := by
  have s := at_smooth ho sg hx
  have dg := s.differentiableAt (by simp)
  rw [del_eq ((up_diff s).differentiableAt (by simp))] at par
  have h := congrFun (congrFun (congrArg (evM ![v]) par) k) l
  rw [map_add, evM_del_up dg, evM_up, map_zero, Matrix.add_apply, Matrix.mul_apply,
    ← fderiv_entry dg] at h
  exact h

/-- The value `A_y(v)`, written so that it is linear in `v` for every `A`. -/
def val (A : X n → R n r) (p : X n × X n) : B r := ∑ i, p.2 i • evM ![e i] (A p.1)

lemma val_eq {y : X n} (h : One (A y)) (v : X n) : val A (y, v) = evM ![v] (A y) := by
  ext k l
  obtain ⟨a, ha⟩ := h k l
  simp only [val, Matrix.sum_apply, Matrix.smul_apply, evM_apply, ← ha, ev_one, smul_eq_mul]
  refine (Finset.sum_congr rfl fun i _ => ?_ : _ = ∑ i, a i * v i)
  rw [dotProduct_comm, e_dot, mul_comm]

lemma val_smul (y v : X n) (c : ℝ) : val A (y, c • v) = c • val A (y, v) := by
  simp [val, Finset.smul_sum, smul_smul]

scoped instance : CompleteSpace (B r) := FiniteDimensional.completeSpace ℝ (B r)
/-- The interval from `0` to `1`. -/
local notation "I₀" => Icc (0 : ℝ) 1

/-- Step 5. The bases carried along the rays: `g` is smooth and invertible, `g(0) = 1`, and
`dg + Ag` has the value `0` at `x` for the vector `x`. -/
lemma radial (ho : IsOpen U) (star : ∀ x ∈ U, ∀ t ∈ I₀, t • x ∈ U) (sA : Smooth U A)
    (one : ∀ x ∈ U, One (A x)) : ∃ g : X n → B r, (∀ x ∈ U, g 0 = 1) ∧ Smooth U g ∧
      (∀ x ∈ U, IsUnit (g x).det) ∧
      ∀ x ∈ U, fderiv ℝ g x x + evM ![x] (A x) * g x = 0 := by
  have sa : ContDiffOn ℝ ∞ (val A) (U ×ˢ univ) := by
    intro p hp
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.sum fun i _ => ?_)
    have h1 : ContDiffAt ℝ ∞ (fun p : X n × X n => p.2 i) p := by fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun y => evM ![e i] (A y)) p.1 :=
      (ContinuousLinearMap.contDiff (evM ![e i])).contDiffAt.comp p.1 (at_smooth ho sA hp.1)
    exact h1.smul (ContDiffAt.comp (f := Prod.fst) p h2 contDiffAt_fst)
  obtain ⟨Y, hY, sY⟩ := LinearFlow.rays ho star (val A) sa
  -- the coefficient is continuous along each ray
  have ca (x : X n) (hx : x ∈ U) : ContinuousOn (fun t : ℝ => val A (t • x, x)) I₀ :=
    sa.continuousOn.comp (by fun_prop) fun t ht => ⟨star x hx t ht, mem_univ _⟩
  have sg (x : X n) (hx : x ∈ U) : ContDiffAt ℝ ∞ (fun y => Y y 1) x :=
    sY.contDiffAt (ho.mem_nhds hx)
  -- uniqueness: the solution to `τx` is a part of the solution to `x`
  have scale (x : X n) (hx : x ∈ U) (t : ℝ) (ht : t ∈ I₀) : Y (t • x) 1 = Y x t := by
    have hy := star x hx t ht
    have h := LinearFlow.unique (q := fun s => -val A (s • t • x, t • x))
      (f := fun s => Y (t • x) s - Y x (t * s)) (ca _ hy).neg (fun s hs => by
        have ts : t * s ∈ I₀ := ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩
        have h1 := (hY _ hy).2 s hs
        have h2 := ((hY x hx).2 _ ts).scomp s ((hasDerivAt_id s).const_mul t)
        refine (h1.sub h2).congr_deriv ?_
        rw [val_smul, smul_smul, mul_comm s t, mul_one, mul_sub, neg_mul, neg_mul, neg_mul,
          smul_neg, smul_mul_assoc, smul_mul_assoc]) (by simp [(hY _ hy).1, (hY x hx).1]) 1 ⟨zero_le_one, le_rfl⟩
    simpa [sub_eq_zero] using h
  refine ⟨fun x => Y x 1, fun x hx => ?_, smooth_on sg, fun x hx => ?_, fun x hx => ?_⟩
  · have := scale x hx 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_smul] at this
    exact this.trans (hY x hx).1
  · -- a combination of the columns that vanishes at the end vanishes at the start
    rw [isUnit_iff_ne_zero]
    intro z
    obtain ⟨c, hc, h0⟩ := exists_mulVec_eq_zero_iff.mpr z
    let C : B r := of fun i _ => c i
    have hC : Y x 1 * C = 0 := by
      ext i j; exact congrFun h0 i
    have rev {t : ℝ} (ht : t ∈ I₀) : 1 - t ∈ I₀ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h := LinearFlow.unique (q := fun s => val A ((1 - s) • x, x))
      (f := fun s => Y x (1 - s) * C)
      ((ca x hx).comp (by fun_prop) fun s hs => rev hs) (fun s hs => by
        have h1 := ((hY x hx).2 _ (rev hs)).scomp s ((hasDerivAt_id s).const_sub 1)
        refine (h1.mul_const C).congr_deriv ?_
        simp [mul_assoc]) (by simpa using hC) 1 ⟨zero_le_one, le_rfl⟩
    rw [sub_self, (hY x hx).1, one_mul] at h
    exact hc (funext fun i => congrFun (congrFun h i) i)
  · -- differentiate `g(τx) = Y(τ, x)` at `τ = 1`
    have m : (1 : ℝ) ∈ I₀ := ⟨zero_le_one, le_rfl⟩
    have dg : HasFDerivAt (fun y => Y y 1) (fderiv ℝ (fun y => Y y 1) x) ((1 : ℝ) • x) := by
      rw [one_smul]; exact ((sg x hx).differentiableAt (by simp)).hasFDerivAt
    have h1 := (dg.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)).hasDerivWithinAt (s := I₀)
    have h2 := ((hY x hx).2 1 m).hasDerivWithinAt (s := I₀)
    have h3 := h1.congr_of_eventuallyEq (f₁ := Y x)
      (eventually_mem_nhdsWithin.mono fun t ht => (scale x hx t ht).symm) (by simp)
    have eq := (uniqueDiffOn_Icc zero_lt_one 1 m).eq_deriv _ h3 h2
    rw [one_smul, val_eq (one x hx)] at eq
    change fderiv ℝ (fun y => Y y 1) x x + evM ![x] (A x) * Y x 1 = 0
    rw [eq]; noncomm_ring

/-- Step 6. If the curvature is zero, these bases are parallel. -/
lemma parallel (ho : IsOpen U) (star : ∀ x ∈ U, ∀ t ∈ I₀, t • x ∈ U) (sA : Smooth U A)
    (one : ∀ x ∈ U, One (A x)) (zero : ∀ x ∈ U, F A x = 0) (g : X n → B r) (sg : Smooth U g)
    (rad : ∀ x ∈ U, fderiv ℝ g x x + evM ![x] (A x) * g x = 0) {x : X n} (hx : x ∈ U) :
    dM (fun y => up (g y)) x + A x * up (g x) = 0 := by
  let G : X n → R n r := fun y => up (g y)
  have sG (y : X n) (hy : y ∈ U) : ContDiffAt ℝ ∞ G y := up_diff (at_smooth ho sg hy)
  have dg (y : X n) (hy : y ∈ U) := (at_smooth ho sg hy).differentiableAt (by simp)
  let β : X n → R n r := fun y => del G y + A y * G y
  have sβ (y : X n) (hy : y ∈ U) : ContDiffAt ℝ ∞ β y :=
    (del_smooth (sG y hy)).add ((at_smooth ho sA hy).mul (sG y hy))
  have oneβ (y : X n) (hy : y ∈ U) : One (β y) := fun k l =>
    Submodule.add_mem _ (del_up_one (dg y hy) k l) (mul_up_one (one y hy) (g y) k l)
  -- `dβ + A ∧ β = Fg = 0`
  have closed (y : X n) (hy : y ∈ U) : del β y + A y * β y = 0 := by
    rw [square (at_smooth ho sA hy) (sG y hy) (one y hy),
      ← F_eq ((at_smooth ho sA hy).differentiableAt (by simp)), zero y hy, zero_mul]
  -- the value of `β` at `y` for the vector `y`
  have radβ (y : X n) (hy : y ∈ U) : evM ![y] (β y) = 0 := by
    change evM ![y] (del G y + A y * up (g y)) = 0
    rw [map_add, evM_del_up (dg y hy), evM_up]; exact rad y hy
  let b (v y : X n) : B r := evM ![v] (β y)
  have db (v y : X n) (hy : y ∈ U) : DifferentiableAt ℝ (b v) y :=
    (evM ![v]).differentiableAt.comp y ((sβ y hy).differentiableAt (by simp))
  -- differentiate `∑ xᵢ bᵢ(x) = 0`
  have diff (y : X n) (hy : y ∈ U) (j : Fin n) : fderiv ℝ (b y) y (e j) = -b (e j) y := by
    have near : (fun z => val β (z, z)) =ᶠ[𝓝 y] fun _ => 0 :=
      (ho.eventually_mem hy).mono fun z hz => by
        change val β (z, z) = 0
        rw [val_eq (oneβ z hz), radβ z hz]
    have h : HasFDerivAt (fun z => val β (z, z))
        (∑ i, (y i • fderiv ℝ (b (e i)) y + (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight (b (e i) y))) y :=
      HasFDerivAt.fun_sum fun i _ =>
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt).smul
          (db (e i) y hy).hasFDerivAt
    have z := congrArg (fun T : X n →L[ℝ] B r => T (e j))
      (h.fderiv.symm.trans (near.fderiv_eq.trans (hasFDerivAt_const (0 : B r) y).fderiv))
    have lin : fderiv ℝ (b y) y (e j) = ∑ i, y i • fderiv ℝ (b (e i)) y (e j) := by
      have near' : b y =ᶠ[𝓝 y] fun z => ∑ i, y i • b (e i) z :=
        (ho.eventually_mem hy).mono fun z hz => (val_eq (oneβ z hz) y).symm
      have h' : HasFDerivAt (fun z => ∑ i, y i • b (e i) z) (∑ i, y i • fderiv ℝ (b (e i)) y) y :=
        HasFDerivAt.fun_sum fun i _ => (db (e i) y hy).hasFDerivAt.const_smul (y i)
      rw [near'.fderiv_eq, h'.fderiv]; simp
    rw [lin]
    simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Finset.sum_add_distrib,
      _root_.zero_apply] at z
    have s : ∑ i, (e j) i • b (e i) y = b (e j) y := by
      rw [Finset.sum_eq_single j (fun i _ h => by simp [e, h]) (by simp)]; simp [e]
    rw [s] at z
    exact eq_neg_of_add_eq_zero_left z
  -- the equation for `b_j` along the ray
  have ode (y : X n) (hy : y ∈ U) (j : Fin n) :
      fderiv ℝ (b (e j)) y y + b (e j) y = -(evM ![y] (A y) * b (e j) y) := by
    have h := congrArg (evM ![y, e j]) (closed y hy)
    rw [map_add, map_zero, evM_del ((sβ y hy).differentiableAt (by simp))
      ((ho.eventually_mem hy).mono fun z hz => oneβ z hz), evM_mul _ _ (one y hy) (oneβ y hy),
      radβ y hy, mul_zero, sub_zero] at h
    change fderiv ℝ (b (e j)) y y - fderiv ℝ (b y) y (e j) + _ * b (e j) y = 0 at h
    rw [diff y hy j, sub_neg_eq_add] at h
    exact eq_neg_of_add_eq_zero_left h
  have bzero (j : Fin n) : b (e j) x = 0 := by
    have cont : ContinuousOn (fun t : ℝ => -evM ![x] (A (t • x))) I₀ := fun t ht =>
      (((evM ![x]).continuous.continuousAt.comp (at_smooth ho sA (star x hx t ht)).continuousAt).comp
        (f := fun t : ℝ => t • x) (by fun_prop)).neg.continuousWithinAt
    have h := LinearFlow.unique (q := fun t => -evM ![x] (A (t • x)))
      (f := fun t => t • b (e j) (t • x)) cont (fun t ht => by
        have hy := star x hx t ht
        have h1 := (db (e j) _ hy).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
        refine ((hasDerivAt_id t).smul h1).congr_deriv ?_
        have o := ode _ hy j
        rw [← val_eq (one _ hy), val_smul, val_eq (one _ hy), map_smul] at o
        simp only [id_eq, one_smul, neg_mul, mul_smul_comm]
        change t • fderiv ℝ (b (e j)) (t • x) x + b (e j) (t • x) = _
        rw [o, smul_mul_assoc, smul_neg]) (by simp) 1 ⟨zero_le_one, le_rfl⟩
    simpa using h
  rw [del_eq ((sG x hx).differentiableAt (by simp))]
  exact one_zero (oneβ x hx) bzero

/-- ana.forms.curvature.proof. Parts (a), (b), (c) and (d). -/
theorem certificate (ho : IsOpen U) (sA : Smooth U A) (one : ∀ x ∈ U, One (A x)) :
    ((∀ σ : X n → Fin r → Λ n, (∀ k, ContDiffOn ℝ ∞ (fun x => σ x k) U) → ∀ x ∈ U, ∀ k,
        dA A (dA A σ) x k = ∑ j, F A x k j * σ x j) ∧
      ∀ s : X n → Fin r → ℝ, (∀ k, ContDiffOn ℝ ∞ (fun x => s x k) U) → ∀ v w, ∀ x ∈ U, ∀ k,
        nab A v (nab A w s) x k - nab A w (nab A v s) x k = ∑ j, ev ![v, w] (F A x k j) * s x j) ∧
    (∀ g : X n → B r, Smooth U g → (∀ x ∈ U, IsUnit (g x).det) → ∀ x ∈ U,
      F (gauge A g) x = up (g x)⁻¹ * F A x * up (g x)) ∧
    (∀ x ∈ U, dM (F A) x + A x * F A x - F A x * A x = 0) ∧
    ((∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) →
      ((∀ x ∈ U, F A x = 0) ↔ ∃ g : X n → B r, Smooth U g ∧ (∀ x ∈ U, IsUnit (g x).det) ∧
        ∀ x ∈ U, dM (fun y => up (g y)) x + A x * up (g x) = 0) ∧
      ∀ g : X n → B r, Smooth U g → (∀ x ∈ U, IsUnit (g x).det) →
        (∀ x ∈ U, dM (fun y => up (g y)) x + A x * up (g x) = 0) → ∀ x ∈ U, gauge A g x = 0 ∧
          (∀ v k l, nab A v (fun y i => g y i l) x k = 0) ∧
          LinearIndependent ℝ (fun l i => g x i l) ∧
          Submodule.span ℝ (range fun l i => g x i l) = ⊤) := by
  refine ⟨⟨fun σ sσ x hx k => partA ho sA one σ sσ hx k,
    fun s ss v w x hx k => partA' ho sA one s ss v w hx k⟩,
    fun g sg ug x hx => partB ho sA one g sg ug hx, fun x hx => partC ho sA one hx,
    fun star => ⟨⟨fun zero => ?_, ?_⟩, fun g sg ug par x hx =>
      ⟨gauge_zero g (par x hx), columns ho g sg hx (par x hx), ?_⟩⟩⟩
  · obtain ⟨g, -, sg, ug, rad⟩ := radial ho star sA one
    exact ⟨g, sg, ug, fun x hx => parallel ho star sA one zero g sg rad hx⟩
  · rintro ⟨g, sg, ug, par⟩ x hx
    exact flat ho sA one g sg ug par hx
  · have li : LinearIndependent ℝ (fun l i => g x i l) :=
      linearIndependent_col_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (ug x hx))
    exact ⟨li, li.span_eq_top_of_card_eq_finrank' (by simp)⟩

end parts

end Arche.Lessons.Spacetime.Curvature

import Arche.Lessons.Mechanics.Shared
import Arche.Lessons.Forms.Alternating
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
Eigenvalues of a real symplectic matrix. The area form is extended to a bilinear form on `ℂ²ⁿ`;
it is zero between the generalised eigenspaces of `λ` and `μ` unless `λμ = 1`.
-/

open Matrix hiding J J_transpose
open Module Polynomial

namespace Arche.Lessons.Mechanics.Eigenvalues

open Shared

variable {n : ℕ}

section General

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The space `E_λ`, the kernel of `(T - λ)^{dim V}`. -/
noncomputable def gen (T : End K V) (l : K) : Submodule K V := LinearMap.ker ((T - l • (1 : End K V)) ^ finrank K V)

lemma gen_eq (T : End K V) (l : K) : gen T l = T.maxGenEigenspace l := by
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat]
  rfl

/-- The dimension of `E_λ` is the multiplicity of `λ` as a root of the characteristic polynomial. -/
lemma dim_gen (T : End K V) (l : K) : finrank K (gen T l) = T.charpoly.rootMultiplicity l := by
  rw [gen_eq, LinearMap.finrank_maxGenEigenspace_eq]

variable {T S : End K V} {B : LinearMap.BilinForm K V}

omit [FiniteDimensional K V] in
/-- `ω((T - λ)x, y) = ω(x, (T⁻¹ - λ)y)`. -/
lemma move (hTS : T * S = 1) (inv : ∀ x y, B (T x) (T y) = B x y) (l : K) (k : ℕ) (x y : V) :
    B (((T - l • (1 : End K V)) ^ k) x) y = B x (((S - l • (1 : End K V)) ^ k) y) := by
  have one : ∀ x y, B ((T - l • (1 : End K V)) x) y = B x ((S - l • (1 : End K V)) y) := by
    intro x y
    have : B (T x) y = B x (S y) := by
      rw [← inv x (S y), ← mul_apply_eq_comp, hTS, one_apply_eq_self]
    simp [this]
  induction k generalizing x y with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_apply_eq_comp, ih, one, ← mul_apply_eq_comp, ← pow_succ']

/-- `T⁻¹ - λ` is a bijection of `E_μ` if `λμ ≠ 1`; so are its powers. -/
lemma onto (hTS : T * S = 1) {l m : K} (h : l * m ≠ 1) (k : ℕ) {y : V} (hy : y ∈ gen T m) :
    ∃ z ∈ gen T m, ((S - l • (1 : End K V)) ^ k) z = y := by
  have hST : S * T = 1 := mul_eq_one_comm.mp hTS
  have comm : Commute T S := hTS.trans hST.symm
  have comm' : Commute T (S - l • (1 : End K V)) :=
    comm.sub_right ((Commute.one_right T).smul_right l)
  have maps : ∀ z ∈ gen T m, (S - l • (1 : End K V)) z ∈ gen T m := by
    rw [gen_eq]
    exact Module.End.mapsTo_maxGenEigenspace_of_comm comm' m
  let P : gen T m →ₗ[K] gen T m := (S - l • (1 : End K V)).restrict maps
  -- the only eigenvalue of `T⁻¹` on `E_μ` is `1/μ`
  have inj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, hz⟩ hP
    have e : S z = l • z := by
      have := congrArg Subtype.val hP
      simpa [P, sub_eq_zero] using this
    have e' : z = l • T z := by
      rw [← map_smul, ← e, ← mul_apply_eq_comp, hTS, one_apply_eq_self]
    have hl : z = 0 ∨ l ≠ 0 := by
      by_cases hl : l = 0
      · left
        rw [e', hl, zero_smul]
      · exact Or.inr hl
    rcases hl with hl | hl
    · exact Subtype.ext hl
    have eT : (T - m • (1 : End K V)) z = (l⁻¹ - m) • z := by
      have : T z = l⁻¹ • z := by rw [eq_inv_smul_iff₀ hl]; exact e'.symm
      simp [this, sub_smul]
    have pw : ∀ k : ℕ, ((T - m • (1 : End K V)) ^ k) z = (l⁻¹ - m) ^ k • z := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_apply_eq_comp, eT, map_smul, ih, smul_smul, pow_succ']
    have zero : (l⁻¹ - m) ^ finrank K V • z = 0 := (pw _).symm.trans hz
    have ne : l⁻¹ - m ≠ 0 := by
      intro h0
      apply h
      rw [← sub_eq_zero.mp h0, mul_inv_cancel₀ hl]
    exact Subtype.ext ((smul_eq_zero.mp zero).resolve_left (pow_ne_zero _ ne))
  have surj : Function.Surjective P := LinearMap.injective_iff_surjective.mp inj
  induction k generalizing y with
  | zero => exact ⟨y, hy, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, e⟩ := ih hy
    obtain ⟨z, hz⟩ := surj ⟨w, hw⟩
    refine ⟨z, z.2, ?_⟩
    have hz' : (S - l • (1 : End K V)) z = w := congrArg Subtype.val hz
    rw [pow_succ, mul_apply_eq_comp, hz', e]

/-- Step 1. If `λμ ≠ 1`, then `ω(x, y) = 0` for `x ∈ E_λ` and `y ∈ E_μ`. -/
lemma orthogonal (hTS : T * S = 1) (inv : ∀ x y, B (T x) (T y) = B x y) {l m : K}
    (h : l * m ≠ 1) {x y : V} (hx : x ∈ gen T l) (hy : y ∈ gen T m) : B x y = 0 := by
  obtain ⟨z, -, rfl⟩ := onto hTS h (finrank K V) hy
  rw [← move hTS inv, show ((T - l • (1 : End K V)) ^ finrank K V) x = 0 from hx, map_zero,
    LinearMap.zero_apply]

variable [IsAlgClosed K]

/-- No `x ≠ 0` in `E_λ` is orthogonal to `E_{1/λ}`. -/
lemma detect (hTS : T * S = 1) (inv : ∀ x y, B (T x) (T y) = B x y)
    (nd : ∀ x, (∀ y, B x y = 0) → x = 0) {l : K} {x : V} (hx : x ∈ gen T l)
    (h : ∀ y ∈ gen T l⁻¹, B x y = 0) : x = 0 := by
  apply nd
  have le : ⨆ m, T.maxGenEigenspace m ≤ LinearMap.ker (B x) := by
    refine iSup_le fun m y hy => ?_
    rw [← gen_eq] at hy
    by_cases hm : l * m = 1
    · rw [eq_inv_of_mul_eq_one_right hm] at hy
      exact h y hy
    · exact orthogonal hTS inv hm hx hy
  rw [Module.End.iSup_maxGenEigenspace_eq_top] at le
  exact fun y => le Submodule.mem_top

/-- Step 2, reciprocal pairs, one inequality: `E_λ` embeds in the dual space of `E_{1/λ}`. -/
lemma dim_le (hTS : T * S = 1) (inv : ∀ x y, B (T x) (T y) = B x y)
    (nd : ∀ x, (∀ y, B x y = 0) → x = 0) (l : K) :
    finrank K (gen T l) ≤ finrank K (gen T l⁻¹) := by
  let F : gen T l →ₗ[K] Dual K (gen T l⁻¹) :=
    LinearMap.domRestrict₁₂ B (gen T l) (gen T l⁻¹)
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (detect hTS inv nd x.2 fun y hy => DFunLike.congr_fun hx ⟨y, hy⟩)
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq Subspace.dual_finrank_eq

/-- Step 2, the eigenvalues `±1`: the form is alternating and not degenerate on `E_λ`. -/
lemma dim_even (hTS : T * S = 1) (inv : ∀ x y, B (T x) (T y) = B x y)
    (nd : ∀ x, (∀ y, B x y = 0) → x = 0) (alt : ∀ x, B x x = 0) {l : K} (hl : l * l = 1) :
    Even (finrank K (gen T l)) := by
  have e : l⁻¹ = l := (eq_inv_of_mul_eq_one_left hl).symm
  refine (Forms.Alternating.alternating (LinearMap.domRestrict₁₂ B (gen T l) (gen T l))
    (fun x => alt x) ?_).2
  intro x _ hx
  refine Subtype.ext (detect hTS inv nd x.2 fun y hy => ?_)
  rw [e] at hy
  exact hx ⟨y, hy⟩ trivial

end General

/-! ### Real symplectic matrices -/

/-- The multiplicity of `λ ∈ ℂ` as a root of the characteristic polynomial of `A`. -/
noncomputable def mult (A : Matrix (Ix n) (Ix n) ℝ) (l : ℂ) : ℕ :=
  (A.charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity l

/-- The matrix `A` as a linear map of `ℂ²ⁿ`. -/
noncomputable def cx (A : Matrix (Ix n) (Ix n) ℝ) : End ℂ (Ix n → ℂ) :=
  (A.map (algebraMap ℝ ℂ)).mulVecLin

lemma mult_eq (A : Matrix (Ix n) (Ix n) ℝ) (l : ℂ) : mult A l = finrank ℂ (gen (cx A) l) := by
  rw [dim_gen, cx, charpoly_mulVecLin, charpoly_map, mult]

/-- The area form as a bilinear form on `ℂ²ⁿ`. -/
noncomputable def form (n : ℕ) : LinearMap.BilinForm ℂ (Ix n → ℂ) := (J n ℂ).toBilin'

lemma form_apply (x y : Ix n → ℂ) : form n x y = omega x y := by
  rw [form, Matrix.toBilin'_apply', omega]

/-- The form on `ℂ²ⁿ` is not degenerate. -/
lemma form_nondeg (x : Ix n → ℂ) (h : ∀ y, form n x y = 0) : x = 0 := by
  funext i
  rcases i with j | j
  · have := h (Pi.single (.inr j) 1)
    rw [form_apply, omega_eq] at this
    simpa [Pi.single_apply] using this
  · have := h (Pi.single (.inl j) 1)
    rw [form_apply, omega_eq] at this
    simpa [Pi.single_apply] using this

lemma form_inv {A : Matrix (Ix n) (Ix n) ℝ} (h : Symplectic A) (x y : Ix n → ℂ) :
    form n (cx A x) (cx A y) = form n x y := by
  rw [form_apply, form_apply]
  have hJ : (J n ℝ).map (algebraMap ℝ ℂ) = J n ℂ := by
    simp [J, fromBlocks_map, Matrix.map_neg]
  have : Symplectic (A.map (algebraMap ℝ ℂ)) := by
    rw [symplectic_iff, ← hJ, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
      symplectic_iff.mp h]
  exact this x y

/-- `det A ≠ 0`, so `A` has an inverse. -/
lemma exists_inverse {A : Matrix (Ix n) (Ix n) ℝ} (h : Symplectic A) :
    ∃ S : End ℂ (Ix n → ℂ), cx A * S = 1 := by
  have u : IsUnit A.det := IsUnit.of_mul_eq_one _ h.det_mul_det
  refine ⟨(A⁻¹.map (algebraMap ℝ ℂ)).mulVecLin, ?_⟩
  rw [cx, Module.End.mul_eq_comp, ← mulVecLin_mul, ← Matrix.map_mul, mul_nonsing_inv _ u]
  simp [Matrix.map_one, Module.End.one_eq_id]

lemma mult_inv {A : Matrix (Ix n) (Ix n) ℝ} (h : Symplectic A) (l : ℂ) :
    mult A l = mult A l⁻¹ := by
  obtain ⟨S, hS⟩ := exists_inverse h
  rw [mult_eq, mult_eq]
  refine le_antisymm (dim_le hS (form_inv h) form_nondeg l) ?_
  have := dim_le hS (form_inv h) form_nondeg l⁻¹
  rwa [inv_inv] at this

/-- The characteristic polynomial is real, so conjugate numbers have the same multiplicity. -/
lemma mult_conj (A : Matrix (Ix n) (Ix n) ℝ) (l : ℂ) :
    mult A l = mult A (starRingEnd ℂ l) := by
  rw [mult, eq_rootMultiplicity_map (starRingEnd ℂ).injective, Polynomial.map_map, mult]
  congr 2

lemma mult_even {A : Matrix (Ix n) (Ix n) ℝ} (h : Symplectic A) {l : ℂ} (hl : l * l = 1) :
    Even (mult A l) := by
  obtain ⟨S, hS⟩ := exists_inverse h
  rw [mult_eq]
  exact dim_even hS (form_inv h) form_nondeg
    (fun x => (form_apply x x).trans (omega_self x)) hl

/-- Step 3. If the powers are bounded, every eigenvalue has absolute value at most one. -/
lemma le_one {A : Matrix (Ix n) (Ix n) ℝ} {C : ℝ} (bd : ∀ (k : ℕ) i j, |(A ^ k) i j| ≤ C)
    {l : ℂ} (hl : mult A l ≠ 0) : ‖l‖ ≤ 1 := by
  have root : (cx A).charpoly.IsRoot l := by
    rw [cx, charpoly_mulVecLin, charpoly_map]
    exact (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hl)).2
  obtain ⟨x, hx⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr root).exists_hasEigenvector
  have pw : ∀ k : ℕ, ((A ^ k).map (algebraMap ℝ ℂ)) *ᵥ x = l ^ k • x := by
    intro k
    have e := hx.pow_apply k
    rw [← e, cx, Matrix.map_pow, ← mulVecLin_apply]
    congr 1
    induction k with
    | zero => simp [Module.End.one_eq_id]
    | succ k ih => rw [pow_succ, pow_succ, mulVecLin_mul, Module.End.mul_eq_comp, ih (hx.pow_apply k)]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx.2
  have bound : ∀ k : ℕ, ‖l‖ ^ k * ‖x i‖ ≤ ∑ j, C * ‖x j‖ := by
    intro k
    have e := congrFun (pw k) i
    rw [Pi.smul_apply, smul_eq_mul] at e
    rw [← norm_pow, ← norm_mul, ← e]
    refine (norm_sum_le Finset.univ
      (fun j => (A ^ k).map (algebraMap ℝ ℂ) i j * x j)).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa using bd k i j
  by_contra! big
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt big).eventually_gt_atTop
    ((∑ j, C * ‖x j‖) / ‖x i‖)).exists
  exact absurd (bound k) (not_le.mpr ((div_lt_iff₀ (norm_pos_iff.mpr hi)).mp hk))

/-- geo.mechanics.eigenvalues.proof. Reciprocal and conjugate numbers have the same
multiplicity, the multiplicities of `1` and `-1` are even, and if the powers are bounded,
all eigenvalues have absolute value one. -/
theorem eigenvalues {A : Matrix (Ix n) (Ix n) ℝ} (h : Symplectic A) :
    (∀ l : ℂ, l ≠ 0 → mult A l = mult A (1 / l) ∧ mult A l = mult A (starRingEnd ℂ l)) ∧
    Even (mult A 1) ∧ Even (mult A (-1)) ∧
    ((∃ C : ℝ, ∀ (k : ℕ) i j, |(A ^ k) i j| ≤ C) →
      ∀ l : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot l → ‖l‖ = 1) := by
  refine ⟨fun l _ => ⟨by rw [one_div]; exact mult_inv h l, mult_conj A l⟩, mult_even h (by simp),
    mult_even h (by simp), ?_⟩
  rintro ⟨C, bd⟩ l root
  have ne : A.charpoly.map (algebraMap ℝ ℂ) ≠ 0 := (A.charpoly_monic.map _).ne_zero
  have pos : mult A l ≠ 0 := (rootMultiplicity_pos ne |>.mpr root).ne'
  have one := le_one bd pos
  have inv := le_one bd (l := l⁻¹) (by rwa [← mult_inv h])
  -- no eigenvalue is zero
  have hl : l ≠ 0 := by
    rintro rfl
    have e : A.det = 0 := by
      have h0 : (A.charpoly.map (algebraMap ℝ ℂ)).eval 0 = 0 := root
      rw [eval_map_algebraMap, ← map_zero (algebraMap ℝ ℂ), aeval_algebraMap_apply] at h0
      have h1 : A.charpoly.coeff 0 = 0 := by
        simpa [coeff_zero_eq_eval_zero, coe_aeval_eq_eval] using h0
      rw [det_eq_sign_charpoly_coeff, h1, mul_zero]
    have := h.det_mul_det
    rw [e] at this
    norm_num at this
  rw [norm_inv] at inv
  exact le_antisymm one ((inv_le_one₀ (norm_pos_iff.mpr hl)).mp inv)

end Arche.Lessons.Mechanics.Eigenvalues

import Mathlib
import Arche.Lessons.Haar.Shared

/-! The group SU(2), its diagonal elements and its representations on homogeneous polynomials
in two variables, for top.haar.su-two and x.top.haar.clebsch-gordan. -/

noncomputable section
namespace Arche.Lessons.Haar.SuTwoModel
open Matrix Orthogonality Module
open scoped ComplexConjugate Real

/-! ### The group -/

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev G := specialUnitaryGroup (Fin 2) ℂ

instance : MetricSpace G :=
  inferInstanceAs (MetricSpace {A : Fin 2 → Fin 2 → ℂ // A ∈ (specialUnitaryGroup (Fin 2) ℂ : Set M)})

instance : IsTopologicalGroup G where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact (continuous_subtypeVal.comp continuous_fst).matrix_mul
      (continuous_subtypeVal.comp continuous_snd)
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_subtypeVal.matrix_conjTranspose

instance : CompactSpace G :=
  isCompact_iff_compactSpace.mp (isCompact_specialUnitaryGroup (n := Fin 2) (𝕜 := ℂ))

instance : MeasurableSpace G := borel G
instance : BorelSpace G := ⟨rfl⟩

/-- The matrix with the first column `(a, b)`. -/
def mat (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) : G :=
  ⟨!![a, -conj b; b, conj a], by
    have hc : a * conj a + b * conj b = 1 := by
      rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast h
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose] <;>
        first | linear_combination hc | ring
    · rw [det_fin_two_of]; linear_combination hc⟩

lemma entries (g : G) : g.1 1 1 = conj (g.1 0 0) ∧ g.1 0 1 = -conj (g.1 1 0) ∧
    Complex.normSq (g.1 0 0) + Complex.normSq (g.1 1 0) = 1 := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.mp g.2
  have e : star g.1 = adjugate g.1 := by
    calc star g.1 = star g.1 * (g.1 * adjugate g.1) := by rw [mul_adjugate, hd, one_smul, mul_one]
      _ = adjugate g.1 := by rw [← mul_assoc, mem_unitaryGroup_iff'.mp hu, one_mul]
  rw [adjugate_fin_two] at e
  have e00 := congrFun (congrFun e 0) 0
  have e01 := congrFun (congrFun e 0) 1
  simp at e00 e01
  have h01 : g.1 0 1 = -conj (g.1 1 0) := by rw [e01, neg_neg]
  refine ⟨e00.symm, h01, ?_⟩
  rw [det_fin_two, h01, ← e00] at hd
  have : ((Complex.normSq (g.1 0 0) + Complex.normSq (g.1 1 0) : ℝ) : ℂ) = 1 := by
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj]; linear_combination hd
  exact_mod_cast this

/-- Every element of the group is the matrix of its first column. -/
lemma mat_eta (g : G) : mat (g.1 0 0) (g.1 1 0) (entries g).2.2 = g := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, (entries g).1, (entries g).2.1]

lemma mat_congr {a b a' b' : ℂ} {h h'} (ha : a = a') (hb : b = b') : mat a b h = mat a' b' h' := by
  subst ha hb; rfl

/-- The diagonal matrix with the entries `e^{±iθ}`. -/
def diag (t : ℝ) : G := mat (Complex.exp (t*Complex.I)) 0 (by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; simp)

lemma diag_val (t : ℝ) : (diag t).1 = !![Complex.exp (t*Complex.I), 0; 0, Complex.exp (-t*Complex.I)] := by
  have : conj (Complex.exp (t*Complex.I)) = Complex.exp (-t*Complex.I) := by
    rw [← Complex.exp_conj]; simp
  simp [diag, mat, this]

lemma diag_cont : Continuous diag := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The angle of a matrix: its cosine is half of the trace. -/
def angle (g : G) : ℝ := Real.arccos (g.1 0 0).re

lemma re_bound (g : G) : -1 ≤ (g.1 0 0).re ∧ (g.1 0 0).re ≤ 1 := by
  have h := (entries g).2.2
  have : (g.1 0 0).re^2 ≤ 1 := by
    rw [Complex.normSq_apply] at h
    nlinarith [mul_self_nonneg (g.1 0 0).im, Complex.normSq_nonneg (g.1 1 0)]
  exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp this)

/-- top.haar.su-two.proof, step 1. A unit eigenvector and the vector perpendicular to it
conjugate `g` to the diagonal matrix with its angle. -/
theorem conjugate (g : G) : ∃ u : G, u⁻¹ * g * u = diag (angle g) := by
  set t := angle g
  obtain ⟨e11, e01, en⟩ := entries g
  let l := Complex.exp (t*Complex.I)
  have ll : l * conj l = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; simp
  have half : l + conj l = g.1 0 0 + conj (g.1 0 0) := by
    rw [Complex.add_conj, Complex.add_conj, Complex.exp_ofReal_mul_I_re]
    congr 3
    exact Real.cos_arccos (re_bound g).1 (re_bound g).2
  have en' : g.1 0 0 * conj (g.1 0 0) + g.1 1 0 * conj (g.1 1 0) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast en
  have det0 : (g.1 - l • (1:M)).det = 0 := by
    rw [det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, e11, e01, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne, mul_zero, sub_zero]
    linear_combination en' - ll + l * half
  obtain ⟨v, nz, hv⟩ := exists_mulVec_eq_zero_iff.mpr det0
  let s := Complex.normSq (v 0) + Complex.normSq (v 1)
  have hs : 0 < s := by
    by_contra h
    rw [not_lt] at h
    change Complex.normSq (v 0) + Complex.normSq (v 1) ≤ 0 at h
    have h0 := Complex.normSq_nonneg (v 0)
    have h1 := Complex.normSq_nonneg (v 1)
    apply nz
    ext i
    fin_cases i
    · exact Complex.normSq_eq_zero.mp (le_antisymm (by change Complex.normSq (v 0) ≤ 0; linarith) h0)
    · exact Complex.normSq_eq_zero.mp (le_antisymm (by change Complex.normSq (v 1) ≤ 0; linarith) h1)
  have rs : √s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  let u := mat (v 0 / √s) (v 1 / √s) (by
    rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_ofReal, ← add_div,
      Real.mul_self_sqrt hs.le, div_self hs.ne'])
  have r0 := congrFun hv 0
  have r1 := congrFun hv 1
  simp [mulVec, dotProduct, Fin.sum_univ_two, e11, e01] at r0 r1
  have q0 := congrArg conj r0
  have q1 := congrArg conj r1
  simp at q0 q1
  refine ⟨u, ?_⟩
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Subtype.ext
  have hc : conj (Complex.exp (t*Complex.I)) = conj l := rfl
  have rc : (√s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rs
  change g.1 * !![_, _; _, _] = !![_, _; _, _] * !![_, _; _, _]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, e11, e01, hc] <;> field_simp
  · linear_combination r0
  · linear_combination -q1
  · linear_combination r1
  · linear_combination q0

/-- Two functions that are constant on conjugacy classes agree if they agree on the
diagonal matrices. -/
lemma classes {E : Type*} {f h : G → E} (hf : ∀ u g : G, f (u * g * u⁻¹) = f g)
    (hh : ∀ u g : G, h (u * g * u⁻¹) = h g)
    (e : ∀ t ∈ Set.Icc 0 π, f (diag t) = h (diag t)) : f = h := by
  funext g
  obtain ⟨u, hu⟩ := conjugate g
  have k (F : G → E) (hF : ∀ u g : G, F (u * g * u⁻¹) = F g) : F g = F (diag (angle g)) := by
    rw [← hu]; simpa using (hF u⁻¹ g).symm
  rw [k f hf, k h hh]
  exact e _ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

lemma char_class (X : Obj G) (u g : G) : X.char (u * g * u⁻¹) = X.char g := by
  unfold Obj.char
  rw [map_mul, LinearMap.trace_mul_comm, ← map_mul, inv_mul_cancel_left]

end Arche.Lessons.Haar.SuTwoModel

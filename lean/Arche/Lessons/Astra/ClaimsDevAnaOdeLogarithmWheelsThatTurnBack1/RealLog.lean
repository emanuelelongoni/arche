import Mathlib
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.RealLog
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

lemma half (B : M) : exp B = (exp ((1/2:ℝ) • B))^2 := by
  rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

lemma scalar_of_root (R : M) (r : ℝ) (hr : 0 < r)
    (h : (R^2 + r • (1:M)).det = 0) : R^2 = (-r) • (1:M) := by
  have e : (R^2 + r • (1:M)).det = (R.det-r)^2+r*(R 0 0+R 1 1)^2 := by
    simp [det_fin_two,sq,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [e] at h
  have hd : R.det = r := by
    nlinarith [sq_nonneg (R.det-r),mul_nonneg hr.le (sq_nonneg (R 0 0+R 1 1))]
  have ht : R 0 0+R 1 1 = 0 := by
    rw [hd,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at h
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hr.ne')
  rw [← hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq,Matrix.mul_apply,Fin.sum_univ_two,det_fin_two] <;>
    rw [show R 1 1 = -R 0 0 by linarith] <;> ring

theorem noRoots :
    (¬ ∃ R : M, R^2 = !![-1,0;0,-2]) ∧ (¬ ∃ R : M, R^2 = !![-1,1;0,-1]) := by
  constructor <;> rintro ⟨R,h⟩ <;>
    have e := scalar_of_root R 1 one_pos (by rw [h]; norm_num [det_fin_two]) <;> rw [h] at e
  · have := congrFun (congrFun e 1) 1
    norm_num at this
  · have := congrFun (congrFun e 0) 1
    norm_num at this


def embedC (J : M) (h : J*J = -1) : ℂ →+* M where
  toFun z := z.re • (1:M) + z.im • J
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp; module
  map_mul' := by
    intro z w
    simp only [Complex.mul_re,Complex.mul_im,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one,h]
    module

lemma rot (a b : ℝ) (J : M) (h : J*J = -1) (nz : a ≠ 0 ∨ b ≠ 0) :
    ∃ B : M, exp B = a • (1:M) + b • J := by
  let z : ℂ := ⟨a,b⟩
  have ne : z ≠ 0 := by
    intro e
    exact nz.elim (fun f => f (congrArg Complex.re e)) (fun f => f (congrArg Complex.im e))
  have con : Continuous (embedC J h) := by
    change Continuous (fun z : ℂ => z.re • (1:M) + z.im • J)
    fun_prop
  refine ⟨embedC J h (Complex.log z),?_⟩
  erw [← NormedSpace.map_exp _ con,← Complex.exp_eq_exp_ℂ,Complex.exp_log ne]
  rfl

def splitMap (J : M) (h : J*J = 1) : ℝ × ℝ →+* M where
  toFun z := ((z.1+z.2)/2) • (1:M) + ((z.1-z.2)/2) • J
  map_zero' := by simp
  map_one' := by norm_num
  map_add' := by intros; simp; module
  map_mul' := by
    intro z w
    simp only [Prod.fst_mul,Prod.snd_mul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one,h]
    module

lemma splitLog (a b : ℝ) (J : M) (h : J*J = 1) (p : 0 < a+b) (q : 0 < a-b) :
    ∃ B : M, exp B = a • (1:M) + b • J := by
  let z := (Real.log (a+b),Real.log (a-b))
  have con : Continuous (splitMap J h) := by
    change Continuous (fun z : ℝ × ℝ => ((z.1+z.2)/2) • (1:M) + ((z.1-z.2)/2) • J)
    fun_prop
  refine ⟨splitMap J h z,?_⟩
  erw [← NormedSpace.map_exp _ con]
  change (((exp z).1 + (exp z).2)/2) • (1:M) + (((exp z).1-(exp z).2)/2) • J = _
  rw [Prod.fst_exp,Prod.snd_exp,← Real.exp_eq_exp_ℝ]
  dsimp [z]
  rw [Real.exp_log p,Real.exp_log q]
  module

lemma jordan (a : ℝ) (N : M) (h : N*N = 0) (ha : 0 < a) :
    ∃ B : M, exp B = a • (1:M) + N := by
  let L := a⁻¹ • N
  have sqL : L^2 = 0 := by simp [L,sq,h]
  have eL : exp L = 1+L := by
    simp only [exp_eq_tsum ℝ]
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro i hi
      have ge : 2 ≤ i := by simp at hi; omega
      rw [pow_eq_zero_of_le ge sqL,smul_zero]
  let S := algebraMap ℝ M (Real.log a)
  have eS : exp S = a • (1:M) := by
    unfold S
    erw [← algebraMap_exp_comm,← Real.exp_eq_exp_ℝ,Real.exp_log ha,Algebra.algebraMap_eq_smul_one]
  refine ⟨S+L,?_⟩
  rw [Matrix.exp_add_of_commute S L (Algebra.commutes (Real.log a) L),eL,eS,mul_add,mul_one,
    smul_mul_assoc,one_mul,show L = a⁻¹ • N from rfl,smul_inv_smul₀ ha.ne']

lemma delta (A : M) (a : ℝ) (ha : a = (A 0 0 + A 1 1)/2) :
    (A-a • (1:M))*(A-a • (1:M)) = (a^2-A.det) • (1:M) := by
  subst a
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,det_fin_two] <;> ring

def noNeg (A : M) := ∀ r : ℝ, 0 < r → (A + r • (1:M)).det ≠ 0

lemma positive (A : M) (det : 0 < A.det) (no : noNeg A) :
    ∃ B : M, exp B = A := by
  let a := (A 0 0 + A 1 1)/2
  let N := A - a • (1:M)
  let d := a^2 - A.det
  have sqN : N*N = d • (1:M) := delta A a rfl
  have add : a • (1:M) + N = A := add_sub_cancel _ _
  have normalize (b : ℝ) (hb : b ≠ 0) : a • (1:M) + b • (b⁻¹ • N) = A := by
    rw [smul_inv_smul₀ hb,add]
  have root (b : ℝ) (hb : b^2 = d) : 0 < a-b := by
    by_contra! h
    have ne : a ≠ b := by unfold d at hb; intro e; rw [e] at hb; linarith
    apply no (b-a) (sub_pos.mpr (lt_of_le_of_ne (by linarith) ne))
    unfold d a at hb
    simp [det_fin_two] at hb
    simp [det_fin_two,a]
    linarith
  rcases lt_trichotomy d 0 with neg|zero|pos
  · let b := Real.sqrt (-d)
    have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have e : b^2 = -d := Real.sq_sqrt (by linarith)
    have h : (b⁻¹ • N)*(b⁻¹ • N) = -1 := by
      rw [smul_mul_assoc,mul_smul_comm,sqN,← smul_assoc,← smul_assoc]
      simp only [smul_eq_mul,← sq,inv_pow,e,inv_neg,neg_mul,inv_mul_cancel₀ neg.ne,
        neg_smul,one_smul]
    exact (normalize b hb.ne') ▸ rot a b _ h (.inr hb.ne')
  · rw [zero,zero_smul] at sqN
    have ha := root 0 (by rw [zero]; norm_num)
    exact add ▸ jordan a N sqN (by linarith)
  · let b := Real.sqrt d
    have hb : 0 < b := Real.sqrt_pos.mpr pos
    have e : b^2 = d := Real.sq_sqrt pos.le
    have h : (b⁻¹ • N)*(b⁻¹ • N) = 1 := by
      rw [smul_mul_assoc,mul_smul_comm,sqN,← smul_assoc,← smul_assoc]
      simp only [smul_eq_mul,← sq,inv_pow,e,inv_mul_cancel₀ pos.ne',one_smul]
    have q := root b e
    exact (normalize b hb.ne') ▸ splitLog a b _ h (by linarith) q

theorem criterion (A : M) : (∃ B : M, exp B = A) ↔
    0 < A.det ∧ (noNeg A ∨ ∃ r : ℝ, 0 < r ∧ A = (-r) • (1:M)) := by
  constructor
  · rintro ⟨B,rfl⟩
    constructor
    · have h := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp ((1/2:ℝ) • B))
      rw [half,det_pow]
      exact sq_pos_of_ne_zero h.ne_zero
    by_cases h : noNeg (exp B)
    · exact .inl h
    unfold noNeg at h
    push Not at h
    obtain ⟨r,hr,h⟩ := h
    rw [half] at h ⊢
    exact .inr ⟨r,hr,scalar_of_root _ _ hr h⟩
  · rintro ⟨det,h|⟨r,hr,rfl⟩⟩
    · exact positive A det h
    · let J : M := !![0,-1;1,0]
      have h : J*J = -1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [J,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
      simpa using rot (-r) 0 J h (.inl (by linarith))

end Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.RealLog

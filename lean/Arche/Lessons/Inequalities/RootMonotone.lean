import Mathlib
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
namespace Arche.Lessons.Inequalities.RootMonotone
variable {n : Type} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

private lemma vanish {T : Matrix n n ℂ} (ht : T.PosSemidef) {v : n → ℂ}
    (h : star v ⬝ᵥ T *ᵥ v = 0) : T *ᵥ v = 0 := by
  let R := CFC.sqrt T
  have hr : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)
  have sq : R*R = T := CFC.sqrt_mul_sqrt_self T ht.nonneg
  have z : R *ᵥ v = 0 := by
    apply dotProduct_star_self_eq_zero.mp
    rw [star_mulVec,hr.isHermitian.eq,← dotProduct_mulVec,mulVec_mulVec,sq,h]
  rw [← sq,← mulVec_mulVec,z,mulVec_zero]

/-- lin.inequalities.root-monotone.proof -/
theorem roots {A B : Matrix n n ℂ} (ha : 0 ≤ A) (hab : A ≤ B) :
    CFC.sqrt A ≤ CFC.sqrt B := by
  let S := CFC.sqrt A
  let T := CFC.sqrt B
  have hs : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have ht : T.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hd := ht.isHermitian.sub hs.isHermitian
  apply hd.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let v : n → ℂ := hd.eigenvectorBasis i
  let r := hd.eigenvalues i
  have ev : (T-S) *ᵥ v = (r : ℂ) • v := by
    rw [Complex.coe_smul]
    exact hd.mulVec_eigenvectorBasis i
  have factor : B-A = T*(T-S)+(T-S)*S := by
    have t : T*T = B := CFC.sqrt_mul_sqrt_self B (ha.trans hab)
    have s : S*S = A := CFC.sqrt_mul_sqrt_self A ha
    rw [mul_sub, sub_mul, t, s]
    abel
  have step : star v ⬝ᵥ (B-A) *ᵥ v =
      (r : ℂ) * (star v ⬝ᵥ T *ᵥ v + star v ⬝ᵥ S *ᵥ v) := by
    have adj : star v ᵥ* (T-S) = star ((T-S) *ᵥ v) := by rw [star_mulVec, hd.eq]
    rw [factor, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add,
      dotProduct_mulVec (star v) (T-S), adj, ev, mulVec_smul, dotProduct_smul,
      star_smul, smul_dotProduct]
    simp [mul_add]
  have pos := (le_iff.mp hab).dotProduct_mulVec_nonneg v
  rw [step] at pos
  have p := ht.dotProduct_mulVec_nonneg v
  have q := hs.dotProduct_mulVec_nonneg v
  by_cases h : star v ⬝ᵥ T *ᵥ v + star v ⬝ᵥ S *ᵥ v = 0
  · obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg p q).mp h
    rw [sub_mulVec, vanish ht a, vanish hs b,
      sub_zero] at ev
    have nv : v ≠ 0 := fun e => (hd.eigenvectorBasis.orthonormal.ne_zero i) (by ext j; exact congrFun e j)
    have z := (smul_eq_zero.mp ev.symm).resolve_right nv
    exact le_of_eq (Complex.ofReal_eq_zero.mp z).symm
  · have hp := lt_of_le_of_ne (add_nonneg p q) (Ne.symm h)
    have hr := pos.1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hr
    exact nonneg_of_mul_nonneg_left hr hp.1
end Arche.Lessons.Inequalities.RootMonotone

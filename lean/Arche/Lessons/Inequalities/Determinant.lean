import Mathlib
import Arche.Lessons.Inequalities.SchurHorn

noncomputable section
namespace Arche.Lessons.Inequalities.Determinant
open Matrix SchurHorn Majorisation Finset ComplexConjugate
open scoped ComplexOrder
variable {n : ℕ} {A : C n}

lemma reciprocal : StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => x⁻¹) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy ne a b ha hb ab
  change 0 < x at hx
  change 0 < y at hy
  simp only [smul_eq_mul]
  have pos : 0 < a*x + b*y := by positivity
  rw [inv_lt_iff_one_lt_mul₀ pos]
  field_simp
  have sq := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
  nlinarith only [sq,show (a+b)^2 * (x*y) = x*y by rw [ab];ring]

lemma invTrace (U : unitaryGroup (Fin n) ℂ) (l : V n) (hp : ∀ i, 0 < l i)
    (e : A = U.val * diagonal (Complex.ofReal ∘ l) * U.valᴴ) :
    (A⁻¹).trace = ∑ i, (((l i)⁻¹ : ℝ) : ℂ) := by
  let D := diagonal (Complex.ofReal ∘ l)
  let F := diagonal (fun i => (((l i)⁻¹ : ℝ) : ℂ))
  have u : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  have v : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
  have df : D * F = 1 := by
    unfold D F
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin n) (α := ℂ) using 2
    funext i
    simp [(hp i).ne']
  have hi : A⁻¹ = U.val * F * U.valᴴ := by
    apply inv_eq_right_inv
    rw [e]
    change U.val * D * U.valᴴ * (U.val * F * U.valᴴ) = _
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val,u,Matrix.one_mul,
      ← Matrix.mul_assoc D F,df,v]
  rw [hi,trace_mul_comm,← Matrix.mul_assoc,u,Matrix.one_mul]
  simp [F]

lemma compare (ha : A.PosDef) (f : ℝ → ℝ) (hf : StrictConvexOn ℝ (Set.Ioi 0) f) :
    ∑ i, f (diagR A i) ≤ ∑ j, f (ha.isHermitian.eigenvalues j) ∧
    (∑ i, f (diagR A i) = ∑ j, f (ha.isHermitian.eigenvalues j) →
      A = diagonal (Complex.ofReal ∘ diagR A)) := by
  let h := ha.isHermitian
  let U := h.eigenvectorUnitary
  let D := wt U.val
  let l := h.eigenvalues
  obtain ⟨nn,row,col⟩ := mem_doublyStochastic_iff_sum.mp (SchurHorn.weights U)
  have avg (i) : ∑ j, D i j • l j = diagR A i := congrFun (diagonalEq h) i
  have pos (j) (_ : j ∈ univ) : l j ∈ Set.Ioi (0:ℝ) := ha.eigenvalues_pos j
  have le (i) (_ : i ∈ univ) : f (diagR A i) ≤ ∑ j, D i j • f (l j) := by
    rw [← avg]
    exact hf.convexOn.map_sum_le (fun j _ => nn i j) (row i) pos
  have total : ∑ i, ∑ j, D i j • f (l j) = ∑ j, f (l j) := by
    rw [sum_comm]
    simp only [← sum_smul,show ∀ j, ∑ i, D i j = 1 from col,one_smul]
  refine ⟨(sum_le_sum le).trans_eq total,fun eq => ?_⟩
  have rows := (sum_eq_sum_iff_of_le le).mp (eq.trans total.symm)
  have support (i j) (nz : D i j ≠ 0) : l j = diagR A i := by
    have r := rows i (mem_univ _)
    rw [← avg] at r
    have same := (hf.map_sum_eq_iff_of_nonneg (fun k _ => nn i k) (row i) pos).mp r
    rw [← avg]
    calc
      _ = ∑ k, D i k • l j := by rw [← sum_smul]; simpa [D] using
          (congrArg (fun c : ℝ => c • l j) (row i)).symm
      _ = _ := by
        apply sum_congr rfl
        intro k hk
        by_cases z : D i k = 0
        · simp [z]
        rw [same (mem_univ j) nz hk z]
  ext i k
  have ortho : ∑ j, U.val i j * conj (U.val k j) = (1 : C n) i k := by
    simpa [Matrix.mul_apply,star_eq_conjTranspose] using
      congrArg (fun B : C n => B i k) (Unitary.coe_mul_star_self U)
  rw [entries h]
  calc
    _ = (diagR A i : ℂ) * ∑ j, U.val i j * conj (U.val k j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      change U.val i j * (l j : ℂ) * conj (U.val k j) = _
      by_cases z : U.val i j = 0
      · simp [z]
      rw [support i j (by simpa [D,wt] using z)]
      ring
    _ = _ := by rw [ortho]; by_cases e : i = k <;> simp [Matrix.one_apply,e]

/-- x.lin.inequalities.determinant.solution. Each equality separately forces diagonality. -/
theorem bounds (ha : A.PosDef) :
    A.det ≤ ∏ i, A i i ∧ (∑ i, (A i i)⁻¹) ≤ (A⁻¹).trace ∧
    (A.det = ∏ i, A i i ↔ A = diagonal A.diag) ∧
    ((∑ i, (A i i)⁻¹) = (A⁻¹).trace ↔ A = diagonal A.diag) := by
  let h := ha.isHermitian
  let l := h.eigenvalues
  let d := diagR A
  have dp (i) : 0 < d i := (Complex.pos_iff.mp (ha.diag_pos (i := i))).1
  have lp (i) : 0 < l i := ha.eigenvalues_pos i
  have dc (i) : A i i = (d i : ℂ) := (h.coe_re_apply_self i).symm
  have diagEq : A.diag = Complex.ofReal ∘ d := funext dc
  have logtest := compare ha (-Real.log) strictConcaveOn_log_Ioi.neg
  have invtest := compare ha _ reciprocal
  have logs : Real.log (∏ i, l i) ≤ Real.log (∏ i, d i) := by
    rw [Real.log_prod (fun i _ => (lp i).ne'),Real.log_prod (fun i _ => (dp i).ne')]
    simpa [Pi.neg_apply] using logtest.1
  have detle := (Real.log_le_log_iff (prod_pos (fun i _ => lp i))
    (prod_pos (fun i _ => dp i))).mp logs
  have det : A.det = ((∏ i, l i : ℝ) : ℂ) := by
    rw [h.det_eq_prod_eigenvalues,Complex.ofReal_prod]; rfl
  have tr : (A⁻¹).trace = ((∑ i, (l i)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact invTrace h.eigenvectorUnitary l lp h.spectral_theorem
  have prod : ∏ i, A i i = ((∏ i, d i : ℝ) : ℂ) := by simp_rw [dc,Complex.ofReal_prod]
  have sum : ∑ i, (A i i)⁻¹ = ((∑ i, (d i)⁻¹ : ℝ) : ℂ) := by
    simp_rw [dc,Complex.ofReal_sum,Complex.ofReal_inv]
  refine ⟨by rw [det,prod]; exact Complex.real_le_real.mpr detle,
    by rw [sum,tr]; exact Complex.real_le_real.mpr invtest.1,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro e
    rw [det,prod,Complex.ofReal_inj] at e
    have same := congrArg Real.log e
    rw [Real.log_prod (fun i _ => (lp i).ne'),Real.log_prod (fun i _ => (dp i).ne')] at same
    rw [diagEq]
    apply logtest.2
    simpa using same.symm
  · intro e
    rw [diagEq] at e
    rw [prod,congrArg Matrix.det e,det_diagonal,Complex.ofReal_prod]
    rfl
  · intro e
    rw [sum,tr,Complex.ofReal_inj] at e
    rw [diagEq]
    exact invtest.2 e
  · intro e
    rw [diagEq] at e
    rw [sum,Complex.ofReal_sum]
    exact (invTrace (1 : unitaryGroup (Fin n) ℂ) d dp (by simpa using e)).symm

end Arche.Lessons.Inequalities.Determinant

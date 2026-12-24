import Mathlib
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
namespace Arche.Lessons.Inequalities.HoffmanWielandt
-- Auxiliary spectral construction adapted from Arche.Lessons.Spectral.Commuting.
open Module Module.End LinearMap Polynomial ComplexConjugate
open scoped InnerProductSpace ComplexOrder

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [FiniteDimensional K E]

variable {ι : Type*}

private theorem commuting {W : Type*} [NormedAddCommGroup W] [InnerProductSpace K W]
    [FiniteDimensional K W] (F : ι → End K W) (hs : ∀ i, (F i).IsSymmetric)
    (hc : ∀ i j, Commute (F i) (F j)) :
    ∃ b : OrthonormalBasis (Fin (finrank K W)) K W,
      ∀ j i, ∃ a : K, F i (b j) = a • b j := by
  classical
  have inv (t : ι) (a : K) (i : ι) (x : W) (hx : x ∈ eigenspace (F t) a) :
      F i x ∈ eigenspace (F t) a := by
    rw [mem_eigenspace_iff] at *
    rw [← mul_apply_eq_comp, (hc t i).eq, mul_apply_eq_comp, hx, map_smul]
  by_cases h : ∀ t, ∃ a : K, ∀ x, F t x = a • x
  · refine ⟨stdOrthonormalBasis K W, fun j i => ?_⟩
    obtain ⟨a, ha⟩ := h i
    exact ⟨a, ha _⟩
  push Not at h
  obtain ⟨t, ht⟩ := h
  let V := fun a : Eigenvalues (F t) => eigenspace (F t) (a : K)
  have small (a) : finrank K (V a) < finrank K W := by
    apply Submodule.finrank_lt
    intro he
    obtain ⟨x, hx⟩ := ht a
    exact hx (mem_eigenspace_iff.mp (show x ∈ V a by rw [he]; trivial))
  let G := fun a i => (F i).restrict (inv t (a : Eigenvalues (F t)) i)
  have sym (a i) : (G a i).IsSymmetric := (hs i).restrict_invariant _
  have com (a i j) : Commute (G a i) (G a j) := by
    ext x
    exact DFunLike.congr_fun (hc i j).eq (x : W)
  choose b hb using fun a => commuting (G a) (sym a) (com a)
  let c := (hs t).direct_sum_isInternal.collectedOrthonormalBasis
    (α := fun a => Fin (finrank K (V a))) (hs t).orthogonalFamily_eigenspaces' b
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis c.toBasis).symm
  refine ⟨c.reindex e, fun j i => ?_⟩
  rw [OrthonormalBasis.reindex_apply]
  obtain ⟨a,k⟩ := e.symm j
  obtain ⟨r, hr⟩ := hb a k i
  refine ⟨r, ?_⟩
  simpa [c, DirectSum.IsInternal.collectedOrthonormalBasis, G] using
    congrArg (fun x : V a => (x : W)) hr
termination_by finrank K W
decreasing_by all_goals exact small a

section ComplexFamily
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

private def part (T : End ℂ H) (i : Bool) : End ℂ H :=
  if i then ↑(realPart T) else ↑(imaginaryPart T)

private theorem symPart (T : End ℂ H) (i : Bool) : (part T i).IsSymmetric := by
  apply (isSymmetric_iff_isSelfAdjoint _).mpr
  cases i
  · exact (imaginaryPart T).property
  · exact (realPart T).property

private theorem combine (T : End ℂ H) (x : H)
    (h : ∀ i, ∃ a : ℂ, part T i x = a • x) : ∃ a : ℂ, T x = a • x := by
  obtain ⟨r, hr⟩ := h true
  obtain ⟨s, hs⟩ := h false
  refine ⟨r + Complex.I * s, ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T]
  rw [LinearMap.add_apply, LinearMap.smul_apply, add_smul, mul_smul, ← hr, ← hs]
  rfl


variable {n : Type} [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
lemma spectral (b : OrthonormalBasis n ℂ H) (T : End ℂ H) [IsStarNormal T] :
    ∃ (e : OrthonormalBasis n ℂ H) (a : n → ℂ), ∀ i, T (e i) = a i • e i := by
  classical
  have hc : ∀ i j, Commute (part T i) (part T j) := by
    intro i j
    cases i <;> cases j
    · exact Commute.refl _
    · exact (Commute.realPart_imaginaryPart T).symm
    · exact Commute.realPart_imaginaryPart T
    · exact Commute.refl _
  obtain ⟨c,hc'⟩ := commuting _ (symPart T) hc
  let p := (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b.toBasis).symm).symm
  choose a ha using fun i => combine T (c i) (hc' i)
  exact ⟨c.reindex p, a ∘ p.symm, fun i => by simpa using ha (p.symm i)⟩

private lemma matching (W : Matrix n n ℝ) (hw : W ∈ doublyStochastic ℝ n)
    (d : n → n → ℝ) :
    ∃ p : Equiv.Perm n, ∑ i, d i (p i) ≤ ∑ i, ∑ j, W i j * d i j := by
  classical
  obtain ⟨w,hn,hs,he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hw
  have mean : ∑ i, ∑ j, W i j * d i j = ∑ p, w p * ∑ i, d i (p i) := by
    rw [← he]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul, mul_assoc]
    simp_rw [show ∀ i, (∑ j, ∑ p, w p * (p.permMatrix ℝ i j * d i j)) =
        ∑ p, w p * d i (p i) from fun i => by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [← mul_sum]
      exact congrArg (w p * ·) (congrFun (Matrix.permMatrix_mulVec (v := d i) p) i)]
    rw [sum_comm]
    simp_rw [mul_sum]
  obtain ⟨p,_,hp⟩ := exists_min_image (univ : Finset (Equiv.Perm n))
    (fun p => ∑ i, d i (p i)) univ_nonempty
  refine ⟨p, ?_⟩
  rw [mean]
  simpa [← sum_mul, hs] using sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (hp q hq) (hn q))

omit [DecidableEq n] in
private lemma changeBasis (b e f : OrthonormalBasis n ℂ H) (D : End ℂ H) :
    ∑ i, ∑ j, ‖⟪b i, D (b j)⟫_ℂ‖^2 = ∑ i, ∑ j, ‖⟪e i, D (f j)⟫_ℂ‖^2 := by
  have change (c : OrthonormalBasis n ℂ H) :
      ∑ i, ∑ j, ‖⟪c i, D (b j)⟫_ℂ‖^2 = ∑ j, ‖D (b j)‖^2 := by
    rw [sum_comm]; simp_rw [c.sum_sq_norm_inner_right]
  rw [change b, ← change e]
  simp_rw [← adjoint_inner_left, b.sum_sq_norm_inner_left, f.sum_sq_norm_inner_left]

omit [DecidableEq n] in
private lemma enumerate (b : OrthonormalBasis n ℂ H) (T : End ℂ H) [IsStarNormal T]
    (x : n → ℂ) (hx : T.charpoly.roots = univ.val.map x) :
    ∃ e : OrthonormalBasis n ℂ H, ∀ i, T (e i) = x i • e i := by
  classical
  obtain ⟨e,a,ha⟩ := spectral b T
  have diag : T.toMatrix e.toBasis e.toBasis = Matrix.diagonal a := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.diagonal_apply, ha, e.coe_toBasis_repr_apply]
    grind
  have roots : T.charpoly.roots = univ.val.map a := by
    rw [← charpoly_toMatrix _ e.toBasis,diag, Matrix.charpoly_diagonal,
      Polynomial.roots_prod _ _ (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  have count (z : ℂ) : Fintype.card {i // x i = z} = Fintype.card {i // a i = z} := by
    have eq := congrArg (Multiset.count z) (hx.symm.trans roots)
    simpa [Fintype.card_subtype,Multiset.count_map,← Finset.filter_val,eq_comm (a := z)] using eq
  let f := fun z => Fintype.equivOfCardEq (count z)
  refine ⟨e.reindex (Equiv.ofFiberEquiv f).symm,fun i => ?_⟩
  simp only [OrthonormalBasis.reindex_apply,Equiv.symm_symm,ha,Equiv.ofFiberEquiv_map]

/-- lin.inequalities.hoffman-wielandt.proof. The two lists enumerate orthonormal eigenbases. -/
theorem matchSpectra (b : OrthonormalBasis n ℂ H) (A B : End ℂ H)
    [IsStarNormal A] [IsStarNormal B] (a c : n → ℂ)
    (ra : A.charpoly.roots = univ.val.map a) (rc : B.charpoly.roots = univ.val.map c) :
    ∃ p : Equiv.Perm n, ∑ i, ‖a i - c (p i)‖^2 ≤ ∑ i, ∑ j, ‖⟪b i, A (b j)⟫_ℂ - ⟪b i, B (b j)⟫_ℂ‖^2 := by
  obtain ⟨e,ha⟩ := enumerate b A a ra
  obtain ⟨f,hc⟩ := enumerate b B c rc
  have adj (i) : star A (e i) = conj (a i) • e i := by
    apply e.repr.injective
    ext j
    simp only [OrthonormalBasis.repr_apply_apply, LinearMap.star_eq_adjoint,
      adjoint_inner_right, ha, inner_smul_left, inner_smul_right]
    by_cases h : j = i
    · subst j; rfl
    · simp [e.orthonormal.2 h]
  let W : Matrix n n ℝ := Matrix.of fun i j => ‖⟪e i, f j⟫_ℂ‖^2
  have hw : W ∈ doublyStochastic ℝ n := by
    apply mem_doublyStochastic_iff_sum.mpr
    exact ⟨fun i j => sq_nonneg _, fun i => by simp [W,f.sum_sq_norm_inner_left],
      fun j => by simp [W,e.sum_sq_norm_inner_right]⟩
  have entry (i j) : ‖⟪e i, (A-B) (f j)⟫_ℂ‖^2 = W i j * ‖a i - c j‖^2 := by
    rw [LinearMap.sub_apply, inner_sub_right, ← adjoint_inner_left, ← LinearMap.star_eq_adjoint,
      adj, hc, inner_smul_left, inner_smul_right, starRingEnd_self_apply, ← sub_mul,
      norm_mul, mul_pow, mul_comm]
    rfl
  obtain ⟨p,hp⟩ := matching W hw (fun i j => ‖a i - c j‖^2)
  refine ⟨p,?_⟩
  simpa only [LinearMap.sub_apply, inner_sub_right] using
    (show ∑ i, ‖a i - c (p i)‖^2 ≤ ∑ i, ∑ j, ‖⟪b i, (A-B) (b j)⟫_ℂ‖^2 by
      rw [changeBasis b e f]; simp_rw [entry]; exact hp)
end ComplexFamily

def jordan (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;(r : ℂ),0]
def vals (r : ℝ) : Fin 2 → ℂ := ![(Real.sqrt r : ℂ),-(Real.sqrt r : ℂ)]

private lemma poly (r : ℝ) (hr : 0 ≤ r) :
    (jordan r).charpoly = ∏ i, (X-C (vals r i)) := by
  have sq : (C (Real.sqrt r : ℂ))^2 = C (r : ℂ) := by
    rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr]
  simp [jordan,vals,Matrix.charpoly_fin_two,Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two]
  linear_combination sq

/-- lin.inequalities.hoffman-wielandt.proof, the nonnormal example. -/
theorem failure (r : ℝ) (hr : 0 < r) (hu : r < 1) :
    (jordan 0).charpoly = ∏ i, (X-C (vals 0 i)) ∧
    (jordan r).charpoly = ∏ i, (X-C (vals r i)) ∧
    ∀ p : Equiv.Perm (Fin 2), ∑ i, ∑ j, ‖jordan 0 i j - jordan r i j‖^2 <
      ∑ i, ‖vals 0 i - vals r (p i)‖^2 := by
  refine ⟨poly 0 le_rfl,poly r hr.le,fun p => ?_⟩
  have h (i : Fin 2) : ‖vals 0 i - vals r (p i)‖^2 = r := by
    have z : vals 0 i = 0 := by fin_cases i <;> simp [vals]
    rw [z,zero_sub,norm_neg]
    generalize p i = j
    fin_cases j <;> simp [vals,Real.sq_sqrt hr.le]
  simp_rw [h]
  simp [jordan,Fin.sum_univ_two]
  nlinarith
end Arche.Lessons.Inequalities.HoffmanWielandt


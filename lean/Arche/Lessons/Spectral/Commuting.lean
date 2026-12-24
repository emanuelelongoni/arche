import Mathlib

open Module Module.End LinearMap Polynomial ComplexConjugate
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace Arche.Lessons.Spectral.Commuting

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [FiniteDimensional K E]

variable {ι : Type*}

/-- lin.spectral.commuting.proof. Indexing the family permits repetitions. -/
theorem commuting {W : Type*} [NormedAddCommGroup W] [InnerProductSpace K W]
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

-- Supply the single-operator spectral theorem using its two commuting parts.
private theorem adjPoly (T : End ℂ H) [IsStarNormal T] :
    ∃ p : ℂ[X], star T = aeval T p := by
  classical
  have hc : ∀ i j, Commute (part T i) (part T j) := by
    intro i j
    cases i <;> cases j
    · exact Commute.refl _
    · exact (Commute.realPart_imaginaryPart T).symm
    · exact Commute.realPart_imaginaryPart T
    · exact Commute.refl _
  obtain ⟨b,hb⟩ := commuting _ (symPart T) hc
  choose r hr using fun j => combine T (b j) (hb j)
  have ha (i) : star T (b i) = conj (r i) • b i := by
    apply b.repr.injective
    ext j
    simp only [OrthonormalBasis.repr_apply_apply, LinearMap.star_eq_adjoint,
      adjoint_inner_right, hr, inner_smul_left, inner_smul_right]
    by_cases e : j = i
    · subst j; rfl
    · simp [b.orthonormal.2 e]
  let s := Finset.univ.image r
  let p := Lagrange.interpolate s id (fun z : ℂ => conj z)
  have hp (i) : p.eval (r i) = conj (r i) :=
    Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (show r i ∈ s by simp [s])
  refine ⟨p, b.toBasis.ext fun i => ?_⟩
  rw [b.coe_toBasis, ha, aeval_apply_of_mem_apply_eq_smul (hr i), hp]

omit [FiniteDimensional ℂ H] in
private theorem polyComm {S T : End ℂ H} (h : Commute S T) (p : ℂ[X]) :
    Commute S (aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
    exact Commute.mul_right (Algebra.commutes a S).symm (h.pow_right n)

private theorem partComm {S T : End ℂ H} (h : Commute S T) (g : Commute S (star T))
    (i) : Commute S (part T i) := by
  cases i
  · simp only [part, Bool.false_eq_true, ↓reduceIte, imaginaryPart_apply_coe]
    exact ((h.sub_right g).smul_right _).smul_right _
  · simp only [part, ↓reduceIte, realPart_apply_coe]
    exact (h.add_right g).smul_right _

/-- lin.spectral.normal-commuting.proof. Interpolate conjugation before splitting the family. -/
theorem normalCommuting (F : ι → End ℂ H) (hn : ∀ i, IsStarNormal (F i))
    (hc : ∀ i j, Commute (F i) (F j)) :
    (∀ i j, Commute (F i) (adjoint (F j))) ∧
    ∃ b : OrthonormalBasis (Fin (finrank ℂ H)) ℂ H,
      ∀ j i, ∃ a : ℂ, F i (b j) = a • b j := by
  have h (i j) : Commute (F i) (star (F j)) := by
    let := hn j
    obtain ⟨p,hp⟩ := adjPoly (F j)
    rw [hp]
    exact polyComm (hc i j) p
  have g (i j) : Commute (star (F i)) (star (F j)) := by
    let := hn j
    obtain ⟨p,hp⟩ := adjPoly (F j)
    rw [hp]
    exact polyComm (h j i).symm p
  let G := fun z : ι × Bool => part (F z.1) z.2
  have cg (x y) : Commute (G x) (G y) :=
    partComm (partComm (hc y.1 x.1) (h y.1 x.1) x.2).symm
      (partComm (h x.1 y.1).symm (g y.1 x.1) x.2).symm y.2
  obtain ⟨b,hb⟩ := commuting G (fun z => symPart _ _) cg
  exact ⟨h,b,fun j i => combine _ _ fun k => hb j (i,k)⟩

end ComplexFamily

omit [FiniteDimensional K E] in
private theorem positiveDiag {J : Type*} [Fintype J] (b : OrthonormalBasis J K E)
    (S : End K E) (hs : S.IsSymmetric)
    (h : ∀ i, ∃ a : K, 0 ≤ a ∧ S (b i) = a • b i) : S.IsPositive := by
  refine ⟨hs, fun x => ?_⟩
  have hp : 0 ≤ inner K x (S x) := by
    rw [← show S (∑ i, inner K (b i) x • b i) = S x by rw [b.sum_repr' x]]
    rw [map_sum, inner_sum]
    apply Finset.sum_nonneg
    intro i _
    obtain ⟨a, ha, he⟩ := h i
    rw [map_smul, he, inner_smul_right, inner_smul_right, mul_left_comm,
      ← inner_conj_symm (𝕜 := K) (b i) x]
    exact mul_nonneg ha (by rw [RCLike.conj_mul]; positivity)
  rw [hs x x]
  exact (RCLike.nonneg_iff.mp hp).1

/-- lin.spectral.false-product-positive.witness, the corrected product criterion. -/
theorem productCriterion {S T : End K E} (hs : S.IsPositive) (ht : T.IsPositive) :
    adjoint (S*T) = T*S ∧ ((S*T).IsSymmetric ↔ Commute S T) ∧
      (Commute S T → (S*T).IsPositive) := by
  have he : adjoint (S*T) = T*S := by
    rw [← LinearMap.star_eq_adjoint, star_mul, ht.isSelfAdjoint.star_eq, hs.isSelfAdjoint.star_eq]
  have iff' := (isSymmetric_iff_isSelfAdjoint (S*T)).trans
    (hs.isSelfAdjoint.commute_iff ht.isSelfAdjoint).symm
  refine ⟨he, iff', fun hc => ?_⟩
  let F : Bool → End K E := fun i => if i then S else T
  have sym : ∀ i, (F i).IsSymmetric := by
    intro i; cases i
    · exact ht.isSymmetric
    · exact hs.isSymmetric
  have com : ∀ i j, Commute (F i) (F j) := by
    intro i j; cases i <;> cases j
    · exact Commute.refl _
    · exact hc.symm
    · exact hc
    · exact Commute.refl _
  obtain ⟨b,hb⟩ := commuting F sym com
  apply positiveDiag b _ (iff'.mpr hc)
  intro i
  have nn (U : End K E) (hu : U.IsPositive) (a : K) (ha : U (b i) = a • b i) : 0 ≤ a := by
    simpa [ha, inner_smul_right, inner_self_eq_norm_sq_to_K] using hu.inner_nonneg_right (b i)
  obtain ⟨a,ha⟩ := hb i true
  obtain ⟨d,hd⟩ := hb i false
  change S (b i) = _ at ha
  change T (b i) = _ at hd
  exact ⟨d*a, mul_nonneg (nn T ht d hd) (nn S hs a ha),
    by rw [mul_apply_eq_comp, hd, map_smul, ha, smul_smul]⟩

end Arche.Lessons.Spectral.Commuting

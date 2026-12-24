import Mathlib
import Arche.Lessons.Positive.Powers

namespace Arche.Lessons.Approximation.PowerIteration

open Module Module.End Filter Topology
open scoped LinearAlgebra.Projectivization Matrix

section Split
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (A : End ℂ V) (l : ℂ) (v : V)

/-- The space W of the text, the image of A - λI. -/
abbrev W := LinearMap.range (A - l • 1)

omit [FiniteDimensional ℂ V] in
/-- Step 1: A commutes with A - λI, so AW ⊆ W. -/
lemma invariant : ∀ w ∈ W A l, A w ∈ W A l := by
  rintro _ ⟨u,rfl⟩
  exact ⟨A u, by simp⟩

variable {A l v}

/-- Step 1: the kernel of A - λI has the dimension 1, so dim W = n - 1. -/
lemma dimension (simple : A.charpoly.rootMultiplicity l = 1) (hv : A.HasEigenvector l v) :
    finrank ℂ (W A l) + 1 = finrank ℂ V := by
  have k : LinearMap.ker (A - l • 1) = A.eigenspace l := by ext; simp [sub_eq_zero]
  have le := (LinearMap.finrank_eigenspace_le A l).trans simple.le
  have pos : 0 < finrank ℂ (A.eigenspace l) :=
    Submodule.one_le_finrank_iff.mpr (hasEigenvalue_of_hasEigenvector hv)
  have r := (A - l • 1).finrank_range_add_finrank_ker
  rw [k] at r
  change finrank ℂ (W A l) + _ = _ at r
  omega

/-- Step 1: v = (A - λI)u would give the two independent vectors v, u in the kernel of
(A - λI)², whose dimension is at most the multiplicity of λ in the characteristic polynomial. -/
lemma notMem (simple : A.charpoly.rootMultiplicity l = 1) (hv : A.HasEigenvector l v) :
    v ∉ W A l := by
  rintro ⟨u,hu⟩
  have dv : (A - l • 1) v = 0 := by simp [mem_eigenspace_iff.mp hv.1]
  have ind : LinearIndependent ℂ ![v,u] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have g := congrArg (fun z => (A - l • 1) z) e
    rw [map_add,map_smul,map_smul,dv,hu,smul_zero,zero_add,map_zero] at g
    have ht : t = 0 := (smul_eq_zero.mp g).resolve_right hv.2
    rw [ht,zero_smul,add_zero] at e
    exact ⟨(smul_eq_zero.mp e).resolve_right hv.2,ht⟩
  have sub : Submodule.span ℂ (Set.range ![v,u]) ≤ A.genEigenspace l (↑(2:ℕ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,mem_genEigenspace_nat,LinearMap.mem_ker]
    fin_cases i
    · change ((A - l • (1 : End ℂ V))^2 : End ℂ V) v = 0
      rw [sq,mul_apply_eq_comp,dv,map_zero]
    · change ((A - l • (1 : End ℂ V))^2 : End ℂ V) u = 0
      rw [sq,mul_apply_eq_comp,hu,dv]
  have d := Submodule.finrank_mono sub
  rw [finrank_span_eq_card ind,Fintype.card_fin] at d
  have := d.trans ((LinearMap.finrank_genEigenspace_le A l 2).trans simple.le)
  omega

/-- Step 1: the space is the direct sum of ℂv and W. -/
lemma split (simple : A.charpoly.rootMultiplicity l = 1) (hv : A.HasEigenvector l v) :
    IsCompl (ℂ ∙ v) (W A l) := by
  have dis : Disjoint (W A l) (ℂ ∙ v) :=
    (Submodule.disjoint_span_singleton' hv.2).mpr (notMem simple hv)
  refine ((Submodule.isCompl_iff_disjoint _ _ ?_).mpr dis).symm
  rw [finrank_span_singleton hv.2,dimension simple hv]

/-- Step 1: the characteristic polynomial of A is the product of those of the two parts, and
λ is a zero of the first one. So λ is no eigenvalue on W, and all eigenvalues of A on W have
absolute values less than |λ|. -/
lemma small (simple : A.charpoly.rootMultiplicity l = 1) (hv : A.HasEigenvector l v)
    (dom : ∀ μ, A.HasEigenvalue μ → μ ≠ l → ‖μ‖ < ‖l‖) :
    ∀ μ, HasEigenvalue (A.restrict (invariant A l)) μ → ‖μ‖ < ‖l‖ := by
  have inl : ∀ w ∈ ℂ ∙ v, A w ∈ ℂ ∙ v := by
    intro w hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul,mem_eigenspace_iff.mp hv.1]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  have prod := LinearMap.charpoly_eq_charpoly_restrict_mul_of_isCompl (f := A) (split simple hv) inl
    (invariant A l)
  have first : (A.restrict inl).charpoly.IsRoot l := by
    rw [← hasEigenvalue_iff_isRoot_charpoly]
    apply hasEigenvalue_of_hasEigenvector (x := ⟨v,Submodule.mem_span_singleton_self v⟩)
    refine ⟨mem_eigenspace_iff.mpr (Subtype.ext (mem_eigenspace_iff.mp hv.1)),?_⟩
    exact fun e => hv.2 (congrArg Subtype.val e)
  have none : ¬ HasEigenvalue (A.restrict (invariant A l)) l := by
    intro h
    rw [hasEigenvalue_iff_isRoot_charpoly] at h
    have ne := A.charpoly_monic.ne_zero
    rw [prod] at simple ne
    rw [Polynomial.rootMultiplicity_mul ne] at simple
    have a := (Polynomial.rootMultiplicity_pos (left_ne_zero_of_mul ne)).mpr first
    have b := (Polynomial.rootMultiplicity_pos (right_ne_zero_of_mul ne)).mpr h
    omega
  intro μ hm
  obtain ⟨z,hz⟩ := hm.exists_hasEigenvector
  apply dom μ
  · apply hasEigenvalue_of_hasEigenvector (x := (z:V))
    exact ⟨mem_eigenspace_iff.mpr (congrArg Subtype.val (mem_eigenspace_iff.mp hz.1)),
      fun e => hz.2 (Subtype.ext e)⟩
  · rintro rfl
    exact none hm

/-- In dimension at least 2 the hypotheses imply λ ≠ 0: A has an eigenvalue on W. -/
lemma nonzero (simple : A.charpoly.rootMultiplicity l = 1) (hv : A.HasEigenvector l v)
    (dom : ∀ μ, A.HasEigenvalue μ → μ ≠ l → ‖μ‖ < ‖l‖) (two : 2 ≤ finrank ℂ V) : l ≠ 0 := by
  have d := dimension simple hv
  have : Nontrivial (W A l) := finrank_pos_iff.mp (show 0 < finrank ℂ (W A l) by omega)
  obtain ⟨μ,hm⟩ := Module.End.exists_eigenvalue (A.restrict (invariant A l))
  exact norm_pos_iff.mp ((norm_nonneg μ).trans_lt (small simple hv dom μ hm))
end Split

/-- lin.positive.powers-vanish for a linear map: it is applied to the matrix in a basis. -/
lemma vanish {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] (B : End ℂ U)
    (h : ∀ μ, B.HasEigenvalue μ → ‖μ‖ < 1) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (j : U →ₗ[ℂ] V) (w : U) : Tendsto (fun k : ℕ => j ((B^k) w)) atTop (𝓝 0) := by
  let b := finBasis ℂ U
  have lim := (Positive.Powers.scaling (LinearMap.toMatrix b b B)).mpr (by
    intro z hz
    rw [LinearMap.spectrum_toMatrix] at hz
    exact h z (hasEigenvalue_iff_mem_spectrum.mpr hz))
  have app : Tendsto (fun k : ℕ => (LinearMap.toMatrix b b B)^k *ᵥ b.equivFun w) atTop (𝓝 0) := by
    have c : Continuous fun M : Matrix (Fin (finrank ℂ U)) (Fin (finrank ℂ U)) ℂ =>
        M *ᵥ b.equivFun w := continuous_id.matrix_mulVec continuous_const
    simpa [Function.comp_def] using (c.tendsto 0).comp lim
  let e := j ∘ₗ b.equivFun.symm.toLinearMap
  have c : Continuous e := e.continuous_of_finiteDimensional
  have := (c.tendsto 0).comp app
  rw [map_zero] at this
  refine this.congr fun k => ?_
  have m : (LinearMap.toMatrix b b B)^k *ᵥ b.equivFun w = b.equivFun ((B^k) w) := by
    rw [LinearMap.toMatrix_pow]
    exact LinearMap.toMatrix_mulVec_repr b b (B^k) w
  simp only [Function.comp_apply,m,e,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

/-- Step 2: after division by λ^k the part in the direction of v stays and the rest vanishes. -/
lemma limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {A : End ℂ V} {l : ℂ} {v : V}
    (simple : A.charpoly.rootMultiplicity l = 1) (hv : A.HasEigenvector l v)
    (dom : ∀ μ, A.HasEigenvalue μ → μ ≠ l → ‖μ‖ < ‖l‖) (hl : l ≠ 0)
    {x : V} (hx : x ∉ W A l) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun k : ℕ => (l^k)⁻¹ • (A^k) x) atTop (𝓝 (c • v)) ∧
      ∀ k : ℕ, (A^k) x ≠ 0 := by
  have spl := split simple hv
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ (ℂ ∙ v) ⊔ W A l by rw [spl.sup_eq_top]; trivial)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hc : c ≠ 0 := by rintro rfl; exact hx (by simpa using hw)
  let R := A.restrict (invariant A l)
  let B : End ℂ (W A l) := l⁻¹ • R
  have ev : ∀ μ, B.HasEigenvalue μ → ‖μ‖ < 1 := by
    intro μ hm
    obtain ⟨z,hz⟩ := hm.exists_hasEigenvector
    have ez : l⁻¹ • R z = μ • z := mem_eigenspace_iff.mp hz.1
    have az : R z = (l*μ) • z := by rw [mul_smul,← ez,smul_inv_smul₀ hl]
    have b := small simple hv dom _
      (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr az,hz.2⟩)
    rw [norm_mul] at b
    exact (mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hl)).mp (by simpa using b)
  have p (k : ℕ) : (((B^k) ⟨w,hw⟩ : W A l) : V) = (l^k)⁻¹ • (A^k) w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp]
      change l⁻¹ • A ((B^k) ⟨w,hw⟩ : W A l) = _
      rw [ih,map_smul,pow_succ' A,mul_apply_eq_comp,smul_smul,pow_succ',mul_inv]
  have dec := vanish B ev (W A l).subtype ⟨w,hw⟩
  have rep (k : ℕ) : (l^k)⁻¹ • (A^k) (c • v + w) = c • v + ((B^k) ⟨w,hw⟩ : W A l) := by
    rw [map_add,map_smul,hv.pow_apply,smul_add,smul_comm _ c,inv_smul_smul₀ (pow_ne_zero k hl),p]
  refine ⟨c,hc,?_,fun k e => ?_⟩
  · simp_rw [rep]
    simpa using dec.const_add (c • v)
  · have r := rep k
    rw [e,smul_zero] at r
    exact smul_ne_zero hc hv.2 (Submodule.disjoint_def.mp spl.disjoint (c • v) hu (by
      rw [eq_neg_of_add_eq_zero_left r.symm]
      exact (W A l).neg_mem (Subtype.property _)))

/-- ana.approx.power-iteration.proof. For a complex n by n matrix A with a simple zero λ of the
characteristic polynomial that is larger in absolute value than all other eigenvalues. The case
n = 1, λ = 0 is excluded: see `exception`. The Hermitian product ⟨y,x⟩ is `y ⬝ᵥ star x`. -/
theorem powerIteration {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (l : ℂ) (v : Fin n → ℂ)
    (simple : A.charpoly.rootMultiplicity l = 1)
    (dom : ∀ μ, A.charpoly.IsRoot μ → μ ≠ l → ‖μ‖ < ‖l‖)
    (hv : v ≠ 0) (eig : A *ᵥ v = l • v) (hl : n = 1 → l ≠ 0) :
    let W := LinearMap.range (A - l • 1).mulVecLin
    IsCompl (ℂ ∙ v) W ∧ (∀ w ∈ W, A *ᵥ w ∈ W) ∧
    (∀ w ∈ W, ∀ μ : ℂ, w ≠ 0 → A *ᵥ w = μ • w → ‖μ‖ < ‖l‖) ∧
    ∀ x : Fin n → ℂ, x ∉ W →
      (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun k : ℕ => (l^k)⁻¹ • (A^k) *ᵥ x) atTop (𝓝 (c • v))) ∧
      ∃ h : ∀ k : ℕ, (A^k) *ᵥ x ≠ 0,
        Tendsto (fun k : ℕ => Projectivization.mk ℂ ((A^k) *ᵥ x) (h k)) atTop
          (𝓝 (Projectivization.mk ℂ v hv)) ∧
        Tendsto (fun k : ℕ => ((A *ᵥ ((A^k) *ᵥ x)) ⬝ᵥ star ((A^k) *ᵥ x)) /
          (((A^k) *ᵥ x) ⬝ᵥ star ((A^k) *ᵥ x))) atTop (𝓝 l) := by
  let F : End ℂ (Fin n → ℂ) := A.mulVecLin
  have Fp (k : ℕ) (x : Fin n → ℂ) : (F^k) x = (A^k) *ᵥ x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',← Matrix.mulVec_mulVec]; rfl
  have FW : W F l = LinearMap.range (A - l • 1).mulVecLin := by
    unfold W
    congr 1
    ext x i
    simp [F]
  have ch : LinearMap.charpoly F = A.charpoly := Matrix.charpoly_mulVecLin A
  have simple' : (LinearMap.charpoly F).rootMultiplicity l = 1 := by rw [ch,simple]
  have hv' : F.HasEigenvector l v := ⟨mem_eigenspace_iff.mpr eig,hv⟩
  have dom' : ∀ μ, F.HasEigenvalue μ → μ ≠ l → ‖μ‖ < ‖l‖ := fun μ h =>
    dom μ (by rwa [hasEigenvalue_iff_isRoot_charpoly,ch] at h)
  have l0 : l ≠ 0 := by
    have d := dimension simple' hv'
    have e : finrank ℂ (Fin n → ℂ) = n := by simp
    by_cases h : n = 1
    · exact hl h
    · exact nonzero simple' hv' dom' (by omega)
  intro W'
  rw [show W' = W F l from FW.symm]
  refine ⟨split simple' hv',invariant F l,?_,?_⟩
  · intro w hw μ nz e
    apply small simple' hv' dom' μ
    apply hasEigenvalue_of_hasEigenvector (x := ⟨w,hw⟩)
    exact ⟨mem_eigenspace_iff.mpr (Subtype.ext e),fun z => nz (congrArg Subtype.val z)⟩
  intro x hx
  obtain ⟨c,hc,conv,ne⟩ := limit simple' hv' dom' l0 hx
  simp_rw [Fp] at conv ne
  have cv := smul_ne_zero hc hv
  refine ⟨⟨c,hc,conv⟩,ne,?_,?_⟩
  · -- the lines, in the quotient topology of the projective space
    have ne' (k : ℕ) : (l^k)⁻¹ • (A^k) *ᵥ x ≠ 0 :=
      smul_ne_zero (inv_ne_zero (pow_ne_zero k l0)) (ne k)
    have t : Tendsto (fun k : ℕ => (⟨_,ne' k⟩ : {u : Fin n → ℂ // u ≠ 0})) atTop
        (𝓝 ⟨c • v,cv⟩) := tendsto_subtype_rng.mpr conv
    have q := (Projectivization.continuous_mk' (K := ℂ).tendsto _).comp t
    have e : Projectivization.mk' ℂ ⟨c • v,cv⟩ = Projectivization.mk ℂ v hv :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c,rfl⟩
    rw [e] at q
    refine q.congr fun k => ?_
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(l^k)⁻¹,rfl⟩
  · -- the quotient does not change if x_k is replaced by its multiple
    let Q (y : Fin n → ℂ) := ((A *ᵥ y) ⬝ᵥ star y) / (y ⬝ᵥ star y)
    have scale (s : ℂ) (hs : s ≠ 0) (y : Fin n → ℂ) : Q (s • y) = Q y := by
      simp only [Q,Matrix.mulVec_smul,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
        ← mul_assoc]
      exact mul_div_mul_left _ _ (mul_ne_zero (star_ne_zero.mpr hs) hs)
    have nn : (c • v) ⬝ᵥ star (c • v) ≠ 0 := by
      open scoped ComplexOrder in rwa [Ne,dotProduct_self_star_eq_zero]
    have at' : Q (c • v) = l := by
      simp only [Q]
      rw [Matrix.mulVec_smul,eig,smul_comm,smul_dotProduct,smul_eq_mul,mul_div_cancel_right₀ _ nn]
    have q : Tendsto (fun k : ℕ => Q ((l^k)⁻¹ • (A^k) *ᵥ x)) atTop (𝓝 (Q (c • v))) := by
      have cs : Continuous fun y : Fin n → ℂ => y ⬝ᵥ star y :=
        continuous_id.dotProduct continuous_star
      have ca : Continuous fun y : Fin n → ℂ => (A *ᵥ y) ⬝ᵥ star y :=
        (continuous_const.matrix_mulVec continuous_id).dotProduct continuous_star
      exact ((ca.tendsto _).comp conv).div ((cs.tendsto _).comp conv) nn
    rw [at'] at q
    exact q.congr fun k => scale _ (inv_ne_zero (pow_ne_zero k l0)) _

/-- The excluded case: A = (0), λ = 0, v = x = 1 satisfies all other hypotheses, and no multiple
λ^{-k} A^k x exists for k ≥ 1, since every A^k x is 0. -/
theorem exception :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 0
    A.charpoly.rootMultiplicity 0 = 1 ∧ (∀ μ, A.charpoly.IsRoot μ → μ ≠ 0 → ‖μ‖ < ‖(0:ℂ)‖) ∧
    A *ᵥ 1 = (0:ℂ) • 1 ∧ (1 : Fin 1 → ℂ) ∉ LinearMap.range (A - (0:ℂ) • 1).mulVecLin ∧
    ∀ k : ℕ, 1 ≤ k → (A^k) *ᵥ 1 = 0 := by
  have e : (0 : Matrix (Fin 1) (Fin 1) ℂ).charpoly = Polynomial.X := by
    simp [Matrix.charpoly_zero]
  refine ⟨?_,?_,by simp,by simp,fun k hk => by simp [zero_pow (show k ≠ 0 by omega)]⟩
  · rw [e]
    simpa using Polynomial.rootMultiplicity_X_sub_C (x := (0:ℂ)) (y := 0)
  · intro μ h n
    rw [e] at h
    exact absurd (by simpa using h) n

end Arche.Lessons.Approximation.PowerIteration

import Mathlib

noncomputable section
open Module Submodule
open scoped InnerProductSpace ComplexConjugate
namespace Arche.Lessons.Spectral.Basis

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]

private lemma nextUnit {n : ℕ} (e : Fin n → E) (he : Orthonormal K e)
    (h : ¬ ⊤ ≤ span K (Set.range e)) : ∃ u : E, ‖u‖ = 1 ∧ ∀ i, ⟪u,e i⟫_K = 0 := by
  obtain ⟨v,_,hv⟩ := Set.not_subset.mp
    (show ¬ (↑(⊤ : Submodule K E) : Set E) ⊆ ↑(span K (Set.range e)) from h)
  let p := ∑ i, ⟪e i,v⟫_K • e i
  have hn : v-p ≠ 0 := by
    intro hz
    apply hv
    rw [sub_eq_zero.mp hz]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i))
  refine ⟨(‖v-p‖ : K)⁻¹ • (v-p), norm_smul_inv_norm hn, fun i => ?_⟩
  rw [← inner_conj_symm, inner_smul_right, inner_sub_right,
    show ⟪e i,p⟫_K = ⟪e i,v⟫_K from he.inner_right_fintype (fun j => ⟪e j,v⟫_K) i]
  simp

variable [FiniteDimensional K E]

/-- lin.spectral.orthonormal-basis.proof, extension including the empty list. -/
theorem extendList {n : ℕ} (e : Fin n → E) (he : Orthonormal K e) :
    ∃ m, ∃ b : OrthonormalBasis (Fin m) K E, Set.range e ⊆ Set.range b := by
  suffices ∀ d n : ℕ, finrank K E < n+d → ∀ f : Fin n → E, Orthonormal K f →
      ∃ m, ∃ b : OrthonormalBasis (Fin m) K E, Set.range f ⊆ Set.range b from
    this (finrank K E + 1) n (by omega) e he
  intro d
  induction d with
  | zero =>
    intro k hk f hf
    have := hf.linearIndependent.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  | succ d ih =>
    intro k hk f hf
    by_cases h : ⊤ ≤ span K (Set.range f)
    · exact ⟨k, OrthonormalBasis.mk hf h, by simp⟩
    obtain ⟨u,hu,ho⟩ := nextUnit f hf h
    obtain ⟨m,b,hb⟩ := ih (k+1) (by omega) (Matrix.vecCons u f)
      (orthonormal_vecCons_iff.mpr ⟨hu,ho,hf⟩)
    refine ⟨m,b,Set.Subset.trans ?_ hb⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ, by simp⟩

omit [FiniteDimensional K E] in
private lemma remaining {m : ℕ} (b : OrthonormalBasis (Fin m) K E) (s : Set (Fin m)) :
    (span K (b '' s))ᗮ = span K (b '' sᶜ) := by
  apply le_antisymm
  · intro x hx
    have hz (i) (hi : i ∈ s) : ⟪b i,x⟫_K = 0 :=
      (mem_orthogonal _ _).mp hx _ (subset_span ⟨i,hi,rfl⟩)
    rw [← b.sum_repr' x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ s
    · simp [hz i hi]
    exact Submodule.smul_mem _ _ (subset_span ⟨i,hi,rfl⟩)
  · apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    apply (mem_orthogonal' _ _).mpr
    have h : span K (b '' s) ≤ LinearMap.ker (innerₛₗ K (b i)) := by
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change ⟪b i,b j⟫_K = 0
      rw [b.inner_eq_ite, ite_eq_right (show i ≠ j from fun e => hi (e ▸ hj))]
    exact fun _ hx => h hx

/-- lin.spectral.orthonormal-basis.proof, decomposition, dimension and double perpendicular. -/
theorem complements (U : Submodule K E) :
    IsCompl U Uᗮ ∧ finrank K Uᗮ = finrank K E - finrank K U ∧ Uᗮᗮ = U := by
  obtain ⟨n,a,_⟩ := extendList (K := K) (Fin.elim0 : Fin 0 → U)
    (orthonormal_iff_ite.mpr fun i => Fin.elim0 i)
  let f : Fin n → E := fun i => a i
  have hf : Orthonormal K f := orthonormal_iff_ite.mpr fun i j => a.inner_eq_ite i j
  obtain ⟨m,b,hb⟩ := extendList f hf
  let s := b ⁻¹' Set.range f
  have hs : span K (b '' s) = U := by
    rw [show b '' s = Set.range f from Set.image_preimage_eq_of_subset hb]
    have ha := a.toBasis.span_eq
    rw [a.coe_toBasis] at ha
    rw [show Set.range f = U.subtype '' Set.range a from Set.range_comp U.subtype a,
      ← map_span, ha, Submodule.map_top, U.range_subtype]
  have hr := remaining b s
  rw [hs] at hr
  have hc : IsCompl U Uᗮ := by
    refine ⟨Submodule.disjoint_def.mpr (fun x hx hy =>
      inner_self_eq_zero.mp ((mem_orthogonal _ _).mp hy x hx)), ?_⟩
    apply codisjoint_iff.mpr
    rw [hr, ← hs, ← span_union, ← Set.image_union, Set.union_compl_self, Set.image_univ]
    simpa using b.toBasis.span_eq
  refine ⟨hc, ?_, ?_⟩
  · have := finrank_add_eq_of_isCompl hc
    omega
  · rw [hr, remaining, compl_compl, hs]

open Matrix
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Square := Matrix (Fin 2) (Fin 2) ℝ
def A : Square := !![5,4;4,5]
def P : Square := !![2,1;1,2]
def N : Square := !![1,2;2,1]
def axis (i : Fin 2) : Plane := WithLp.toLp 2 ![1, ![(1 : ℝ),-1] i]
def unitAxis (i : Fin 2) : Plane := (Real.sqrt 2)⁻¹ • axis i
def form (B : Square) (v : Plane) := ⟪v,B.toEuclideanLin v⟫_ℝ

private lemma raw (i : Fin 2) :
    A.toEuclideanLin (axis i) = ![(9 : ℝ),1] i • axis i ∧
    P.toEuclideanLin (axis i) = ![(3 : ℝ),1] i • axis i ∧
    N.toEuclideanLin (axis i) = ![(3 : ℝ),-1] i • axis i := by
  have act (B : Square) (v : Plane) (j : Fin 2) :
      B.toEuclideanLin v j = (B *ᵥ v.ofLp) j := rfl
  fin_cases i <;> refine ⟨?_,?_,?_⟩ <;> ext j <;> fin_cases j <;>
    norm_num [act, axis, A, P, N, mulVec, dotProduct, Fin.sum_univ_two]

/-- lin.spectral.eg-two-axes, the unit axes and the action of the three matrices. -/
theorem axes :
    (∃ b : OrthonormalBasis (Fin 2) ℝ Plane, ⇑b = unitAxis) ∧
    ∀ i, A.toEuclideanLin (unitAxis i) = ![(9 : ℝ),1] i • unitAxis i ∧
      P.toEuclideanLin (unitAxis i) = ![(3 : ℝ),1] i • unitAxis i ∧
      N.toEuclideanLin (unitAxis i) = ![(3 : ℝ),-1] i • unitAxis i := by
  have ho : Orthonormal ℝ unitAxis := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [unitAxis, unitAxis, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> fin_cases j <;> norm_num [axis, dotProduct, Fin.sum_univ_two] <;>
      field_simp <;> norm_num
  have sp := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Plane])
  refine ⟨⟨OrthonormalBasis.mk ho sp.ge, OrthonormalBasis.coe_mk _ _⟩,fun i => ?_⟩
  obtain ⟨ha,hp,hn⟩ := raw i
  unfold unitAxis
  simp only [map_smul, ha, hp, hn]
  exact ⟨smul_comm _ _ _, smul_comm _ _ _, smul_comm _ _ _⟩

private lemma value (B : Square) (v : Plane) :
    form B v = (B *ᵥ v.ofLp) ⬝ᵥ v.ofLp := by
  rw [form, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rfl

/-- lin.spectral.eg-two-axes, quadratic form, sharp unit bounds and the two roots. -/
theorem twoAxes :
    (∀ v : Plane, form A v = 5*(v 0)^2 + 8*v 0*v 1 + 5*(v 1)^2 ∧
      form A v = 9/2*(v 0+v 1)^2 + 1/2*(v 0-v 1)^2 ∧
      (‖v‖ = 1 → 1 ≤ form A v ∧ form A v ≤ 9)) ∧
    (∀ i, ‖unitAxis i‖ = 1 ∧ form A (unitAxis i) = ![(9 : ℝ),1] i) ∧
    P * P = A ∧ Pᵀ = P ∧ (∀ v, 0 ≤ form P v) ∧ N * N = A ∧ form N (unitAxis 1) < 0 := by
  obtain ⟨⟨b,hb⟩,he⟩ := axes
  have unit (i) : ‖unitAxis i‖ = 1 := by rw [← hb]; exact b.orthonormal.1 i
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro v
    rw [value]
    simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    refine ⟨by ring, by ring, fun hv => ?_⟩
    have e : ⟪v,v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at e
    simp [dotProduct, Fin.sum_univ_two] at e
    constructor <;> nlinarith [sq_nonneg (v 0+v 1), sq_nonneg (v 0-v 1)]
  · intro i
    exact ⟨unit i,by rw [form, (he i).1, real_inner_smul_right, real_inner_self_eq_norm_sq,
      unit, one_pow, mul_one]⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [P,A,Matrix.mul_apply,Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  · intro v
    simp [value,P,mulVec,dotProduct,Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0+v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [N,A,Matrix.mul_apply,Fin.sum_univ_two]
  · rw [form,(he 1).2.2,real_inner_smul_right,real_inner_self_eq_norm_sq,unit]
    norm_num

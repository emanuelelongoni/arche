import Mathlib
import Arche.Lessons.SingularValues.Existence
open Arche.Lessons.SingularValues.Existence
open LinearMap Module RCLike
open scoped InnerProductSpace
noncomputable section
namespace Arche.Lessons.SingularValues.Consequences
variable {K E F : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [NormedAddCommGroup F] [InnerProductSpace K F] [FiniteDimensional K E]
  [FiniteDimensional K F] {n m : ℕ} {A : E →ₗ[K] F}

lemma gram (d : SVD A n m) (i : Fin n) :
    A.adjoint (A (d.v i)) = ((d.σ i ^ 2 : ℝ) : K) • d.v i := by
  by_cases h : i.val < m
  · rw [d.eqn i ⟨_,h⟩ rfl,map_smul,back]
    simp [smul_smul,pow_two]
  obtain ⟨z,w⟩ := d.tail i (le_of_not_gt h)
  simp [z,w]

omit [FiniteDimensional K E] in
def first (v : OrthonormalBasis (Fin n) K E) (k : ℕ) :=
  Submodule.span K (v '' {i | i.val < k})

omit [FiniteDimensional K E] in
lemma dim (v : OrthonormalBasis (Fin n) K E) {k : ℕ} (h : k ≤ n) :
    finrank K (first v k) = k := by
  let f := Fin.castLE h
  have eq : v '' {i | i.val < k} = Set.range (v ∘ f) := by
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i.val,hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨f i,i.isLt,rfl⟩
  rw [first,eq,finrank_span_eq_card (v.orthonormal.comp f (Fin.castLE_injective h)).linearIndependent,
    Fintype.card_fin]

omit [FiniteDimensional K E] in
lemma support (v : OrthonormalBasis (Fin n) K E) {k : ℕ} {x : E} (hx : x ∈ first v k)
    (j : Fin n) (hj : k ≤ j.val) : ⟪v j,x⟫_K = 0 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  suffices first v k ≤ (K ∙ v j)ᗮ from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (v.orthonormal.2 (fun e => (not_lt.mpr hj) (e.symm ▸ (hi : i.val < k))))

lemma ordered {T : E →ₗ[K] E} (v w : OrthonormalBasis (Fin n) K E)
    (a b : Fin n → ℝ) (ha : Antitone a) (hb : Antitone b)
    (ev : ∀ i, T (v i) = (a i : K) • v i)
    (ew : ∀ i, T (w i) = (b i : K) • w i) (k : Fin n) : a k ≤ b k := by
  by_contra! bad
  have inc : first v (k.val+1) ≤ first w k.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [← w.sum_repr (v i)]
    apply Submodule.sum_mem
    intro j _
    by_cases h : j.val < k.val
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,h,rfl⟩)
    have lt := (hb (Fin.le_def.mpr (le_of_not_gt h))).trans_lt
      (bad.trans_le (ha (Fin.le_def.mpr (Nat.le_of_lt_succ hi))))
    have eq := adjoint_inner_left T (v i) (w j)
    rw [diagonal v T a ev,ew,ev,inner_smul_left,inner_smul_right,conj_ofReal] at eq
    have zero := (mul_eq_mul_right_iff.mp eq).resolve_left
      (fun e => lt.ne (ofReal_injective e))
    rw [w.repr_apply_apply,zero,zero_smul]
    exact Submodule.zero_mem _
  have f := Submodule.finrank_mono inc
  rw [dim v k.isLt,dim w k.isLt.le] at f
  omega

/-- lin.svd.uniqueness.proof -/
theorem uniqueness (d : SVD A n m) :
    (∀ i, d.σ i ^ 2 = A.isSymmetric_adjoint_comp_self.eigenvalues
      ((finrank_eq_card_basis d.v.toBasis).trans (Fintype.card_fin n)) i) ∧
    (∀ e : SVD A n m, d.σ = e.σ) ∧
    ∃ e : SVD A.adjoint m n, ∀ i j, i.val = j.val → d.σ i = e.σ j := by
  have spec (e : SVD A n m) (i : Fin n) : e.σ i ^ 2 = A.isSymmetric_adjoint_comp_self.eigenvalues
      ((finrank_eq_card_basis e.v.toBasis).trans (Fintype.card_fin n)) i := by
    let H := A.isSymmetric_adjoint_comp_self
    have hn := (finrank_eq_card_basis e.v.toBasis).trans (Fintype.card_fin n)
    have ant : Antitone (fun j => e.σ j ^ 2) :=
      fun j l h => pow_le_pow_left₀ (e.nn l) (e.anti h) _
    exact le_antisymm
      (ordered e.v (H.eigenvectorBasis hn) _ _ ant (H.eigenvalues_antitone hn)
        (gram e) (H.apply_eigenvectorBasis hn) i)
      (ordered (H.eigenvectorBasis hn) e.v _ _ (H.eigenvalues_antitone hn) ant
        (H.apply_eigenvectorBasis hn) (gram e) i)
  refine ⟨spec d,?_,?_⟩
  · intro e
    ext i
    nlinarith [spec d i,spec e i,d.nn i,e.nn i]
  let s (j : Fin m) := if h : j.val < n then d.σ ⟨j.val,h⟩ else 0
  have nn (j) : 0 ≤ s j := by unfold s; split; exact d.nn _; exact le_rfl
  have anti : Antitone s := by
    intro i j h
    by_cases hj : j.val < n
    · have hi := lt_of_le_of_lt (Fin.le_def.mp h) hj
      simp only [s,hi,hj,↓reduceDIte]
      exact d.anti (Fin.le_def.mpr h)
    simpa [s,hj] using nn i
  refine ⟨⟨d.u,d.v,s,anti,nn,?_,?_⟩,?_⟩
  · intro j i h
    simp [back,s,h]
  · intro j hj
    simp [back,s,not_lt.mpr hj]
  · intro i j h
    change d.σ i = s j
    simp [s,← h]

lemma lengthSq (v : OrthonormalBasis (Fin n) K E) (s : Fin n → ℝ)
    (h : ∀ i, A.adjoint (A (v i)) = ((s i ^ 2 : ℝ) : K) • v i) (x : E) :
    ‖A x‖^2 = ∑ i, s i ^ 2 * ‖⟪v i,x⟫_K‖^2 := by
  apply (ofReal_injective (K := K))
  rw [ofReal_pow,← inner_self_eq_norm_sq_to_K,← adjoint_inner_left,
    ← v.sum_inner_mul_inner, ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [adjoint_inner_left,← adjoint_inner_right,h,inner_smul_right,
    ← inner_conj_symm x, mul_assoc, RCLike.conj_mul,ofReal_mul,ofReal_pow,ofReal_pow]

lemma upper (v : OrthonormalBasis (Fin n) K E) (s : Fin n → ℝ)
    (h : ∀ i, A.adjoint (A (v i)) = ((s i ^ 2 : ℝ) : K) • v i)
    {r : ℝ} (hr : 0 ≤ r) (le : ∀ i, 0 ≤ s i ∧ s i ≤ r) (x : E) :
    ‖A x‖ ≤ r * ‖x‖ := by
  have sq : ‖A x‖^2 ≤ (r * ‖x‖)^2 := by
    rw [lengthSq v s h,mul_pow,← v.sum_sq_norm_inner_right x,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (le i).1 (le i).2 _) (sq_nonneg _)
  nlinarith [mul_nonneg hr (norm_nonneg x)]

omit [FiniteDimensional K E] [FiniteDimensional K F] in
lemma attained (d : SVD A n m) (i) : ‖A (d.v i)‖ = d.σ i := by
  by_cases h : i.val < m
  · rw [d.eqn i ⟨_,h⟩ rfl,norm_smul,norm_ofReal,abs_of_nonneg (d.nn i),d.u.orthonormal.1,mul_one]
  obtain ⟨z,w⟩ := d.tail i (le_of_not_gt h)
  simp [z,w]

/-- lin.svd.norm.proof -/
theorem normResult (d : SVD A n m) (hn : 0 < n) :
    IsGreatest {r | ∃ x, ‖x‖ = 1 ∧ ‖A x‖ = r} (d.σ ⟨0,hn⟩) ∧
    ∀ i : Fin n, ∀ x ∈ first d.v (i.val+1), ‖x‖ = 1 → d.σ i ≤ ‖A x‖ := by
  refine ⟨⟨⟨_,d.v.orthonormal.1 _,attained d _⟩,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    simpa [hx] using upper d.v d.σ (gram d) (d.nn ⟨0,hn⟩)
      (fun i => ⟨d.nn i,d.anti (Fin.le_def.mpr (Nat.zero_le _))⟩) x
  intro i x hx one
  have sq : d.σ i ^ 2 * ‖x‖^2 ≤ ‖A x‖^2 := by
    rw [lengthSq d.v d.σ (gram d),← d.v.sum_sq_norm_inner_right x,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : j ≤ i
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (d.nn i) (d.anti h) _) (sq_nonneg _)
    simp [support d.v hx j (Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_not_ge h)))]
  rw [one] at sq
  nlinarith [norm_nonneg (A x)]

/-- lin.svd.low-rank.proof -/
theorem lowRank (d : SVD A n m) (k : ℕ) :
    ∃ B : E →ₗ[K] F, (∀ i, B (d.v i) = if i.val < k then A (d.v i) else 0) ∧
      finrank K B.range ≤ k ∧
      ‖(A-B).toContinuousLinearMap‖ = (if h : k < n then d.σ ⟨k,h⟩ else 0) ∧
      ∀ C : E →ₗ[K] F, finrank K C.range ≤ k →
        ‖(A-B).toContinuousLinearMap‖ ≤ ‖(A-C).toContinuousLinearMap‖ := by
  let s (i : Fin n) : ℝ := if i.val < k then 1 else 0
  let P := d.v.toBasis.constr K (fun i => (s i : K) • d.v i)
  have pe (i) : P (d.v i) = (s i : K) • d.v i := d.v.toBasis.constr_basis K _ i
  let B := A ∘ₗ P
  have be (i) : B (d.v i) = if i.val < k then A (d.v i) else 0 := by
    by_cases h : i.val < k <;> simp [B,pe,s,h]
  have rank : finrank K B.range ≤ k := by
    have inc : B.range ≤ (first d.v (min k n)).map A := by
      rw [range_eq_map,← d.v.toBasis.span_eq,Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      change B (d.v i) ∈ _
      rw [be]
      split
      · rename_i h
        exact ⟨d.v i,Submodule.subset_span ⟨i,lt_min h i.isLt,rfl⟩,rfl⟩
      exact Submodule.zero_mem _
    exact (Submodule.finrank_mono inc).trans ((Submodule.finrank_map_le _ _).trans
      ((dim d.v (min_le_right k n)).le.trans (min_le_left _ _)))
  let t (i : Fin n) := if i.val < k then 0 else d.σ i
  have residual (i) : (A-B).adjoint ((A-B) (d.v i)) = ((t i ^ 2 : ℝ) : K) • d.v i := by
    rw [LinearMap.sub_apply,be]
    by_cases h : i.val < k
    · simp [h,t]
    rw [ite_eq_right h,sub_zero,map_sub,LinearMap.sub_apply,gram]
    unfold B
    rw [adjoint_comp,comp_apply,gram,diagonal d.v P s pe,map_smul,pe]
    simp [s,t,h]
  let r := if h : k < n then d.σ ⟨k,h⟩ else 0
  have nn : 0 ≤ r := by unfold r; split; exact d.nn _; exact le_rfl
  have bound (i) : 0 ≤ t i ∧ t i ≤ r := by
    unfold t
    split
    · exact ⟨le_rfl,nn⟩
    rename_i h
    have hk := lt_of_le_of_lt (le_of_not_gt h) i.isLt
    rw [show r = d.σ ⟨k,hk⟩ by simp [r,hk]]
    exact ⟨d.nn i,d.anti (Fin.le_def.mpr (le_of_not_gt h))⟩
  have up : ‖(A-B).toContinuousLinearMap‖ ≤ r :=
    ContinuousLinearMap.opNorm_le_bound _ nn (upper d.v t residual nn bound)
  have hit : ‖(A-B).toContinuousLinearMap‖ = r := by
    refine le_antisymm up ?_
    unfold r
    split
    case isFalse => exact norm_nonneg _
    rename_i hk
    let i : Fin n := ⟨k,hk⟩
    have est := (A-B).toContinuousLinearMap.le_opNorm (d.v i)
    change ‖(A-B) (d.v i)‖ ≤ _ at est
    rw [LinearMap.sub_apply,be,ite_eq_right (show ¬ i.val < k from lt_irrefl _),
      sub_zero,attained,d.v.orthonormal.1,mul_one] at est
    exact est
  have lower (C : E →ₗ[K] F) (hc : finrank K C.range ≤ k) :
      r ≤ ‖(A-C).toContinuousLinearMap‖ := by
    unfold r
    split
    case isFalse => exact norm_nonneg _
    rename_i hk
    let L := first d.v (k+1)
    have ne : L ⊓ C.ker ≠ ⊥ := by
      intro eq
      have g := L.finrank_sup_add_finrank_inf_eq C.ker
      rw [eq,finrank_bot,show finrank K L = k+1 from dim d.v hk] at g
      have le := (L ⊔ C.ker : Submodule K E).finrank_le
      have rankNullity := C.finrank_range_add_finrank_ker
      omega
    obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    let w := (‖z‖ : K)⁻¹ • z
    have hw : w ∈ L ⊓ C.ker := Submodule.smul_mem _ _ hz
    have one : ‖w‖ = 1 := by simp [w,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
    have lo := (normResult d (Nat.zero_lt_of_lt hk)).2 ⟨k,hk⟩ w hw.1 one
    have est := (A-C).toContinuousLinearMap.le_opNorm w
    change ‖(A-C) w‖ ≤ _ at est
    rw [LinearMap.sub_apply,mem_ker.mp hw.2,sub_zero,one,mul_one] at est
    exact lo.trans est
  exact ⟨B,be,rank,hit,fun C hc => up.trans (lower C hc)⟩

lemma squareFactor {T U P : E →ₗ[K] E} (hp : P.IsPositive)
    (hu : U.adjoint ∘ₗ U = LinearMap.id) (eq : T = U ∘ₗ P) :
    T.adjoint ∘ₗ T = P ∘ₗ P := by
  rw [eq,adjoint_comp,hp.adjoint_eq,comp_assoc,← comp_assoc P U U.adjoint,hu,id_comp]

/-- lin.svd.polar.proof -/
theorem polar (T : E →ₗ[K] E) :
    ∃ U P : E →ₗ[K] E, P.IsPositive ∧ U.adjoint ∘ₗ U = LinearMap.id ∧ T = U ∘ₗ P ∧
      T.adjoint ∘ₗ T = P ∘ₗ P ∧
      (∀ Q : E →ₗ[K] E, Q.IsPositive → T.adjoint ∘ₗ T = Q ∘ₗ Q → P = Q) ∧
      ∀ V Q : E →ₗ[K] E, Q.IsPositive → V.adjoint ∘ₗ V = LinearMap.id →
        T = V ∘ₗ Q → P = Q ∧ (Function.Bijective T → U = V) := by
  obtain ⟨d,_⟩ := spectral T rfl rfl
  let P := d.v.toBasis.constr K (fun i => (d.σ i : K) • d.v i)
  have pe (i) : P (d.v i) = (d.σ i : K) • d.v i := d.v.toBasis.constr_basis K _ i
  have pos : P.IsPositive := by
    let s (i) := Real.sqrt (d.σ i)
    let R := d.v.toBasis.constr K (fun i => (s i : K) • d.v i)
    have re' (i) : R (d.v i) = (s i : K) • d.v i := d.v.toBasis.constr_basis K _ i
    have eq : P = R.adjoint ∘ₗ R := by
      rw [diagonal d.v R s re']
      apply d.v.toBasis.ext
      intro i
      change P (d.v i) = R (R (d.v i))
      rw [pe,re',map_smul,re',smul_smul,← ofReal_mul,← sq,Real.sq_sqrt (d.nn i)]
    rw [eq]
    exact R.isPositive_adjoint_comp_self
  let L := d.v.equiv d.u (Equiv.refl _)
  let U := L.toLinearEquiv.toLinearMap
  have unit : U.adjoint ∘ₗ U = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply byCoords d.v
    intro i
    rw [comp_apply,adjoint_inner_left,id_apply]
    exact L.inner_map_map _ _
  have fac : T = U ∘ₗ P := by
    apply d.v.toBasis.ext
    intro i
    change T (d.v i) = U (P (d.v i))
    rw [d.eqn i i rfl,pe,map_smul]
    exact congrArg ((d.σ i : K) • ·) (d.v.equiv_apply_basis d.u (Equiv.refl _) i).symm
  have root (Q : E →ₗ[K] E) (hq : Q.IsPositive) (e : T.adjoint ∘ₗ T = Q ∘ₗ Q) : P = Q := by
    let w := hq.isSymmetric.eigenvectorBasis rfl
    let b := hq.isSymmetric.eigenvalues rfl
    have qe (j) : Q (w j) = (b j : K) • w j := hq.isSymmetric.apply_eigenvectorBasis rfl j
    apply d.v.toBasis.ext
    intro i
    change P (d.v i) = Q (d.v i)
    apply byCoords w
    intro j
    have g := gram d i
    change (T.adjoint ∘ₗ T) (d.v i) = _ at g
    rw [e,comp_apply] at g
    have t := congrArg (fun z => ⟪z,w j⟫_K) g
    change ⟪Q (Q (d.v i)),w j⟫_K = ⟪((d.σ i ^ 2 : ℝ) : K) • d.v i,w j⟫_K at t
    rw [← adjoint_inner_right,← adjoint_inner_right,hq.adjoint_eq,qe,map_smul,qe,
      inner_smul_right,inner_smul_right,← mul_assoc,inner_smul_left,conj_ofReal,← ofReal_mul] at t
    rw [pe,inner_smul_left,conj_ofReal,← adjoint_inner_right,hq.adjoint_eq,qe,inner_smul_right]
    rcases mul_eq_mul_right_iff.mp t with h|h
    · have hsq := ofReal_injective h
      have nn : 0 ≤ b j := hq.nonneg_eigenvalues rfl j
      rw [show d.σ i = b j by nlinarith [d.nn i]]
    · simp [h]
  refine ⟨U,P,pos,unit,fac,squareFactor pos unit fac,root,?_⟩
  intro V Q hq hv eq
  have same := root Q hq (squareFactor hq hv eq)
  refine ⟨same,fun inv => ?_⟩
  rw [← same] at eq
  have inj : Function.Injective P := by
    intro x y h
    apply inv.1
    rw [fac,comp_apply,comp_apply,h]
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := LinearMap.surjective_of_injective inj x
  exact DFunLike.congr_fun (fac.symm.trans eq) y


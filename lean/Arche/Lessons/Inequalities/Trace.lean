import Mathlib
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
namespace Arche.Lessons.Inequalities.Trace
open Module LinearMap
open scoped InnerProductSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev ON (n : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  OrthonormalBasis (Fin n) ℂ H

private lemma layers (a : Fin n → ℝ) (ha : Antitone a) :
    ∃ d : Fin n → ℝ, (∀ i, ∑ k ∈ Ici i, d k = a i) ∧
      ∀ k, 0 ≤ d k ∨ (Iic k = univ ∧ d k = a k) := by
  let d := fun k => a k - if h : (Ioi k).Nonempty then a ((Ioi k).min' h) else 0
  refine ⟨d, ?_, ?_⟩
  · intro i
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      rw [← add_sum_Ioi_eq_sum_Ici]
      by_cases h : (Ioi i).Nonempty
      · let j := (Ioi i).min' h
        have hj : i < j := mem_Ioi.mp (min'_mem _ _)
        have eq : Ioi i = Ici j := by
          ext x
          exact ⟨fun hx => mem_Ici.mpr (min'_le _ _ hx), fun hx =>
            mem_Ioi.mpr (hj.trans_le (mem_Ici.mp hx))⟩
        rw [eq, ih j hj]
        simp only [d,dite_eq_left h,j,sub_add_cancel]
      · unfold d; rw [dite_eq_right h, sub_zero, sum_eq_zero (fun k hk => (h ⟨k,hk⟩).elim),add_zero]
  · intro k
    by_cases h : (Ioi k).Nonempty
    · left
      simpa only [d,dite_eq_left h,sub_nonneg] using ha (le_of_lt (mem_Ioi.mp (min'_mem _ h)))
    · right
      exact ⟨eq_univ_of_forall (fun i => mem_Iic.mpr (le_of_not_gt fun hi =>
        h ⟨i,mem_Ioi.mpr hi⟩)), by simp only [d,dite_eq_right h,sub_zero]⟩

private lemma swapLayers {R : Type*} [AddCommMonoid R] [Module ℝ R]
    (d : Fin n → ℝ) (x : Fin n → R) :
    ∑ k, d k • ∑ i ∈ Iic k, x i = ∑ i, (∑ k ∈ Ici i, d k) • x i := by
  simp_rw [smul_sum, sum_smul]
  have cut (s : Finset (Fin n)) (f : Fin n → R) :
      ∑ i ∈ s, f i = ∑ i, if i ∈ s then f i else 0 := by rw [sum_ite_mem,univ_inter]
  simp_rw [cut (Iic _), cut (Ici _), mem_Iic, mem_Ici]
  rw [sum_comm]

variable [FiniteDimensional ℂ H]
omit [FiniteDimensional ℂ H] in
private lemma tr (b : ON n H) (D : End ℂ H) :
    LinearMap.trace ℂ H D = ∑ i, ⟪b i, D (b i)⟫_ℂ := by
  rw [trace_eq_matrix_trace _ b.toBasis, Matrix.trace]
  simp [toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,b.repr_apply_apply]

omit [FiniteDimensional ℂ H] in
private lemma upper (A B : End ℂ H) (ha : A.IsSymmetric)
    (e f : ON n H) (a b : Fin n → ℝ) (da : Antitone a) (db : Antitone b)
    (ea : ∀ i, A (e i) = (a i : ℂ) • e i) (eb : ∀ i, B (f i) = (b i : ℂ) • f i) :
    LinearMap.trace ℂ H (A*B) ≤ ((∑ i, a i*b i : ℝ) : ℂ) := by
  let w := fun i j => ‖⟪f j,e i⟫_ℂ‖^2
  let x := fun i => ∑ j, b j * w i j
  have formula : LinearMap.trace ℂ H (A*B) = ((∑ i, a i*x i : ℝ) : ℂ) := by
    rw [tr e, Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    have expand : B (e i) = ∑ j, B ((f.repr (e i) j) • f j) := by rw [← map_sum,f.sum_repr]
    rw [mul_apply_eq_comp, ← ha, ea, inner_smul_left, Complex.conj_ofReal, Complex.ofReal_mul,
      expand, inner_sum]
    congr 1
    unfold x
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    rw [map_smul, eb, inner_smul_right, inner_smul_right, f.repr_apply_apply,
      ← inner_conj_symm (e i) (f j)]
    simp [w, Complex.sq_norm, ← Complex.mul_conj, mul_assoc, mul_comm]
  have total : ∑ i, x i = ∑ i, b i := by
    unfold x w
    rw [sum_comm]
    simp [← mul_sum,e.sum_sq_norm_inner_left]
  have pref (k : Fin n) : ∑ i ∈ Iic k, x i ≤ ∑ j ∈ Iic k, b j := by
    let y := fun j => ∑ i ∈ Iic k, w i j
    have cap (j) : y j ≤ 1 := by
      have h := sum_le_sum_of_subset_of_nonneg (subset_univ (Iic k))
        (f := fun i => w i j) (fun i _ _ => sq_nonneg _)
      simpa [w,y,e.sum_sq_norm_inner_left] using h
    have mass : ∑ j, y j = ((Iic k).card : ℝ) := by
      unfold y w
      rw [sum_comm]
      simp [f.sum_sq_norm_inner_right]
    have centered : ∑ j, (b j - b k) * y j ≤ ∑ j ∈ Iic k, (b j - b k) := by
      rw [← univ_inter (Iic k),← sum_ite_mem]
      apply sum_le_sum
      intro j _
      split
      · next h => exact mul_le_of_le_one_right (sub_nonneg.mpr (db (mem_Iic.mp h))) (cap j)
      · next h => exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (db (le_of_not_ge (mt mem_Iic.mpr h)))) (sum_nonneg fun _ _ => sq_nonneg _)
    have h : ∑ i ∈ Iic k, x i = ∑ j, b j * y j := by
      unfold x y
      rw [sum_comm]
      simp_rw [mul_sum]
    rw [h]
    simp only [sub_mul,sum_sub_distrib,← mul_sum,mass,sum_const,nsmul_eq_mul] at centered
    linarith
  obtain ⟨d,hd,hn⟩ := layers a da
  have bound : ∑ k, d k • ∑ i ∈ Iic k, x i ≤ ∑ k, d k • ∑ i ∈ Iic k, b i := by
    apply sum_le_sum
    intro k _
    rcases hn k with h|⟨h,_⟩
    · exact mul_le_mul_of_nonneg_left (pref k) h
    · rw [h,total]
  rw [swapLayers,swapLayers] at bound
  rw [formula]
  refine ⟨?_,rfl⟩
  simp only [Complex.ofReal_re]
  simpa [hd] using bound

/-- lin.inequalities.trace.proof (a) -/
theorem hermitian (A B : End ℂ H) (ha : A.IsSymmetric) (hb : B.IsSymmetric)
    (dim : finrank ℂ H = n) :
    ((∑ i, ha.eigenvalues dim i * hb.eigenvalues dim (Fin.rev i) : ℝ) : ℂ) ≤
      LinearMap.trace ℂ H (A*B) ∧ LinearMap.trace ℂ H (A*B) ≤
      ((∑ i, ha.eigenvalues dim i * hb.eigenvalues dim i : ℝ) : ℂ) := by
  have h := upper A (-B) ha (ha.eigenvectorBasis dim)
    ((hb.eigenvectorBasis dim).reindex Fin.revPerm) _ (fun i => -hb.eigenvalues dim i.rev)
    (ha.eigenvalues_antitone dim) (fun _ _ hij => neg_le_neg (hb.eigenvalues_antitone dim
      (Fin.rev_le_rev.mpr hij))) (ha.apply_eigenvectorBasis dim)
    (fun i => by simp [hb.apply_eigenvectorBasis dim])
  refine ⟨?_,upper A B ha _ _ _ _ (ha.eigenvalues_antitone dim) (hb.eigenvalues_antitone dim)
    (ha.apply_eigenvectorBasis dim) (hb.apply_eigenvectorBasis dim)⟩
  simpa [sum_neg_distrib] using h
-- Square SVD from the Gram operator, adapted from SingularValues.Existence.
private lemma svd (A : End ℂ H) (dim : finrank ℂ H = n) :
    ∃ (v u : ON n H) (s : Fin n → ℝ), Antitone s ∧ (∀ i, 0 ≤ s i) ∧
      ∀ i, A (v i) = (s i : ℂ) • u i := by
  classical
  let G := A.isSymmetric_adjoint_comp_self
  let v := G.eigenvectorBasis dim
  let s := fun i => ‖A (v i)‖
  have gram (i j) : ⟪A (v i), A (v j)⟫_ℂ =
      (G.eigenvalues dim i : ℂ) * ⟪v i,v j⟫_ℂ := by
    rw [← adjoint_inner_left, ← LinearMap.comp_apply, show (A.adjoint ∘ₗ A) (v i) =
      (G.eigenvalues dim i : ℂ) • v i from G.apply_eigenvectorBasis dim i,
      inner_smul_left, Complex.conj_ofReal]
  have sq (i) : s i ^ 2 = G.eigenvalues dim i := by
    apply Complex.ofReal_injective
    simpa [s,inner_self_eq_norm_sq_to_K, v.orthonormal.1] using gram i i
  let w := fun i => (s i : ℂ)⁻¹ • A (v i)
  have on : Orthonormal ℂ (({i | s i ≠ 0} : Set (Fin n)).domRestrict w) := by
    constructor
    · intro i
      change ‖(s i.val : ℂ)⁻¹ • A (v i.val)‖ = 1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ s i.val from norm_nonneg _)]
      exact inv_mul_cancel₀ i.property
    · intro i j hij
      simp [Set.domRestrict,w,inner_smul_left,inner_smul_right,gram,
        v.orthonormal.2 (show i.val ≠ j.val from fun e => hij (Subtype.ext e))]
  obtain ⟨u,hu⟩ := on.exists_orthonormalBasis_extension_of_card_eq (by simpa)
  refine ⟨v,u,s,fun i j h => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,
    fun i => norm_nonneg _,?_⟩
  · change s j ^ 2 ≤ s i ^ 2
    rw [sq,sq]
    exact G.eigenvalues_antitone dim h
  · intro i
    by_cases hz : s i = 0
    · simp [hz,norm_eq_zero.mp hz]
    rw [hu i hz]
    exact (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hz) _).symm

omit [FiniteDimensional ℂ H] in
private def layer (v u : ON n H) (k : Fin n) : End ℂ H :=
  v.toBasis.constr ℂ (fun i => if i ≤ k then u i else 0)

omit [FiniteDimensional ℂ H] in
private lemma acts (v u : ON n H) (k i : Fin n) :
    layer v u k (v i) = if i ≤ k then u i else 0 := by
  exact v.toBasis.constr_basis ℂ _ i

omit [FiniteDimensional ℂ H] in
private lemma contract (v u : ON n H) (k : Fin n) (x : H) :
    ‖layer v u k x‖ ≤ ‖x‖ := by
  have coord (i) : ⟪u i,layer v u k x⟫_ℂ = if i ≤ k then ⟪v i,x⟫_ℂ else 0 := by
    conv_lhs => rw [← v.sum_repr x,map_sum,inner_sum]
    rw [sum_eq_single i]
    · rw [map_smul,acts,inner_smul_right,v.repr_apply_apply]
      split <;> simp
    · intro j _ h
      rw [map_smul,acts,inner_smul_right]
      split <;> simp [u.orthonormal.2 h.symm]
    · simp
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← u.sum_sq_norm_inner_right,
    ← v.sum_sq_norm_inner_right x]
  apply sum_le_sum
  intro i _
  rw [coord]
  split <;> simp

omit [FiniteDimensional ℂ H] in
private lemma oneSide (v u w z : ON n H) (k l : Fin n) :
    ‖LinearMap.trace ℂ H (layer v u k * layer w z l)‖ ≤ ((Iic k).card : ℝ) := by
  rw [LinearMap.trace_mul_comm,tr v]
  simp_rw [mul_apply_eq_comp,acts,apply_ite (layer w z l),map_zero,apply_ite (inner ℂ (v _)),inner_zero_right]
  rw [← sum_filter,show univ.filter (fun i => i ≤ k) = Iic k by ext; simp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Iic k, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      exact (norm_inner_le_norm _ _).trans (by simpa using contract w z l (u i))
    _ = _ := by simp

omit [FiniteDimensional ℂ H] in
private lemma expand (A : End ℂ H) (v u : ON n H) (s d : Fin n → ℝ)
    (act : ∀ i, A (v i) = (s i : ℂ) • u i) (hd : ∀ i, ∑ k ∈ Ici i, d k = s i) :
    A = ∑ k, d k • layer v u k := by
  apply v.toBasis.ext
  intro i
  rw [v.coe_toBasis, act, Complex.coe_smul, ← hd, sum_smul, LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply,acts,smul_ite,smul_zero]
  rw [← sum_filter,show univ.filter (fun k => i ≤ k) = Ici i by ext; simp]

private lemma differences (s : Fin n → ℝ) (hs : Antitone s) (p : ∀ i, 0 ≤ s i) :
    ∃ d : Fin n → ℝ, (∀ i, ∑ k ∈ Ici i, d k = s i) ∧ ∀ k, 0 ≤ d k := by
  obtain ⟨d,h,q⟩ := layers s hs
  exact ⟨d,h,fun k => (q k).elim id (fun e => e.2.symm ▸ p k)⟩

/-- lin.inequalities.trace.proof (b). Both decreasing singular lists are constructed. -/
theorem singular (A B : End ℂ H) (dim : finrank ℂ H = n) :
    ∃ (v u w z : ON n H) (s t : Fin n → ℝ),
      Antitone s ∧ Antitone t ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ t i) ∧
      (∀ i, A (v i) = (s i : ℂ) • u i) ∧ (∀ i, B (w i) = (t i : ℂ) • z i) ∧
      ‖LinearMap.trace ℂ H (A*B)‖ ≤ ∑ i, s i*t i := by
  obtain ⟨v,u,s,hs,ps,ea⟩ := svd A dim
  obtain ⟨w,z,t,ht,pt,eb⟩ := svd B dim
  refine ⟨v,u,w,z,s,t,hs,ht,ps,pt,ea,eb,?_⟩
  have count (k l : Fin n) : ‖LinearMap.trace ℂ H (layer v u k * layer w z l)‖ ≤
      ∑ i ∈ Iic l, if i ≤ k then (1:ℝ) else 0 := by
    rw [← sum_filter]
    rcases le_total k l with h|h
    · rw [show (Iic l).filter (fun i => i ≤ k) = Iic k by
            ext; simp; exact (fun e => e.trans h)]
      simpa using oneSide v u w z k l
    · rw [filter_true_of_mem (fun i hi => (mem_Iic.mp hi).trans h),LinearMap.trace_mul_comm]
      simpa using oneSide w z v u l k
  obtain ⟨d,hd,pd⟩ := differences s hs ps
  obtain ⟨c,hc,pc⟩ := differences t ht pt
  rw [expand A v u s d ea hd, expand B w z t c eb hc]
  simp_rw [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,
    map_smul_of_tower]
  refine (norm_sum_le _ _).trans ?_
  have final := swapLayers d t
  simp only [hd,smul_eq_mul] at final
  rw [← final]
  apply sum_le_sum
  intro k _
  refine (norm_sum_le _ _).trans ?_
  let x := fun i => if i ≤ k then (1:ℝ) else 0
  have total : ∑ l, c l • ∑ i ∈ Iic l, x i = ∑ i ∈ Iic k, t i := by
    rw [swapLayers]
    simp [hc,x,mul_ite,← sum_filter,show univ.filter (fun i => i ≤ k) = Iic k by ext; simp]
  rw [← total,mul_sum]
  apply sum_le_sum
  intro l _
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pd k),
    abs_of_nonneg (pc l)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (count k l) (pc l)) (pd k)

/-- lin.inequalities.trace.proof, both bounds for Hermitian operators and the singular bound. -/
theorem bounds (A B : End ℂ H) (dim : finrank ℂ H = n) :
    (∀ (ha : A.IsSymmetric) (hb : B.IsSymmetric),
    ((∑ i, ha.eigenvalues dim i * hb.eigenvalues dim (Fin.rev i) : ℝ) : ℂ) ≤
      LinearMap.trace ℂ H (A*B) ∧ LinearMap.trace ℂ H (A*B) ≤
      ((∑ i, ha.eigenvalues dim i * hb.eigenvalues dim i : ℝ) : ℂ)) ∧
    ∃ (v u w z : ON n H) (s t : Fin n → ℝ),
      Antitone s ∧ Antitone t ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ t i) ∧
      (∀ i, A (v i) = (s i : ℂ) • u i) ∧ (∀ i, B (w i) = (t i : ℂ) • z i) ∧
      ‖LinearMap.trace ℂ H (A*B)‖ ≤ ∑ i, s i*t i :=
  ⟨fun ha hb => hermitian A B ha hb dim, singular A B dim⟩
end Arche.Lessons.Inequalities.Trace


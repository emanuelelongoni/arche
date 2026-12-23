import Mathlib
open Matrix RCLike
open scoped InnerProductSpace Matrix ComplexOrder
namespace Arche.Lessons.SingularValues.Hadamard
noncomputable section
variable {K : Type*} [RCLike K] {n : ℕ}
abbrev Sq (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K
def colV (A : Sq K n) (j : Fin n) : EuclideanSpace K (Fin n) :=
  WithLp.toLp 2 fun i => A i j

def Perp (A : Sq K n) := Pairwise fun i j => ⟪colV A i, colV A j⟫_K = 0

def Bound (A : Sq K n) := ‖A.det‖ ≤ ∏ j, ‖colV A j‖

lemma entry (A : Sq K n) (i j : Fin n) :
    (Aᴴ * A) i j = ⟪colV A i,colV A j⟫_K := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

lemma modulus (A : Sq K n) : (Aᴴ * A).det = (↑‖A.det‖ : K)^2 := by
  rw [det_mul, det_conjTranspose, star_def, RCLike.conj_mul]

lemma perpendicular (A : Sq K n) (h : Perp A) : ‖A.det‖ = ∏ j, ‖colV A j‖ := by
  have diag : Aᴴ * A = diagonal (fun j => (↑‖colV A j‖ : K)^2) := by
    ext i j
    rw [entry, diagonal_apply]
    split
    · subst j
      exact inner_self_eq_norm_sq_to_K _
    · exact h (by assumption)
  have e := modulus A
  rw [diag, det_diagonal, Finset.prod_pow, ← ofReal_prod, ← ofReal_pow,
    ← ofReal_pow, ofReal_inj] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg _)).mp e.symm

/-- lin.svd.hadamard.proof-by-perpendicular-parts -/
theorem heights (A : Sq K n) :
    Bound A ∧ (Perp A → ‖A.det‖ = ∏ j, ‖colV A j‖) := by
  have step1 := perpendicular (K := K) (n := n)
  let S (j : Fin n) := Submodule.span K (colV A '' Set.Iio j)
  choose c hc b hb splitCol using fun j =>
    Submodule.exists_add_mem_mem_orthogonal (K := S j) (colV A j)
  let B : Sq K n := of fun i j => b j i
  let D (k : ℕ) : Sq K n := of fun i j => if j.val < k then A i j else B i j
  have same (k : ℕ) (hk : k ≤ n) : (D k).det = B.det := by
    induction k with
    | zero => simp [D, show (of fun i j => B i j) = B from rfl]
    | succ k ih =>
      let j : Fin n := ⟨k,hk⟩
      have vanish : ((D k).updateCol j (c j).ofLp).det = 0 := by
        refine Submodule.span_induction (p := fun x _ => ((D k).updateCol j x.ofLp).det = 0) ?_ ?_ ?_ ?_ (hc j)
        · intro x hx
          obtain ⟨i,hi,rfl⟩ := hx
          change i.val < k at hi
          have e : (colV A i).ofLp = fun r => D k r i := by
            funext r
            simp [D,hi,colV]
          rw [e]
          exact det_updateCol_eq_zero (show i < j from hi).ne
        · exact det_eq_zero_of_column_eq_zero j (by simp)
        · intro x y _ _ u v; rw [WithLp.ofLp_add,det_updateCol_add,u,v,add_zero]
        · intro a x _ u; rw [WithLp.ofLp_smul,det_updateCol_smul,u,mul_zero]
      have prev : (D k).updateCol j (b j).ofLp = D k := by
        ext r s
        by_cases e : s = j
        · subst s
          simp [D,j,B]
        · simp [e]
      have next : D (k+1) = (D k).updateCol j (colV A j).ofLp := by
        ext r s
        by_cases e : s = j
        · subst s
          simp [D,j,colV]
        · have ne : s.val ≠ k := fun h => e (Fin.ext h)
          simp [e,D,show s.val < k+1 ↔ s.val < k by omega]
      rw [next,splitCol,WithLp.ofLp_add,det_updateCol_add,vanish,zero_add,prev,ih (by omega)]
  have unchanged : A.det = B.det := by
    have e : D n = A := by ext i j; simp [D,j.isLt]
    simpa [e] using same n le_rfl
  have earlier {i j : Fin n} (h : i < j) : b i ∈ S j := by
    have u : colV A i ∈ S j := Submodule.subset_span ⟨i,h,rfl⟩
    have incl : S i ≤ S j := Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h.le))
    rw [splitCol] at u
    simpa using (S j).sub_mem u (incl (hc i))
  have ortho : Perp B := by
    intro i j h
    rcases lt_or_gt_of_ne h with e|e
    · exact hb j _ (earlier e)
    · exact inner_eq_zero_symm.mp (hb i _ (earlier e))
  have shorter (j : Fin n) : ‖b j‖ ≤ ‖colV A j‖ := by
    have e := norm_add_sq (𝕜 := K) (c j) (b j)
    rw [hb j _ (hc j), ← splitCol] at e
    simp at e
    nlinarith [sq_nonneg ‖c j‖,norm_nonneg (colV A j)]
  refine ⟨?_,step1 A⟩
  unfold Bound
  rw [unchanged,step1 B ortho]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => shorter j)


/-- lin.svd.hadamard.proof-by-the-inequality-of-means -/
theorem means (A : Sq K n) :
    Bound A ∧ (Perp A → ‖A.det‖ = ∏ j, ‖colV A j‖) := by
  have scale : (∀ C : Sq K n, (∀ j, ‖colV C j‖ = 1) → ‖C.det‖ ≤ 1) → Bound A := by
    intro unit
    unfold Bound
    by_cases z : ∃ j, colV A j = 0
    · obtain ⟨j,h⟩ := z
      have zero : ∀ i, A i j = 0 := fun i => congrArg
        (fun v : EuclideanSpace K (Fin n) => v i) h
      rw [det_eq_zero_of_column_eq_zero j zero, norm_zero,
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h])]
    push Not at z
    let r (j : Fin n) := (↑‖colV A j‖ : K)
    have nz (j) : r j ≠ 0 := by simp [r,z j]
    let C : Sq K n := of fun i j => (r j)⁻¹ * A i j
    have u (j) : ‖colV C j‖ = 1 := by
      change ‖(r j)⁻¹ • colV A j‖ = 1
      rw [norm_smul,norm_inv]
      simp [r,z j]
    have e : A = of fun i j => r j * C i j := by
      ext i j
      simp [C,nz]
    have d : A.det = (∏ j, r j) * C.det := congrArg Matrix.det e |>.trans (det_mul_row r C)
    rw [d,norm_mul,norm_prod]
    simpa [r,norm_ofReal] using mul_le_mul_of_nonneg_left (unit C u)
      (Finset.prod_nonneg (s := Finset.univ) fun j _ => norm_nonneg (r j))
  have unit (C : Sq K n) (u : ∀ j, ‖colV C j‖ = 1) : ‖C.det‖ ≤ 1 := by
    cases n with
    | zero => simp
    | succ k =>
      have ps := posSemidef_conjTranspose_mul_self C
      let l := ps.isHermitian.eigenvalues
      have nn (i) : 0 ≤ l i := ps.eigenvalues_nonneg i
      have tr := ps.isHermitian.trace_eq_sum_eigenvalues
      have total : ∑ i, l i = (↑(k+1 : ℕ) : ℝ) := by
        apply (ofReal_inj (K := K)).mp
        rw [ofReal_sum, ← tr]
        simp [trace,entry,inner_self_eq_norm_sq_to_K,u]
      have hp : (0 : ℝ) < ↑(k+1 : ℕ) := by positivity
      have am := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) l
        (by simp) (by simp; positivity) (fun i _ => nn i)
      have bound : ∏ i, l i ≤ 1 := by
        apply (Real.rpow_le_rpow_iff (Finset.prod_nonneg fun i _ => nn i)
          zero_le_one (inv_pos.mpr hp)).mp
        simpa [total,div_self hp.ne',show (↑k : ℝ)+1 ≠ 0 by positivity] using am
      have e := ps.isHermitian.det_eq_prod_eigenvalues
      rw [modulus, ← ofReal_pow, ← ofReal_prod, ofReal_inj] at e
      nlinarith [show ‖C.det‖^2 ≤ 1 from e.le.trans bound]
  exact ⟨scale unit,perpendicular A⟩


def Box (A : Sq ℝ n) := ∀ i j, |A i j| ≤ 1
def Maximum (n : ℕ) (d : ℝ) :=
  (∀ A : Sq ℝ n, Box A → A.det ≤ d) ∧ ∃ A : Sq ℝ n, Box A ∧ A.det = d

lemma boxBound (A : Sq ℝ n) (h : Box A) : |A.det| ≤ (Real.sqrt n)^n := by
  have length (j) : ‖colV A j‖ ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ)^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
      _ = _ := by simp
  refine (heights A).1.trans ?_
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => norm_nonneg (colV A j))
    (fun j _ => length j)

lemma four : Maximum 4 16 := by
  constructor
  · intro A h
    have e := boxBound A h
    norm_num [show Real.sqrt 4 = 2 by norm_num] at e
    exact (le_abs_self _).trans e
  let H : Sq ℝ 4 := !![1,1,1,1;1,-1,1,-1;1,1,-1,-1;1,-1,-1,1]
  have box : Box H := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [H]
  have perp : Perp H := by
    intro i j ne
    rw [← entry]
    fin_cases i <;> fin_cases j <;> first | contradiction |
      norm_num [H, Matrix.mul_apply,Fin.sum_univ_succ]
  have len (j) : ‖colV H j‖ = 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases j <;> norm_num [colV,H,Fin.sum_univ_succ]
  have e := (heights H).2 perp
  norm_num [len] at e
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 16) |>.mp e with pos|neg
  · exact ⟨H,box,pos⟩
  refine ⟨H.submatrix (Equiv.swap 0 1) id, fun i j => box _ _, ?_⟩
  rw [det_permute,neg,Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
  norm_num

def Sign (x : ℝ) := x = 1 ∨ x = -1

lemma vertex (n : ℕ) : ∃ A : Sq ℝ n, Box A ∧ (∀ i j, Sign (A i j)) ∧
    ∀ B : Sq ℝ n, Box B → B.det ≤ A.det := by
  let S := Set.Icc (fun _ _ : Fin n => (-1:ℝ)) (fun _ _ => (1:ℝ))
  have mem (A : Sq ℝ n) : A ∈ S ↔ Box A := by
    constructor
    · exact fun h i j => abs_le.mpr ⟨h.1 i j,h.2 i j⟩
    · exact fun h => ⟨fun i j => (abs_le.mp (h i j)).1,fun i j => (abs_le.mp (h i j)).2⟩
  have cont : Continuous (fun A : Fin n → Fin n → ℝ => (of A).det) :=
    Continuous.matrix_det (continuous_matrix fun i j => by simp; fun_prop)
  obtain ⟨M,hm,maxm⟩ := (show IsCompact S from isCompact_Icc).exists_isMaxOn
    ⟨0,(mem 0).mpr (by intro i j; simp)⟩ cont.continuousOn
  have stage (s : Finset (Fin n × Fin n)) : ∃ A : Sq ℝ n, Box A ∧
      (∀ p ∈ s, Sign (A p.1 p.2)) ∧ (of M).det ≤ A.det := by
    induction s using Finset.induction_on with
    | empty => exact ⟨of M,(mem _).mp hm,by simp,le_rfl⟩
    | @insert p s _ ih =>
      obtain ⟨A,ha,hs,hd⟩ := ih
      obtain ⟨i,j⟩ := p
      let v : Fin n → ℝ := Pi.single j 1
      let d := (A.updateRow i v).det
      obtain ⟨t,ht,inc⟩ : ∃ t, Sign t ∧ 0 ≤ (t - A i j) * d := by
        rcases le_total 0 d with h|h
        · exact ⟨1,Or.inl rfl,mul_nonneg (sub_nonneg.mpr (abs_le.mp (ha i j)).2) h⟩
        · exact ⟨-1,Or.inr rfl,mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (abs_le.mp (ha i j)).1) h⟩
      let B := A.updateRow i (A i + (t - A i j) • v)
      have val (r s) : B r s = if r = i ∧ s = j then t else A r s := by
        by_cases e : r = i
        · subst r
          by_cases f : s = j <;> simp [B,v,f]
        · simp [B,e]
      refine ⟨B,?_,?_,?_⟩
      · intro r s
        rw [val]
        split
        · rcases ht with e|e <;> simp [e]
        · exact ha r s
      · intro p hp
        rw [val]
        split
        · exact ht
        · exact hs p (Finset.mem_of_mem_insert_of_ne hp (by rintro rfl; simp_all))
      · unfold B
        rw [det_updateRow_add,updateRow_eq_self,det_updateRow_smul]
        exact hd.trans (le_add_of_nonneg_right inc)
  obtain ⟨A,ha,hs,hd⟩ := stage Finset.univ
  exact ⟨A,ha,fun i j => hs (i,j) (Finset.mem_univ _),
    fun B h => le_trans (maxm ((mem B).mpr h)) hd⟩

lemma parity (A : Sq ℝ 3) (h : ∀ i j, Sign (A i j)) : ∃ k : ℤ, A.det = 4 * k := by
  let B := A.updateRow 1 (A 1 + A 0)
  let C := B.updateRow 2 (B 2 + B 0)
  have same : C.det = A.det := by
    unfold C
    rw [det_updateRow_add_self _ (by decide : (2 : Fin 3) ≠ 0)]
    exact det_updateRow_add_self _ (by decide : (1 : Fin 3) ≠ 0)
  have row0 (j) : ∃ z : ℤ, C 0 j = z := by
    simp [C,B]
    rcases h 0 j with e|e
    · exact ⟨1,by simp [e]⟩
    · exact ⟨-1,by simp [e]⟩
  have even (i j : Fin 3) (hi : i ≠ 0) : ∃ z : ℤ, C i j = 2 * z := by
    have e : C i j = A i j + A 0 j := by
      fin_cases i <;> first | contradiction | simp [C,B]
    rw [e]
    rcases h i j with u|u <;> rcases h 0 j with v|v
    · exact ⟨1,by norm_num [u,v]⟩
    · exact ⟨0,by norm_num [u,v]⟩
    · exact ⟨0,by norm_num [u,v]⟩
    · exact ⟨-1,by norm_num [u,v]⟩
  choose x hx using row0
  choose y hy using fun j => even 1 j (by decide)
  choose z hz using fun j => even 2 j (by decide)
  refine ⟨(!![x 0,x 1,x 2;y 0,y 1,y 2;z 0,z 1,z 2] : Sq ℤ 3).det,?_⟩
  rw [← same]
  simp [det_fin_three,hx,hy,hz]
  ring

/-- x.lin.svd.largest-determinant.solution -/
theorem largest : Maximum 4 16 ∧ Maximum 3 4 := by
  refine ⟨four,?_,?_⟩
  · intro B hb
    obtain ⟨A,ha,hs,hm⟩ := vertex 3
    apply (hm B hb).trans
    obtain ⟨k,hk⟩ := parity A hs
    have bound := (le_abs_self _).trans (boxBound A ha)
    norm_num at bound
    have lt : Real.sqrt 3 ^ 3 < 6 := by
      have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
      rw [pow_succ,e]
      nlinarith
    have small : (k : ℝ) < 2 := by linarith
    have one : k ≤ 1 := Int.le_of_lt_add_one (by exact_mod_cast small)
    linarith [show (k : ℝ) ≤ 1 by exact_mod_cast one]
  · refine ⟨!![1,1,1;1,-1,1;1,1,-1],?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num
    · norm_num [det_fin_three]

end
end Arche.Lessons.SingularValues.Hadamard

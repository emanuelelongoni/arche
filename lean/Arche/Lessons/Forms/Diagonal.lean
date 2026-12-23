import Mathlib
import Arche.Lessons.Forms.Basics

noncomputable section
namespace Arche.Lessons.Forms.Diagonal
open Module Basics Matrix
universe u
variable {K : Type*} [Field K] {V : Type u} [AddCommGroup V] [Module K V]

private lemma construct (two : (2 : K) ≠ 0) (n : ℕ) :
    ∀ {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E],
    finrank K E = n → ∀ b : LinearMap.BilinForm K E, (∀ x y, b x y = b y x) →
    ∃ (I : Type) (_ : Fintype I) (a : Basis I K E), ∀ i j, i ≠ j → b (a i) (a j) = 0 := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ dim b sym
    by_cases zero : ∀ x, b x x = 0
    · refine ⟨_,inferInstance,Module.finBasis K E,fun i j _ => ?_⟩
      exact ((polarFormula (W := E) b two sym (fun _ => 0) zero).1 _ _).trans (by simp)
    push Not at zero
    obtain ⟨e,he⟩ := zero
    have ne : e ≠ 0 := by rintro rfl; simp at he
    let U := K ∙ e
    have mem : e ∈ U := Submodule.mem_span_singleton_self e
    have reg : regular b U := by
      intro x hx h
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
      have z := h e mem
      simp [he] at z
      simp [z]
    let W := perp b U
    have split := (splitSpace b U reg).1
    have lt : finrank K W < n := by
      rw [← dim]
      apply Submodule.finrank_lt
      intro eq
      exact he ((show e ∈ W by simp [eq]) e mem)
    obtain ⟨I,fi,a,ha⟩ := ih _ lt rfl (b.restrict W) (fun x y => sym x y)
    let line : Basis Unit K U := (Basis.singleton Unit K).map
      (LinearEquiv.toSpanNonzeroSingleton K E e ne)
    let c := (line.prod a).map (Submodule.prodEquivOfIsCompl U W split)
    have l (i : Unit) : c (.inl i) = (line i : E) := by simp [c,Basis.prod_apply]
    have r (i : I) : c (.inr i) = (a i : E) := by simp [c,Basis.prod_apply]
    refine ⟨Unit ⊕ I, inferInstance,c,?_⟩
    rintro (i|i) (j|j) hij
    · exact (hij (by cases i; cases j; rfl)).elim
    · rw [l,r,sym]; exact (a j).property _ (line i).property
    · rw [l,r]; exact (a i).property _ (line j).property
    · rw [r,r]; exact ha i j (fun h => hij (congrArg Sum.inr h))

/-- lin.forms.diagonal.proof. Split a line and expand both arguments in the resulting basis. -/
theorem orthogonal [FiniteDimensional K V] (two : (2 : K) ≠ 0)
    (b : LinearMap.BilinForm K V) (sym : ∀ x y, b x y = b y x) :
    ∃ a : Basis (Fin (finrank K V)) K V, (∀ i j, i ≠ j → b (a i) (a j) = 0) ∧
      ∀ x, b x x = ∑ i, b (a i) (a i) * (a.repr x i)^2 := by
  obtain ⟨I,fi,c,h⟩ := construct two _ rfl b sym
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis c).symm
  let a := c.reindex e
  have off (i j) (ne : i ≠ j) : b (a i) (a j) = 0 := by
    simpa [a] using h _ _ (e.symm.injective.ne ne)
  refine ⟨a,off,fun x => ?_⟩
  conv_lhs => rw [← a.sum_repr x]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ ne; simp [off j i ne]
  · simp

variable {n : ℕ}
lemma gram (A P : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (Pᵀ * A * P) i j = A.toBilin' (P.col i) (P.col j) := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Matrix.toBilin'_apply']
  simp [dotProduct,Matrix.mul_apply,mulVec, col]

/-- lin.forms.diagonal.proof in matrix coordinates. -/
theorem congruence (two : (2 : K) ≠ 0) (A : Matrix (Fin n) (Fin n) K) (h : A.IsSymm) :
    ∃ P : Matrix (Fin n) (Fin n) K, IsUnit P ∧ ∃ d, Pᵀ * A * P = diagonal d := by
  have sym (x y) : A.toBilin' x y = A.toBilin' y x := by
    rw [toBilin'_apply',toBilin'_apply',dotProduct_mulVec,← mulVec_transpose,
      h.eq,dotProduct_comm]
  obtain ⟨c,hc,_⟩ := orthogonal two A.toBilin' sym
  let a := c.reindex (finCongr (by simp : finrank K (Fin n → K) = n))
  let e := Pi.basisFun K (Fin n)
  let P := e.toMatrix a
  have unit : IsUnit P := by
    refine ⟨⟨P,a.toMatrix e,?_,?_⟩,rfl⟩ <;>
    rw [show P = e.toMatrix a from rfl, Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self]
  refine ⟨P,unit,fun i => A.toBilin' (a i) (a i),?_⟩
  have colP (i) : P.col i = a i := by ext; simp [P,e,col,Basis.toMatrix_apply]
  ext i j
  rw [gram,colP,colP,diagonal_apply]
  split
  · subst j; rfl
  · rename_i ne; simp only [a,Basis.reindex_apply]; exact hc _ _ (Equiv.injective _ |>.ne ne)


abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
def positive (A : Mat n) := ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x

lemma entries {A P : Mat n} {d : Fin n → ℝ} (pos : positive A) (unit : IsUnit P)
    (eq : Pᵀ * A * P = diagonal d) (i : Fin n) : 0 < d i := by
  have ne : P.col i ≠ 0 := by
    intro z
    have h : P *ᵥ Pi.single i 1 = P *ᵥ 0 := by
      simpa [Matrix.col] using z
    have := congrFun (mulVec_injective_of_isUnit unit h) i
    simp at this
  have e := congrArg (fun M : Mat n => M i i) eq
  rw [gram,toBilin'_apply',diagonal_apply_eq] at e
  exact e ▸ pos _ ne

lemma unitOfGram {P A : Mat n} (e : Pᵀ * A * P = 1) : IsUnit P := by
  have h := congrArg Matrix.det e
  rw [det_mul,det_one] at h
  exact (isUnit_iff_isUnit_det P).mpr (isUnit_of_mul_isUnit_right (h.symm ▸ isUnit_one))

/-- x.lin.forms.two-at-once.solution (a). Whiten A and rotate the second form. -/
theorem simultaneous (A B : Mat n) (ha : A.IsSymm) (hb : B.IsSymm) (pos : positive A) :
    ∃ P : Mat n, IsUnit P ∧ Pᵀ * A * P = 1 ∧ ∃ d, Pᵀ * B * P = diagonal d := by
  obtain ⟨P,hp,d,hd⟩ := congruence (by norm_num) A ha
  have dp := entries pos hp hd
  let D := diagonal fun i => (Real.sqrt (d i))⁻¹
  let S := P * D
  have white : Sᵀ * A * S = 1 := by
    change (P * D)ᵀ * A * (P * D) = 1
    rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Dᵀ,Matrix.mul_assoc Dᵀ,hd]
    simp only [D,diagonal_transpose,diagonal_mul_diagonal]
    apply diagonal_eq_one.mpr
    funext i
    simp only [Pi.one_apply]
    have h := Real.sq_sqrt (dp i).le
    have ne := (Real.sqrt_pos.mpr (dp i)).ne'
    field_simp
    nlinarith
  have herm : (Sᵀ * B * S).IsHermitian := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,transpose_mul,transpose_mul Sᵀ B,
      transpose_transpose,hb.eq,Matrix.mul_assoc]
  let Q : Mat n := herm.eigenvectorUnitary
  have ortho : Qᵀ * Q = 1 := by
    simpa [Q,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      herm.eigenvectorUnitary.property.1
  have rot : Qᵀ * (Sᵀ * B * S) * Q = diagonal (RCLike.ofReal ∘ herm.eigenvalues) := by
    simpa [Q,Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using herm.conjStarAlgAut_star_eigenvectorUnitary
  have changeBasis (C : Mat n) : (S*Q)ᵀ * C * (S*Q) = Qᵀ * (Sᵀ * C * S) * Q := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  have iden : (S*Q)ᵀ * A * (S*Q) = 1 := by rw [changeBasis,white,mul_one,ortho]
  exact ⟨_,unitOfGram iden,iden,_,(changeBasis B).trans rot⟩

/-- x.lin.forms.two-at-once.solution (b). Squaring the diagonal conjugate of the quarter turn. -/
theorem quarterTurn :
    let A : Mat 2 := !![1,0;0,-1]
    let B : Mat 2 := !![0,1;1,0]
    ¬ ∃ (P : Mat 2) (d e : Fin 2 → ℝ), IsUnit P ∧ Pᵀ * A * P = diagonal d ∧
      Pᵀ * ((2:ℝ)⁻¹ • B) * P = diagonal e := by
  intro A B
  rintro ⟨P,d,e,hp,hD,hE⟩
  have scaled : Pᵀ * B * P = diagonal (fun i => 2 * e i) := by
    have h := congrArg (fun M : Mat 2 => (2 : ℝ) • M) hE
    change Pᵀ * B * P = diagonal ((2 : ℝ) • e)
    simpa [Matrix.mul_smul,Matrix.smul_mul,smul_smul,← diagonal_smul] using h
  let J : Mat 2 := !![0,1;-1,0]
  have aj : A * J = B := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,J,B,Matrix.mul_apply,Fin.sum_univ_two]
  have jj : J * J = -1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [J,Matrix.mul_apply,Fin.sum_univ_two]
  have h := (isUnit_iff_isUnit_det P).mp hp
  have u : IsUnit (diagonal d) := by
    rw [← hD,isUnit_iff_isUnit_det,det_mul,det_mul,det_transpose]
    exact (h.mul (by norm_num [A,det_fin_two])).mul h
  let R := P⁻¹ * (J * P)
  have rel : diagonal d * R = diagonal (fun i => 2 * e i) := by
    unfold R
    rw [← hD,Matrix.mul_assoc,P.mul_nonsing_inv_cancel_left _ h,← Matrix.mul_assoc,
      Matrix.mul_assoc Pᵀ A J,aj,scaled]
  have diag : R = diagonal (fun i => Ring.inverse d i * (2 * e i)) := by
    have t := congrArg (fun M : Mat 2 => (diagonal d)⁻¹ * M) rel
    rwa [nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp u),
      inv_diagonal,diagonal_mul_diagonal] at t
  have sq : R * R = -1 := by
    unfold R
    rw [Matrix.mul_assoc, Matrix.mul_assoc J, P.mul_nonsing_inv_cancel_left _ h,
      ← Matrix.mul_assoc J,jj,neg_mul,one_mul,mul_neg,nonsing_inv_mul _ h]
  rw [diag,diagonal_mul_diagonal] at sq
  have bad := congrArg (fun M : Mat 2 => M 0 0) sq
  simp only [diagonal_apply_eq,Matrix.neg_apply,Matrix.one_apply_eq] at bad
  nlinarith [sq_nonneg (Ring.inverse d 0 * (2 * e 0))]


/-- lin.forms.diagonal.proof, both the basis and the matrix assertions. -/
theorem diagonalisation [FiniteDimensional K V] (two : (2 : K) ≠ 0) :
    (∀ b : LinearMap.BilinForm K V, (∀ x y, b x y = b y x) →
      ∃ a : Basis (Fin (finrank K V)) K V, (∀ i j, i ≠ j → b (a i) (a j) = 0) ∧
        ∀ x, b x x = ∑ i, b (a i) (a i) * (a.repr x i)^2) ∧
    (∀ A : Matrix (Fin n) (Fin n) K, A.IsSymm →
      ∃ P : Matrix (Fin n) (Fin n) K, IsUnit P ∧ ∃ d, Pᵀ * A * P = diagonal d) :=
  ⟨orthogonal two,congruence two⟩

/-- x.lin.forms.two-at-once.solution, both parts. -/
theorem twoAtOnce :
    (∀ A B : Mat n, A.IsSymm → B.IsSymm → positive A →
      ∃ P : Mat n, IsUnit P ∧ Pᵀ * A * P = 1 ∧ ∃ d, Pᵀ * B * P = diagonal d) ∧
    (let A : Mat 2 := !![1,0;0,-1]
     let B : Mat 2 := !![0,1;1,0]
     ¬ ∃ (P : Mat 2) (d e : Fin 2 → ℝ), IsUnit P ∧ Pᵀ * A * P = diagonal d ∧
       Pᵀ * ((2:ℝ)⁻¹ • B) * P = diagonal e) :=
  ⟨simultaneous,quarterTurn⟩


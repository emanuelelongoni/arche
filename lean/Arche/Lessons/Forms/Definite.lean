import Mathlib
import Arche.Lessons.Forms.Diagonal
import Arche.Lessons.Spectral.Variational

noncomputable section
namespace Arche.Lessons.Forms.Definite
open Matrix Module Basics Diagonal Arche.Lessons.Spectral.Variational
variable {n : ℕ}

abbrev corner (A : Mat (n+1)) := minor A (Fin.last n)

/-- All nonempty leading determinants, removing the last row and column each time. -/
def leading : {k : ℕ} → Mat k → Prop
  | 0, _ => True
  | _k+1, A => 0 < A.det ∧ leading (corner A)

lemma cornerSymm {A : Mat (n+1)} (h : A.IsSymm) : (corner A).IsSymm :=
  h.submatrix _

lemma restrict (A : Mat (n+1)) (x y : Fin (n+1) → ℝ)
    (hx : x (Fin.last n) = 0) (hy : y (Fin.last n) = 0) :
    A.toBilin' x y = (corner A).toBilin' (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) := by
  rw [toBilin'_apply,toBilin'_apply,Fin.sum_univ_castSucc]
  simp [hx,Fin.sum_univ_castSucc,hy,corner,minor]

lemma smaller {A : Mat (n+1)} (h : positive A) : positive (corner A) := by
  intro x ne
  let y := Fin.snoc (α := fun _ : Fin (n+1) => ℝ) x (0:ℝ)
  have ys : y ∘ Fin.castSucc = x := by ext; simp [y]
  have ny : y ≠ 0 := by intro z; apply ne; rw [← ys,z]; rfl
  have eq := restrict A y y (by simp [y]) (by simp [y])
  rw [ys,toBilin'_apply',toBilin'_apply'] at eq
  exact eq ▸ h y ny

lemma forward (detPos : ∀ {k} (A : Mat k), A.IsSymm → positive A → 0 < A.det)
    (A : Mat n) (s : A.IsSymm) (h : positive A) : leading A := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨detPos A s h,ih _ (cornerSymm s) (smaller h)⟩

lemma detByBasis (A : Mat n) (s : A.IsSymm) (h : positive A) : 0 < A.det := by
  obtain ⟨P,u,d,eq⟩ := congruence (by norm_num) A s
  have pos := Finset.prod_pos (s := Finset.univ) fun i _ => entries h u eq i
  rw [← det_diagonal,← eq,det_mul,det_mul,det_transpose] at pos
  by_contra! hdet
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg P.det)
    hdet]

private lemma lastRow (M : Mat (n+1)) (z : ∀ j, j ≠ Fin.last n → M (Fin.last n) j = 0) :
    M.det = M (Fin.last n) (Fin.last n) * (corner M).det := by
  rw [det_succ_row M (Fin.last n),Finset.sum_eq_single (Fin.last n)]
  · rw [pow_add,← sq,← pow_mul, Nat.mul_comm, pow_mul]
    norm_num [corner,minor]
  · intro j _ hj; simp [z j hj]
  · simp

private lemma pivot (A : Mat (n+1)) (w : Fin (n+1) → ℝ) (hw : w (Fin.last n) = 1)
    (per : ∀ y : Fin (n+1) → ℝ, y (Fin.last n) = 0 → A.toBilin' w y = 0) :
    A.det = A.toBilin' w w * (corner A).det := by
  let t := Fin.last n
  let P : Mat (n+1) := Matrix.of fun i j => if j = t then w i else (1 : Mat (n+1)) i j
  have atLast : P.col t = w := by ext; simp [P,col]
  have atOld (j) (hj : j ≠ t) : P.col j = Pi.single j 1 := by
    ext i; simp [P,col,hj,Matrix.one_apply,Pi.single_apply]
  have pc : corner P = 1 := by
    ext i j; simp [corner,minor,P,t,Matrix.one_apply]
  have dp : P.det = 1 := by
    rw [lastRow P,pc]
    · simp [P,t,hw]
    · intro j hj; simp [P,t,hj,Matrix.one_apply,Ne.symm hj]
  let M := Pᵀ * A * P
  have mc : corner M = corner A := by
    ext i j
    simp only [corner,minor,submatrix_apply,Fin.succAbove_last,M,Diagonal.gram]
    rw [atOld _ (Fin.castSucc_ne_last _),atOld _ (Fin.castSucc_ne_last _),toBilin'_apply']
    simp
  have row (j) (hj : j ≠ t) : M t j = 0 := by
    unfold M
    rw [Diagonal.gram,atLast,atOld j hj]
    exact per _ (by change (Pi.single j 1 : Fin (n+1) → ℝ) t = 0; simp [Ne.symm hj])
  have eq := lastRow M row
  rw [mc] at eq
  unfold M at eq
  rw [det_mul,det_mul,det_transpose,dp,one_mul,mul_one,Diagonal.gram,show P.col (Fin.last n) = w from atLast] at eq
  exact eq

/-- lin.forms.definite-minors.proof-by-splitting. -/
theorem bySplitting (A : Mat n) (s : A.IsSymm) : positive A ↔ leading A := by
  refine ⟨forward detByBasis A s,?_⟩
  induction n with
  | zero => exact fun _ x ne => (ne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    intro h
    obtain ⟨det,lead⟩ := (show 0 < A.det ∧ leading (corner A) from h)
    have pos := ih _ (cornerSymm s) lead
    let t := Fin.last n
    let U := LinearMap.ker (LinearMap.proj t : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ)
    let b := A.toBilin'
    have onU (x) (hx : x ∈ U) (ne : x ≠ 0) : 0 < b x x := by
      have z : x t = 0 := hx
      rw [show b = A.toBilin' from rfl,restrict A x x z z,toBilin'_apply']
      apply pos
      intro eq
      apply ne
      ext i
      cases i using Fin.lastCases with
      | last => exact z
      | cast i => exact congrFun eq i
    have nd : regular b U := by
      intro x hx hh
      by_contra ne
      exact (onU x hx ne).ne' (hh x hx)
    have fill := (splitSpace b U nd).1.sup_eq_top
    obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp
      (show Pi.single t (1:ℝ) ∈ U ⊔ perp b U by simp [fill])
    have uw : u t = 0 := hu
    have wt : w t = 1 := by simpa [uw] using congrFun eq t
    have pw : 0 < b w w := by
      rw [pivot A w wt (fun y hy => hw y hy)] at det
      exact pos_of_mul_pos_left det (detByBasis _ (cornerSymm s) pos).le
    intro x ne
    let c := x t
    let y := x - c • w
    have hy : y ∈ U := by change y t = 0; simp [y,c,wt]
    have dec : y + c • w = x := sub_add_cancel _ _
    have wy := hw y hy
    have yw : b y w = 0 := by
      unfold b at *
      rw [toBilin'_apply',dotProduct_mulVec,← mulVec_transpose,s.eq,dotProduct_comm,
        ← toBilin'_apply',wy]
    rw [← toBilin'_apply',← dec]
    change 0 < b (y+c • w) (y+c • w)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      wy,yw,mul_zero,add_zero,zero_add]
    by_cases z : y = 0
    · have nc : c ≠ 0 := by intro hc; simp [z,hc,ne.symm] at dec
      simp only [z,map_zero,zero_add]
      nlinarith [mul_pos (sq_pos_of_ne_zero nc) pw]
    · nlinarith [onU y hy z,mul_nonneg (sq_nonneg c) pw.le]


/-- lin.forms.false-semidefinite.witness. -/
theorem weakCounterexample :
    let A : Mat 2 := !![0,0;0,-1]
    let x : Fin 2 → ℝ := ![0,1]
    A.IsSymm ∧ (corner A).det = 0 ∧ A.det = 0 ∧ x ⬝ᵥ A *ᵥ x = -1 := by
  intro A x
  refine ⟨?_,?_,?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp [corner,minor,A]
  · simp [A,det_fin_two]
  · norm_num [A,x,dotProduct,mulVec,Fin.sum_univ_two]

private lemma spectrumData (A : Mat n) (s : A.IsSymm) :
    ∃ (a : OrthonormalBasis (Fin n) ℝ (X ℝ n)) (l : Fin n → ℝ), Antitone l ∧
      (∀ i, A.toEuclideanLin (a i) = (l i : ℝ) • a i) ∧ A.det = ∏ i, l i := by
  have herm : A.IsHermitian := by rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,s.eq]
  let e := finCongr (Fintype.card_fin n)
  let T := isSymmetric_toEuclideanLin_iff.mpr herm
  let a := (T.eigenvectorBasis finrank_euclideanSpace).reindex e
  let l := herm.eigenvalues₀ ∘ e.symm
  refine ⟨a,l,fun i j h => herm.eigenvalues₀_antitone (show e.symm i ≤ e.symm j from h),?_,?_⟩
  · intro i
    simp [a,l,IsHermitian.eigenvalues₀]
  · rw [herm.det_eq_prod_eigenvalues]
    let f : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
    simp only [IsHermitian.eigenvalues,l,Function.comp_apply]
    exact (f.symm.prod_comp herm.eigenvalues₀).trans (e.symm.prod_comp herm.eigenvalues₀).symm

private lemma eigenCriterion (A : Mat n) (a : OrthonormalBasis (Fin n) ℝ (X ℝ n))
    (l : Fin n → ℝ) (eig : ∀ i, A.toEuclideanLin (a i) = l i • a i) :
    positive A ↔ ∀ i, 0 < l i := by
  have form (x : X ℝ n) :
      x.ofLp ⬝ᵥ A *ᵥ x.ofLp = inner ℝ (A.toEuclideanLin x) x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [toLpLin_apply]
  have coeff (i) : A.toEuclideanLin (a i) = (RCLike.ofReal (l i) : ℝ) • a i := by simp [eig]
  constructor
  · intro h i
    have ne : (a i).ofLp ≠ 0 := by
      intro z
      exact a.orthonormal.ne_zero i (by ext j; exact congrFun z j)
    have u := h _ ne
    rw [form,eig,inner_smul_left,inner_self_eq_norm_sq_to_K,a.orthonormal.1] at u
    simpa using u
  · intro h y hy
    let x : X ℝ n := WithLp.toLp 2 y
    have nx : x ≠ 0 := fun z => hy (congrArg (fun v : X ℝ n => v.ofLp) z)
    change 0 < x.ofLp ⬝ᵥ A *ᵥ x.ofLp
    rw [form,average _ a l coeff]
    obtain ⟨i,hi⟩ : ∃ i, 0 < ‖inner ℝ (a i) x‖ ^ 2 := by
      by_contra! hz
      have u := Finset.sum_nonpos (s := Finset.univ) fun i _ => hz i
      rw [a.sum_sq_norm_inner_right] at u
      exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nx)).not_ge u
    exact Finset.sum_pos' (fun j _ => mul_nonneg (h j).le (sq_nonneg ‖inner ℝ (a j) x‖))
      ⟨i,Finset.mem_univ _,mul_pos (h i) hi⟩

private lemma detBySpectrum (A : Mat n) (s : A.IsSymm) (h : positive A) : 0 < A.det := by
  obtain ⟨a,l,_,eig,det⟩ := spectrumData A s
  rw [det]
  exact Finset.prod_pos fun i _ => (eigenCriterion A a l eig).mp h i

/-- lin.forms.definite-minors.proof-by-interlacing. -/
theorem byInterlacing (A : Mat n) (s : A.IsSymm) : positive A ↔ leading A := by
  refine ⟨forward detBySpectrum A s,?_⟩
  induction n with
  | zero => exact fun _ x ne => (ne (Subsingleton.elim _ _)).elim
  | succ n ih =>
    intro h
    obtain ⟨det,lead⟩ := (show 0 < A.det ∧ leading (corner A) from h)
    obtain ⟨a,l,hl,ea,prod⟩ := spectrumData A s
    obtain ⟨b,m,hm,eb,_⟩ := spectrumData (corner A) (cornerSymm s)
    have mu := (eigenCriterion _ b m eb).mp (ih _ (cornerSymm s) lead)
    have first (i : Fin n) : 0 < l i.castSucc := by
      exact (mu i).trans_le (interlacing A (Fin.last n) a b l m hl hm
        (by simpa using ea) (by simpa using eb) i).1
    rw [prod,Fin.prod_univ_castSucc] at det
    have last := pos_of_mul_pos_right det (Finset.prod_pos fun i _ => first i).le
    apply (eigenCriterion A a l ea).mpr
    intro i
    cases i using Fin.lastCases with
    | last => exact last
    | cast j => exact first j


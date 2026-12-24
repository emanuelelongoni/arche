import Mathlib
open Matrix Finset Equiv
namespace Arche.Lessons.Exterior.CauchyBinet
variable {n m : ℕ} {R : Type*} [CommRing R]
open Polynomial
noncomputable section
abbrev Sets (m n : ℕ) := {s : Finset (Fin n) // s.card = m}

def idx (s : Sets m n) : Fin m ↪o Fin n := s.val.orderEmbOfFin s.property

lemma rangeIdx (s : Sets m n) : univ.image (idx s) = s.val := by
  ext i
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (s.val.orderIsoOfFin s.property j).property
  · intro h
    obtain ⟨j,hj⟩ := (s.val.orderIsoOfFin s.property).surjective ⟨i,h⟩
    exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩

variable (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)

def minors := ∑ s : Sets m n,
  (A.submatrix id (idx s)).det * (B.submatrix (idx s) id).det

/-- lin.exterior.cauchy-binet.proof-by-expansion -/
theorem expansion : (A * B).det = minors A B := by
  classical
  let term := fun p : Fin m → Fin n =>
    (A.submatrix id p).det * ∏ j, B (p j) j
  have expand : (A * B).det = ∑ p, term p := by
    simp only [term, det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum,
      Fintype.piFinset_univ, sum_mul, submatrix_apply, id_eq, prod_mul_distrib]
    rw [Finset.sum_comm]
    simp [mul_assoc]
  let im := fun p : Fin m → Fin n => univ.image p
  have inj : (A * B).det = ∑ p with Function.Injective p, term p := by
    rw [expand]
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp h
    have bad : ¬Function.Injective p := fun e => h (mem_filter.mpr ⟨hp,e⟩)
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨i,j,e,ne⟩ := bad
    have d : (A.submatrix id p).det = 0 :=
      det_zero_of_column_eq ne (by simp [e])
    simp [term,d]
  have maps : ∀ p ∈ univ.filter (@Function.Injective (Fin m) (Fin n)),
      im p ∈ univ.powersetCard m := by
    intro p hp
    simp [im, card_image_of_injective _ (mem_filter.mp hp).2]
  rw [inj, ← sum_fiberwise_of_maps_to maps,
    sum_subtype _ (show ∀ s : Finset (Fin n), s ∈ univ.powersetCard m ↔ s.card = m by simp)]
  unfold minors
  apply sum_congr rfl
  intro s _
  rw [det_apply' (B.submatrix _ _), mul_sum]
  symm
  apply sum_bij (fun (σ : Perm (Fin m)) _ => (idx s) ∘ σ)
  · intro σ _
    simp [((idx s).injective.comp σ.injective), im, ← image_image, rangeIdx]
  · intro σ _ τ _ e
    exact Equiv.ext fun j => (idx s).injective (congrFun e j)
  · intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    have hi := (mem_filter.mp h).2
    have sub : ∀ j, p j ∈ s.val := fun j => hp ▸ mem_image_of_mem p (mem_univ j)
    let e := s.val.orderIsoOfFin s.property
    let f := fun j => e.symm ⟨p j,sub j⟩
    have hf : Function.Injective f := fun i j h => hi (congrArg Subtype.val (e.symm.injective h))
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),mem_univ _,?_⟩
    funext j
    exact congrArg Subtype.val (e.apply_symm_apply ⟨p j,sub j⟩)
  · intro σ _
    have d : (A.submatrix id (idx s ∘ σ)).det =
        (↑(↑(Perm.sign σ) : ℤ) : R) * (A.submatrix id (idx s)).det :=
      det_permute' σ (A.submatrix id (idx s))
    unfold term
    rw [d]
    simp only [submatrix_apply, Function.comp_apply, id_eq]
    ring

-- Choose the rows in s from M and the complementary rows from XI.
lemma principal (M : Matrix (Fin n) (Fin n) R) (k : ℕ) (hk : k ≤ n) :
    (-M).charpoly.coeff (n-k) =
    ∑ s ∈ univ.powersetCard k, (M.submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
  let D := (detRowAlternating : (Fin n → R[X]) [⋀^Fin n]→ₗ[R[X]] R[X])
  let I := (1 : Matrix (Fin n) (Fin n) R[X])
  let U := (1 : Matrix (Fin n) (Fin n) R)
  rw [charpoly,charmatrix,map_neg,sub_neg_eq_add,add_comm,show scalar (Fin n) (X : R[X]) = (X : R[X]) • I by
    apply Matrix.ext; intro i j; rw [Matrix.smul_apply]; simp [I,scalar_apply,diagonal_apply,Matrix.one_apply]]
  change (D ((M.map C).row + (fun i => ((X : R[X]) • I) i))).coeff (n-k) = _
  rw [D.map_add_univ, finsetSum_coeff]
  have term (s : Finset (Fin n)) :
      D (s.piecewise (M.map C).row (fun i => ((X : R[X]) • I) i)) =
      C (M.submatrix (Subtype.val : s → Fin n) Subtype.val).det * X ^ (n-s.card) := by
    let W := of (s.piecewise M.row U.row)
    have rows : s.piecewise (M.map C).row (fun i => ((X : R[X]) • I) i) =
        fun i => (if i ∈ sᶜ then (X : R[X]) else 1) • (W.map C).row i := by
      funext i j
      by_cases h : i ∈ s <;> simp [W,U,I,piecewise,h,Matrix.one_apply]
    rw [rows, D.map_smul_univ, prod_ite_mem, univ_inter, prod_const, card_compl,Fintype.card_fin,
      smul_eq_mul, mul_comm, ← det_piecewise_one_eq_submatrix_det]
    exact congrArg (· * X ^ (n-s.card)) (RingHom.map_det C W).symm
  simp_rw [term, C_mul_X_pow_eq_monomial, coeff_monomial, Finsupp.single_apply, ← sum_filter]
  congr 1
  ext s
  have le : s.card ≤ n := by simpa using card_le_univ s
  simp
  omega

/-- lin.exterior.cauchy-binet.proof-by-comparing-coefficients -/
theorem coefficients : (A * B).det = minors A B := by
  have splitMinor (s : Sets m n) :
      ((B * A).submatrix (Subtype.val : s.val → Fin n) Subtype.val).det =
        (A.submatrix id (idx s)).det * (B.submatrix (idx s) id).det := by
    rw [← det_submatrix_equiv_self (s.val.orderIsoOfFin s.property).toEquiv, mul_comm, ← det_mul]
    rfl
  have swap := charpoly_mul_comm' (-A) B
  rw [Matrix.neg_mul,Matrix.mul_neg,Fintype.card_fin,Fintype.card_fin] at swap
  have eq := congrArg (fun p : R[X] => p.coeff n) swap
  rw [coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self] at eq
  have left : (-(A * B)).charpoly.coeff 0 = (A * B).det := by
    rw [charpoly,charmatrix,map_neg,sub_neg_eq_add,
      coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, map_add,
      scalar_apply,diagonal_apply,apply_ite,map_zero]
    simp
  rw [left] at eq
  by_cases le : m ≤ n
  · rw [ite_eq_left le,principal _ _ le,
      sum_subtype _ (show ∀ s : Finset (Fin n), s ∈ univ.powersetCard m ↔ s.card = m by simp)] at eq
    exact eq.trans (sum_congr rfl fun s _ => splitMinor s)
  · rw [ite_eq_right le] at eq
    have : IsEmpty (Sets m n) := ⟨fun s => le (by simpa [s.property] using card_le_univ s.val)⟩
    simpa [minors] using eq

lemma pairExists {i j : Fin n} (h : i < j) :
    ∃ s : Sets 2 n, idx s 0 = i ∧ idx s 1 = j := by
  let s : Sets 2 n := ⟨{i,j},by simp [h.ne]⟩
  have mem (k : Fin 2) : idx s k = i ∨ idx s k = j := by
    have e : idx s k ∈ s.val := (rangeIdx s) ▸ mem_image_of_mem (idx s) (mem_univ k)
    simpa [s] using e
  have lt := (idx s).strictMono (show (0 : Fin 2) < 1 by decide)
  refine ⟨s,?_⟩
  rcases mem 0 with a|a <;> rcases mem 1 with b|b <;> simp_all; omega

/-- x.lin.exterior.lagrange.solution, the identity over a commutative ring. -/
theorem gramIdentity (x y : Fin n → R) :
    (∑ i, x i ^ 2) * (∑ i, y i ^ 2) - (∑ i, x i * y i) ^ 2 =
    ∑ s : Sets 2 n, (x (idx s 0) * y (idx s 1) - x (idx s 1) * y (idx s 0)) ^ 2 := by
  let M : Matrix (Fin 2) (Fin n) R := of ![x,y]
  have gram : (M * Mᵀ).det =
      (∑ i, x i ^ 2) * (∑ i, y i ^ 2) - (∑ i, x i * y i) ^ 2 := by
    simp only [det_fin_two, Matrix.mul_apply, transpose_apply]
    simp [M, sq, mul_comm]
  rw [← gram, expansion, minors]
  apply sum_congr rfl
  intro s _
  have t : Mᵀ.submatrix (idx s) id = (M.submatrix id (idx s))ᵀ := rfl
  rw [t, det_transpose, det_fin_two, sq]
  rfl

/-- x.lin.exterior.lagrange.solution, dependence expressed by a nontrivial relation. -/
theorem equality (x y : Fin n → ℝ) :
    (∑ i, x i * y i) ^ 2 = (∑ i, x i ^ 2) * (∑ i, y i ^ 2) ↔
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i, a * x i + b * y i = 0 := by
  rw [eq_comm, ← sub_eq_zero, gramIdentity, sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    have cross (i j : Fin n) (lt : i < j) : x i * y j = x j * y i := by
      obtain ⟨s,r,t⟩ := pairExists lt
      simpa [r,t,sub_eq_zero] using h s (mem_univ _)
    by_cases hz : ∀ i, x i = 0
    · exact ⟨1,0,by simp,by simp [hz]⟩
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    have prop (j) : y j = y i / x i * x j := by
      rw [div_mul_eq_mul_div, eq_div_iff hi, mul_comm, mul_comm (y i)]
      rcases lt_trichotomy i j with l|rfl|l
      · exact cross i j l
      · rfl
      · exact (cross j i l).symm
    exact ⟨-(y i / x i),1,by simp, fun j => by rw [neg_mul,one_mul,prop j,neg_add_cancel]⟩
  · rintro ⟨a,b,hab,h⟩ s _
    let i := idx s 0
    let j := idx s 1
    suffices x i * y j - x j * y i = 0 by exact congrArg (· ^ 2) this |>.trans (by norm_num)
    rcases hab with ha|hb
    · apply mul_left_cancel₀ ha
      linear_combination y j * h i - y i * h j
    · apply mul_left_cancel₀ hb
      linear_combination x i * h j - x j * h i

/-- x.lin.exterior.lagrange.solution, both parts. -/
theorem lagrange (n : ℕ) (R : Type*) [CommRing R] :
    (∀ x y : Fin n → R,
      (∑ i, x i ^ 2) * (∑ i, y i ^ 2) - (∑ i, x i * y i) ^ 2 =
      ∑ s : Sets 2 n, (x (idx s 0) * y (idx s 1) - x (idx s 1) * y (idx s 0)) ^ 2) ∧
    (∀ x y : Fin n → ℝ,
      (∑ i, x i * y i) ^ 2 = (∑ i, x i ^ 2) * (∑ i, y i ^ 2) ↔
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i, a * x i + b * y i = 0) :=
  ⟨gramIdentity, equality⟩

end
end Arche.Lessons.Exterior.CauchyBinet

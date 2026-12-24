import Mathlib
open Module Matrix Complex Polynomial
open scoped Matrix ComplexConjugate
namespace Arche.Lessons.ComplexAnalysis.Derksen
noncomputable section
attribute [-instance] Complex.isAlgClosed

def P (K : Type) [Field K] (d : ℕ) := ∀ (V : Type) [AddCommGroup V] [Module K V]
  [FiniteDimensional K V], ¬ d ∣ finrank K V → ∀ A : End K V, ∃ a : K, ∃ v, v ≠ 0 ∧ A v = a • v

-- Step 1. Restrict both operators to the kernel or image.
lemma common {K : Type} [Field K] {d : ℕ} (p : P K d)
    {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hd : ¬ d ∣ finrank K V) (A B : End K V) (c : ∀ v, A (B v) = B (A v)) :
    ∃ a b : K, ∃ v, v ≠ 0 ∧ A v = a • v ∧ B v = b • v := by
  obtain ⟨a,v,hv,e⟩ := p V hd A
  let T := A - a • LinearMap.id
  by_cases ht : T = 0
  · obtain ⟨b,w,hw,ew⟩ := p V hd B
    exact ⟨a,b,w,hw, DFunLike.congr_fun (sub_eq_zero.mp ht) w,ew⟩
  have rank := T.finrank_range_add_finrank_ker
  have kr : 0 < finrank K T.ker := finrank_pos_iff.mpr
    ⟨⟨⟨v,by simp [T,e]⟩,0,fun h => hv (congrArg Subtype.val h)⟩⟩
  have im : 0 < finrank K T.range := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
    (mt LinearMap.range_eq_bot.mp ht))
  have ca (x) : T (A x) = A (T x) := by simp [T]
  have cb (x) : T (B x) = B (T x) := by simp [T,c]
  obtain ⟨W,hw,lt,ha,hb⟩ : ∃ W : Submodule K V, (¬ d ∣ finrank K W) ∧
      finrank K W < finrank K V ∧ (∀ x ∈ W, A x ∈ W) ∧ (∀ x ∈ W, B x ∈ W) := by
    by_cases h : d ∣ finrank K T.ker
    · refine ⟨T.range, fun g => hd (rank ▸ dvd_add g h), by omega, ?_, ?_⟩
      · rintro _ ⟨x,rfl⟩; exact ⟨_,ca x⟩
      · rintro _ ⟨x,rfl⟩; exact ⟨_,cb x⟩
    · refine ⟨T.ker,h,by omega,?_,?_⟩
      · intro x hx; rw [LinearMap.mem_ker, ca, LinearMap.mem_ker.mp hx, map_zero]
      · intro x hx; rw [LinearMap.mem_ker, cb, LinearMap.mem_ker.mp hx, map_zero]
  obtain ⟨r,s,w,hn,er,es⟩ := common p hw (A.restrict ha) (B.restrict hb)
    (fun x => Subtype.ext (c x))
  exact ⟨r,s,w,fun h => hn (Subtype.ext h), congrArg Subtype.val er, congrArg Subtype.val es⟩
termination_by finrank K V

lemma eigen {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : End K V) (a : K) (h : A.charpoly.IsRoot a) :
    ∃ b : K, ∃ v, v ≠ 0 ∧ A v = b • v := by
  obtain ⟨v,hv⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly A a).mpr h).exists_hasEigenvector
  exact ⟨a,v,hv.2,hv.apply_eq_smul⟩

-- Step 2.
lemma realOdd : P ℝ 2 := by
  intro V _ _ _ hd A
  have odd : Odd A.charpoly.natDegree := by
    rw [LinearMap.charpoly_natDegree, ← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact hd
  obtain ⟨a,ha⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree odd
  exact eigen A a ha

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

lemma transfer {d : ℕ} (h : ∀ n : ℕ, ¬ d ∣ n → ∀ A : Mat n,
    ∃ a : ℂ, ∃ v, v ≠ 0 ∧ A *ᵥ v = a • v) : P ℂ d := by
  intro V _ _ _ hd A
  let b := Module.finBasis ℂ V
  obtain ⟨a,v,hv,e⟩ := h _ hd (LinearMap.toMatrix b b A)
  obtain ⟨x,rfl⟩ := b.equivFun.surjective v
  refine ⟨a,x,fun he => hv (by simp [he]),b.equivFun.injective ?_⟩
  rw [map_smul, ← e]
  exact (LinearMap.toMatrix_mulVec_repr b b A x).symm

lemma column {B : Mat n} (h : B ≠ 0) : ∃ j, B.col j ≠ 0 := by
  by_contra! e
  exact h (Matrix.ext fun i j => congrFun (e j) i)

def H (n : ℕ) : Submodule ℝ (Mat n) where
  carrier := {B | Bᴴ = B}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; simp only [Set.mem_ofPred_eq] at *; simp [hx,hy]
  smul_mem' := by intro r x hx; simp only [Set.mem_ofPred_eq] at *; simp [hx]

def part (c : ℂ) : Mat n →ₗ[ℝ] H n where
  toFun X := ⟨c • X + star c • Xᴴ, by change (_ + _)ᴴ = _; simp [add_comm]⟩
  map_add' X Y := by apply Subtype.ext; simp [smul_add]; abel
  map_smul' r X := by apply Subtype.ext; simp [smul_add, smul_comm r]

lemma splitH (X : Mat n) :
    (part (1/2) X : Mat n) + I • (part (-I/2) X : Mat n) = X := by
  change (1/2:ℂ) • X + star (1/2:ℂ) • Xᴴ + I • ((-I/2 : ℂ) • X + star (-I/2) • Xᴴ) = X
  simp [smul_add, smul_smul, ← mul_div_assoc, Complex.I_mul_I]
  module

lemma dimH : finrank ℝ (H n) = n*n := by
  let L : (H n × H n) →ₗ[ℝ] Mat n :=
    { toFun := fun x => x.1.val + I • x.2.val
      map_add' := by intros; simp [smul_add]; abel
      map_smul' := by intros; simp [smul_add, smul_comm _ I] }
  have inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr ?_
    rintro ⟨x,y⟩ h
    change x.val + I • y.val = 0 at h
    have e := congrArg Matrix.conjTranspose h
    have hx : x.valᴴ = x.val := x.property
    have hy : y.valᴴ = y.val := y.property
    simp [hx,hy] at e
    have z : I • y.val = 0 := by
      apply (smul_eq_zero.mp (show (2:ℂ) • (I • y.val) = 0 by
        rw [two_smul]; linear_combination (norm := abel) h - e)).resolve_left (by norm_num)
    exact Prod.ext (Subtype.ext (by simpa [z] using h))
      (Subtype.ext ((smul_eq_zero.mp z).resolve_left I_ne_zero))
  have sur : Function.Surjective L := fun X => ⟨(part (1/2) X,part (-I/2) X),splitH X⟩
  have e := (LinearEquiv.ofBijective L ⟨inj,sur⟩).finrank_eq
  simp [Mat,finrank_matrix, Module.finrank_prod] at e
  rw [← two_mul, mul_comm _ 2] at e
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e

def L (A : Mat n) (c : ℂ) : End ℝ (H n) where
  toFun B := part c (A*B.val)
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp

lemma formula (A : Mat n) (c : ℂ) (B : H n) :
    (L A c B).val = c • (A*B.val) + star c • (B.val*Aᴴ) := by
  have e : B.valᴴ = B.val := B.property
  change _ + star c • (A*B.val)ᴴ = _
  rw [conjTranspose_mul,e]

lemma commuteH (A : Mat n) (c d : ℂ) (B : H n) : L A c (L A d B) = L A d (L A c B) := by
  apply Subtype.ext
  simp only [formula, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc, smul_add]
  module

-- Step 3.
lemma complexOdd : P ℂ 2 := by
  apply transfer
  intro n hn A
  have odd : ¬2 ∣ finrank ℝ (H n) := by
    rw [dimH]; exact mt Nat.prime_two.dvd_mul.mp (not_or.mpr ⟨hn,hn⟩)
  obtain ⟨r,s,B,hb,er,es⟩ := common realOdd odd _ _ (commuteH A (1/2) (-I/2))
  have e := splitH (A*B.val)
  change (L A (1/2) B).val + I • (L A (-I/2) B).val = _ at e
  rw [er,es] at e
  obtain ⟨j,hj⟩ := column (show B.val ≠ 0 from fun h => hb (Subtype.ext h))
  refine ⟨r+I*s,B.val.col j,hj,?_⟩
  rw [← col_mul_eq_mulVec_col, ← e]
  funext i
  simp [Matrix.col, Complex.real_smul]
  ring

def S (n : ℕ) : Submodule ℂ (Mat n) where
  carrier := {B | Bᵀ = -B}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; simp only [Set.mem_ofPred_eq] at *; simp [hx,hy,add_comm]
  smul_mem' := by intro r x hx; simp only [Set.mem_ofPred_eq] at *; simp [hx]

def skew (A : Mat n) : S n :=
  ⟨Matrix.of fun i j => if i < j then A i j else if j < i then -A j i else 0, by
    change Matrix.transpose _ = -_
    ext i j
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.not_gt]
    · simp [h]
    · simp [h,h.not_gt]⟩

lemma upper (B : S n) : skew B.val = B := by
  apply Subtype.ext
  ext i j
  have e : B.val j i = -B.val i j := congrArg (fun M : Mat n => M i j)
    (show B.valᵀ = -B.val from B.property)
  rcases lt_trichotomy i j with h|h|h
  · simp [skew,h]
  · subst j
    have z : B.val i i = 0 := by linear_combination (norm := ring) e / 2
    simp [skew,z]
  · simp [skew,h,h.not_gt,e]

-- The two strict triangles are independent copies of the skew space.
lemma dimS : finrank ℂ (S n) + finrank ℂ (S n) + n = n*n := by
  let F : ((S n × S n) × (Fin n → ℂ)) →ₗ[ℂ] Mat n :=
    { toFun := fun x => Matrix.of fun i j =>
        if i < j then x.1.1.val i j else if j < i then x.1.2.val j i else x.2 i
      map_add' := by intros; ext i j; simp; split_ifs <;> rfl
      map_smul' := by intros; ext i j; simp }
  let G := fun A : Mat n => ((skew A, skew Aᵀ), A.diag)
  have left : Function.LeftInverse G F := by
    rintro ⟨⟨B,C⟩,v⟩
    change ((skew _,skew _),_) = _
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change skew _ = B
      conv_rhs => rw [← upper B]
      apply Subtype.ext
      ext i j
      simp [F,skew]; grind
    · change skew _ = C
      conv_rhs => rw [← upper C]
      apply Subtype.ext
      ext i j
      rcases lt_trichotomy i j with h|h|h <;> simp [F,skew,h] <;> grind
    · funext i; simp [F]
  have right : Function.RightInverse G F := by
    intro A
    ext i j
    rcases lt_trichotomy i j with h|h|h <;> simp [F,G,skew,h]; grind
  have e := (LinearEquiv.ofBijective F ⟨left.injective,right.surjective⟩).finrank_eq
  simpa [Mat,finrank_prod,finrank_matrix] using e

def plusOp (A : Mat n) : End ℂ (S n) where
  toFun B := ⟨A*B.val + B.val*Aᵀ, by
    change (_ + _)ᵀ = -_
    simp [show B.valᵀ = -B.val from B.property]⟩
  map_add' := by intros; apply Subtype.ext; simp [add_mul,mul_add]; abel
  map_smul' := by intros; apply Subtype.ext; simp [smul_add]

def prodOp (A : Mat n) : End ℂ (S n) where
  toFun B := ⟨A*B.val*Aᵀ, by
    change (_ * _)ᵀ = -_
    simp [show B.valᵀ = -B.val from B.property,mul_assoc]⟩
  map_add' := by intros; apply Subtype.ext; simp [add_mul,mul_add]
  map_smul' := by intros; apply Subtype.ext; simp

lemma commuteS (A : Mat n) (B : S n) : plusOp A (prodOp A B) = prodOp A (plusOp A B) := by
  apply Subtype.ext
  simp [plusOp,prodOp,mul_assoc,mul_add,add_mul]

lemma quadratic (A : Mat n) (B : S n) (hb : B ≠ 0) (r s : ℂ)
    (er : plusOp A B = r • B) (es : prodOp A B = s • B) :
    ∃ a : ℂ, ∃ v, v ≠ 0 ∧ A *ᵥ v = a • v := by
  have u : A*B.val + B.val*Aᵀ = r • B.val := congrArg Subtype.val er
  have v : A*B.val*Aᵀ = s • B.val := congrArg Subtype.val es
  rw [mul_assoc, eq_sub_of_add_eq' u, mul_sub, Matrix.mul_smul] at v
  obtain ⟨j,hj⟩ := column (show B.val ≠ 0 from fun h => hb (Subtype.ext h))
  let x := B.val.col j
  have eq : r • (A *ᵥ x) - A *ᵥ (A *ᵥ x) = s • x := by
    unfold x
    rw [← col_mul_eq_mulVec_col, ← col_mul_eq_mulVec_col]
    exact congrArg (fun M : Mat n => M.col j) v
  let t := (r^2-4*s)^((2:ℂ)⁻¹)
  have ht : t^2 = r^2-4*s := by
    simp [t]
  let a := (r+t)/2
  let b := (r-t)/2
  have sum : a+b = r := by unfold a b; ring
  have prod : a*b = s := by unfold a b; linear_combination -ht/4
  let y := A *ᵥ x - b • x
  by_cases hy : y = 0
  · exact ⟨b,x,hj,sub_eq_zero.mp hy⟩
  refine ⟨a,y,hy,?_⟩
  unfold y
  rw [mulVec_sub,mulVec_smul, smul_sub, smul_smul,prod, ← eq, ← sum, add_smul]
  abel

-- Step 4. Doubling the divisor.
lemma powers (k : ℕ) : P ℂ (2^(k+1)) := by
  induction k with
  | zero => simpa using complexOdd
  | succ k ih =>
    apply transfer
    intro n hn A
    by_cases h : 2^(k+1) ∣ n
    · have he : 2 ∣ n := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) h
      have hs : ¬2^(k+1) ∣ finrank ℂ (S n) := by
        intro hd
        apply hn
        rw [pow_succ]
        have e := Nat.mul_dvd_mul hd (dvd_refl 2)
        have d := Nat.mul_dvd_mul h he
        rw [← dimS, ← mul_two] at d
        exact (Nat.dvd_add_right e).mp d
      obtain ⟨r,s,B,hb,er,es⟩ := common ih hs _ _ (commuteS A)
      exact quadratic A B hb r s er es
    · exact ih (Fin n → ℂ) (by simpa using h) A.toLin'

-- Step 5. Multiplication by X in the power basis is the companion matrix.
lemma companion {K : Type} [Field K] {p : K[X]} (hm : p.Monic) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) K), A.toLin'.charpoly = p := by
  let b := AdjoinRoot.powerBasis hm.ne_zero
  let A := Algebra.leftMulMatrix b.basis b.gen
  refine ⟨b.dim,A,?_⟩
  rw [Matrix.charpoly_toLin', charpoly_leftMulMatrix, AdjoinRoot.minpoly_powerBasis_gen_of_monic hm]

lemma monicRoot {p : ℂ[X]} (hp : 0 < p.natDegree) (hm : p.Monic) : ∃ z, p.eval z = 0 := by
  obtain ⟨m,A,cp⟩ := companion hm
  have size : finrank ℂ (Fin m → ℂ) = p.natDegree := (LinearMap.charpoly_natDegree _).symm.trans (congrArg natDegree cp)
  have nd : ¬ 2^(p.natDegree+1) ∣ finrank ℂ (Fin m → ℂ) := by
    rw [size]
    exact fun h => (Nat.le_of_dvd hp h).not_gt ((Nat.lt_succ_self _).trans Nat.lt_two_pow_self)
  obtain ⟨a,v,hv,e⟩ := powers p.natDegree _ nd A.toLin'
  have ev : End.HasEigenvector A.toLin' a v := ⟨End.mem_eigenspace_iff.mpr e,hv⟩
  have root := (End.hasEigenvalue_iff_isRoot_charpoly _ _).mp (End.hasEigenvalue_of_hasEigenvector ev)
  rw [cp] at root
  exact ⟨a,root⟩

/-- ana.complex.fundamental-algebra.proof-by-linear-algebra -/
theorem derksen {p : ℂ[X]} (hp : 0 < p.natDegree) : ∃ z, p.eval z = 0 := by
  have hn : p ≠ 0 := by intro e; simp [e] at hp
  have hl := leadingCoeff_ne_zero.mpr hn
  obtain ⟨z,hz⟩ := monicRoot (p := p * C p.leadingCoeff⁻¹)
    (by simpa [natDegree_mul_C (inv_ne_zero hl)] using hp) (monic_mul_leadingCoeff_inv hn)
  exact ⟨z,by simpa [hl] using hz⟩
end
end Arche.Lessons.ComplexAnalysis.Derksen

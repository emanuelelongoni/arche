import Mathlib

namespace Arche.Lessons.CertFour.LinBasics.DeterminantLaws

open Matrix Equiv Equiv.Perm

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [dec : DecidableEq ι]

/-- The determinant as the page defines it: `∑_σ sgn(σ) ∏_j a_{σ(j), j}`, the sign read in `F`. -/
def D (A : Matrix ι ι F) : F := ∑ σ : Perm ι, ((sign σ : ℤ) : F) * ∏ j, A (σ j) j

/-! ### Columns -/

/-- Each term takes one entry from column `j`. -/
theorem term_updateCol (A : Matrix ι ι F) (j : ι) (v : ι → F) (σ : Perm ι) :
    ∏ i, A.updateCol j v (σ i) i = v (σ j) * ∏ i ∈ Finset.univ.erase j, A (σ i) i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), updateCol_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [updateCol_ne (Finset.ne_of_mem_erase hi)]

theorem add_col (A : Matrix ι ι F) (j : ι) (u v : ι → F) :
    D (A.updateCol j (u + v)) = D (A.updateCol j u) + D (A.updateCol j v) := by
  simp only [D, term_updateCol, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by rw [Pi.add_apply]; ring

theorem smul_col (A : Matrix ι ι F) (j : ι) (c : F) (v : ι → F) :
    D (A.updateCol j (c • v)) = c * D (A.updateCol j v) := by
  simp only [D, term_updateCol, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

theorem sign_swap_mul {p q : ι} (h : p ≠ q) (σ : Perm ι) :
    ((sign (σ * swap p q) : ℤ) : F) = -((sign σ : ℤ) : F) := by
  rw [Perm.sign_mul, Perm.sign_swap h]
  simp

/-- With two equal columns, `σ` and `σ (p q)` give equal products with opposite signs. -/
theorem equal_cols (A : Matrix ι ι F) {p q : ι} (h : p ≠ q) (eq : ∀ i, A i p = A i q) : D A = 0 := by
  refine Finset.sum_involution (fun σ _ => σ * swap p q) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro σ _
    have same : ∏ j, A ((σ * swap p q) j) j = ∏ j, A (σ j) j := by
      rw [← Equiv.prod_comp (swap p q) fun j => A (σ j) j]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Perm.mul_apply]
      by_cases hp : j = p
      · rw [hp, swap_apply_left]; exact eq _
      by_cases hq : j = q
      · rw [hq, swap_apply_right]; exact (eq _).symm
      · rw [swap_apply_of_ne_of_ne hp hq]
    rw [same, sign_swap_mul h]
    ring
  · intro σ _ _ fixed
    have : swap p q = 1 := mul_eq_left.mp fixed
    exact h (swap_eq_one_iff.mp this)
  · intro σ _
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Only the identity contributes to `det I`. -/
theorem one : D (1 : Matrix ι ι F) = 1 := by
  rw [D, Finset.sum_eq_single 1]
  · simp [Matrix.one_apply]
  · intro σ _ hσ
    obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
      by_contra! all
      exact hσ (Equiv.ext all)
    have zero : ∏ j, (1 : Matrix ι ι F) (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (one_apply_ne hj)
    exact (congrArg (_ * ·) zero).trans (mul_zero _)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Replace each permutation by its inverse. -/
theorem transpose (A : Matrix ι ι F) : D Aᵀ = D A := by
  rw [D, D, ← Equiv.sum_comp (Equiv.inv (Perm ι))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Equiv.inv_apply, Perm.sign_inv]
  congr 1
  rw [← Equiv.prod_comp σ]
  exact Finset.prod_congr rfl fun j _ => by
    rw [transpose_apply, show σ⁻¹ (σ j) = j from σ.symm_apply_apply j]

/-! ### Multiplicativity -/

omit [Field F] [Fintype ι] in
theorem of_update (v : ι → ι → F) (j : ι) (w : ι → F) :
    (of (Function.update v j w))ᵀ = (of v)ᵀ.updateCol j w := by
  ext i k
  rw [transpose_apply, of_apply]
  by_cases h : k = j
  · subst h; rw [Function.update_self, updateCol_self]
  · rw [Function.update_of_ne h, updateCol_ne h]; rfl

/-- `det(v₁, …, v_n)` as an alternating multilinear function of the columns. -/
def alt : (ι → F) [⋀^ι]→ₗ[F] F where
  toFun v := D (of v)ᵀ
  map_update_add' := by
    intro inst v j x y
    obtain rfl : inst = dec := Subsingleton.elim _ _
    rw [of_update, of_update, of_update, add_col]
  map_update_smul' := by
    intro inst v j c x
    obtain rfl : inst = dec := Subsingleton.elim _ _
    rw [of_update, of_update, smul_col]
    rfl
  map_eq_zero_of_eq' v p q eq ne := equal_cols _ ne fun i => congrFun eq i

/-- A multilinear function that vanishes when two arguments coincide is `det B` times its value on
the standard basis. -/
theorem expand (f : (ι → F) [⋀^ι]→ₗ[F] F) (B : Matrix ι ι F) :
    f (fun j => B.col j) = D B * f (fun j => Pi.single j 1) := by
  -- expand each column in the basis
  have col : (fun j => B.col j) = fun j => ∑ i, B i j • (Pi.single i 1 : ι → F) := by
    funext j i
    simp [Finset.sum_apply, Pi.single_apply]
  have sum : f (fun j => B.col j) =
      ∑ r : ι → ι, (∏ j, B (r j) j) * f (fun j => Pi.single (r j) 1) := by
    rw [col]
    refine (f.toMultilinearMap.map_sum fun j i => B i j • (Pi.single i 1 : ι → F)).trans ?_
    exact Finset.sum_congr rfl fun r _ =>
      f.toMultilinearMap.map_smul_univ (fun j => B (r j) j) fun j => Pi.single (r j) 1
  -- terms with a repeated basis vector vanish, the others come from permutations
  have perms : ∑ σ : Perm ι, (∏ j, B (σ j) j) * f (fun j => Pi.single (σ j) 1) =
      ∑ r : ι → ι, (∏ j, B (r j) j) * f (fun j => Pi.single (r j) 1) := by
    refine Finset.sum_of_injOn (fun σ : Perm ι => (σ : ι → ι)) (fun _ _ _ _ h => DFunLike.coe_injective h)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ fun _ _ => rfl
    intro r _ hr
    have : ¬ Function.Injective r := fun inj => hr
      ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj), Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    rw [f.map_eq_zero_of_not_injective _ fun inj => this fun a b h => inj (congrArg (fun i => (Pi.single i 1 : ι → F)) h), mul_zero]
  -- exchanging arguments gives the sign
  rw [sum, ← perms, D, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have : f (fun j => Pi.single (σ j) 1) = ((sign σ : ℤ) : F) * f (fun j => Pi.single j 1) := by
    refine (f.map_perm (fun j => Pi.single j 1) σ).trans ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [this]
  ring

theorem mul (A B : Matrix ι ι F) : D (A * B) = D A * D B := by
  let f : (ι → F) [⋀^ι]→ₗ[F] F := alt.compLinearMap A.mulVecLin
  have h := expand f B
  have left : f (fun j => B.col j) = D (A * B) := rfl
  have right : f (fun j => Pi.single j 1) = D A := by
    change D (of fun j => A *ᵥ Pi.single j 1)ᵀ = D A
    congr 1
    ext i j
    rw [transpose_apply, of_apply, mulVec_single_one]
    rfl
  rw [← left, h, right, mul_comm]

/-- A singular matrix has a kernel vector `x`, so one column depends on the others. -/
theorem isUnit_iff (A : Matrix ι ι F) : (∃ B, A * B = 1 ∧ B * A = 1) ↔ D A ≠ 0 := by
  constructor
  · rintro ⟨B, h, _⟩ zero
    have := mul A B
    rw [h, one, zero, zero_mul] at this
    exact one_ne_zero this
  · intro ne
    by_contra singular
    have : ¬ Function.Injective (A *ᵥ ·) := by
      intro inj
      obtain ⟨u, hu⟩ := mulVec_injective_iff_isUnit.mp inj
      exact singular ⟨(u⁻¹).val, by rw [← hu, Units.mul_inv], by rw [← hu, Units.inv_mul]⟩
    obtain ⟨x, hx, x0⟩ : ∃ x, A *ᵥ x = 0 ∧ x ≠ 0 := by
      by_contra! all
      apply this
      intro v w h
      refine sub_eq_zero.mp (all _ ?_)
      rw [mulVec_sub, sub_eq_zero]
      exact h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp x0
    -- expand in column `j`: replaced by `∑ xᵢ aᵢ = 0`, only the term `i = j` survives
    let g : (ι → F) →ₗ[F] F :=
      { toFun := fun v => D (A.updateCol j v), map_add' := add_col A j, map_smul' := smul_col A j }
    have total : g (∑ i, x i • A.col i) = x j * D A := by
      rw [map_sum, Finset.sum_eq_single j]
      · rw [map_smul, smul_eq_mul]
        change x j * D (A.updateCol j (A.col j)) = _
        congr 2
        ext a b
        by_cases h : b = j
        · subst h; rw [updateCol_self]; rfl
        · rw [updateCol_ne h]
      · intro i _ hi
        rw [map_smul]
        change x i • D (A.updateCol j (A.col i)) = 0
        rw [equal_cols _ hi fun a => by rw [updateCol_self, updateCol_ne hi]; rfl, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have zero : ∑ i, x i • A.col i = 0 := by
      rw [← hx]
      ext a
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [zero, map_zero] at total
    exact (mul_ne_zero hj ne) total.symm

/-! ### Blocks -/

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- The diagonal block of the indices `i` with `b i = a`. -/
def diagBlock (A : Matrix ι ι F) (b : ι → κ) (a : κ) : Matrix {i // b i = a} {i // b i = a} F :=
  of fun i j => A i.1 j.1

omit [Fintype κ] in
/-- If each column takes its row from its own block or an earlier one, it takes it from its own:
the rows of the first blocks are used up by the columns of the first blocks. -/
theorem preserves (b : ι → κ) (σ : Perm ι) (h : ∀ j, b (σ j) ≤ b j) (j : ι) : b (σ j) = b j := by
  refine le_antisymm (h j) (le_of_not_gt fun lt => ?_)
  let S : Finset ι := Finset.univ.filter fun i => b i ≤ b (σ j)
  have maps : S.image σ ⊆ S := by
    intro i hi
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h l).trans (Finset.mem_filter.mp hl).2⟩
  have all : S.image σ = S :=
    Finset.eq_of_subset_of_card_le maps (Finset.card_image_of_injective S σ.injective).ge
  have mem : σ j ∈ S.image σ := by
    rw [all]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  obtain ⟨l, hl, e⟩ := Finset.mem_image.mp mem
  rw [σ.injective e] at hl
  exact absurd (Finset.mem_filter.mp hl).2 (not_le_of_gt lt)

/-- The permutation that acts on each block by a given one. -/
def glue (b : ι → κ) : (∀ a, Perm {i // b i = a}) →* Perm ι where
  toFun τ :=
    { toFun := fun i => (τ (b i) ⟨i, rfl⟩).1
      invFun := fun i => ((τ (b i))⁻¹ ⟨i, rfl⟩).1
      left_inv := fun i => by
        have key : ∀ (a : κ) (x : {i // b i = a}), ((τ (b x.1))⁻¹ ⟨x.1, rfl⟩).1 = ((τ a)⁻¹ x).1 := by
          rintro _ ⟨x, rfl⟩; rfl
        exact (key (b i) (τ (b i) ⟨i, rfl⟩)).trans
          (congrArg Subtype.val ((τ (b i)).symm_apply_apply _))
      right_inv := fun i => by
        have key : ∀ (a : κ) (x : {i // b i = a}), (τ (b x.1) ⟨x.1, rfl⟩).1 = (τ a x).1 := by
          rintro _ ⟨x, rfl⟩; rfl
        exact (key (b i) ((τ (b i))⁻¹ ⟨i, rfl⟩)).trans
          (congrArg Subtype.val ((τ (b i)).apply_symm_apply _)) }
  map_one' := rfl
  map_mul' τ τ' := by
    ext i
    have key : ∀ (a : κ) (x : {i // b i = a}), (τ (b x.1) ⟨x.1, rfl⟩).1 = (τ a x).1 := by
      rintro _ ⟨x, rfl⟩; rfl
    exact (key (b i) (τ' (b i) ⟨i, rfl⟩)).symm

omit [Fintype ι] dec [Fintype κ] [LinearOrder κ] in
theorem glue_apply (b : ι → κ) (τ : ∀ a, Perm {i // b i = a}) (a : κ) (x : {i // b i = a}) :
    glue b τ x.1 = (τ a x).1 := by
  obtain ⟨x, rfl⟩ := x
  rfl

/-- The sign is the product of the signs on the blocks. -/
theorem sign_glue (b : ι → κ) (τ : ∀ a, Perm {i // b i = a}) :
    sign (glue b τ) = ∏ a, sign (τ a) := by
  let s : (∀ a, Perm {i // b i = a}) →* ℤˣ :=
    { toFun := fun τ => ∏ a, sign (τ a)
      map_one' := by simp
      map_mul' := fun τ τ' => by simp [Finset.prod_mul_distrib] }
  have : (sign : Perm ι →* ℤˣ).comp (glue b) = s := by
    refine MonoidHom.pi_ext fun a ρ => ?_
    have one_block : glue b (Pi.mulSingle a ρ) = Perm.ofSubtype ρ := by
      ext i
      by_cases h : b i = a
      · rw [glue_apply b _ a ⟨i, h⟩, Pi.mulSingle_eq_same, Perm.ofSubtype_apply_of_mem ρ h]
      · rw [glue_apply b _ (b i) ⟨i, rfl⟩, Pi.mulSingle_eq_of_ne h,
          Perm.ofSubtype_apply_of_not_mem ρ h]
        rfl
    change sign (glue b (Pi.mulSingle a ρ)) = ∏ c, sign ((Pi.mulSingle a ρ : ∀ a, Perm {i // b i = a}) c)
    rw [one_block, Perm.sign_ofSubtype, Finset.prod_eq_single a]
    · rw [Pi.mulSingle_eq_same]
    · intro c _ hc
      rw [Pi.mulSingle_eq_of_ne hc, Perm.sign_one]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact DFunLike.congr_fun this τ

omit [Fintype ι] dec [Fintype κ] [LinearOrder κ] in
theorem glue_injective (b : ι → κ) : Function.Injective (glue b) := by
  intro τ τ' h
  funext a
  ext x
  rw [← glue_apply, ← glue_apply, h]

/-- Block upper triangular matrices. -/
theorem upper (A : Matrix ι ι F) (b : ι → κ) (h : ∀ i j, b j < b i → A i j = 0) :
    D A = ∏ a, D (diagBlock A b a) := by
  -- multiply out the product of the alternating sums of the blocks
  have right : ∏ a, D (diagBlock A b a) =
      ∑ τ : ∀ a, Perm {i // b i = a}, ((sign (glue b τ) : ℤ) : F) * ∏ j, A (glue b τ j) j := by
    simp only [D]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib, sign_glue]
    congr 1
    · push_cast
      rfl
    · rw [← Fintype.prod_fiberwise b]
      refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun x _ => ?_
      rw [glue_apply b τ a x]
      rfl
  rw [right, D]
  symm
  refine Finset.sum_of_injOn (glue b) ((glue_injective b).injOn)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ fun _ _ => rfl
  -- a permutation that does not preserve the blocks has a zero factor
  intro σ _ hσ
  by_contra ne
  apply hσ
  have nonzero : ∀ j, A (σ j) j ≠ 0 := fun j zero =>
    ne ((congrArg (((sign σ : ℤ) : F) * ·) (Finset.prod_eq_zero (f := fun i => A (σ i) i)
      (Finset.mem_univ j) zero)).trans
      (mul_zero _))
  have keep := preserves b σ fun j => le_of_not_gt fun lt => nonzero j (h _ _ lt)
  refine ⟨fun a => σ.subtypePerm fun i => by rw [keep i], Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
  ext i
  rfl

/-- Block lower triangular matrices, by transposition. -/
theorem lower (A : Matrix ι ι F) (b : ι → κ) (h : ∀ i j, b i < b j → A i j = 0) :
    D A = ∏ a, D (diagBlock A b a) := by
  rw [← transpose A, upper Aᵀ b fun i j lt => h j i lt]
  exact Finset.prod_congr rfl fun a _ => transpose (diagBlock A b a)

/-- A block of size one. -/
theorem single_block {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (a : Fin n) :
    D (diagBlock A id a) = A a a := by
  have : Unique {i : Fin n // id i = a} := ⟨⟨⟨a, rfl⟩⟩, fun x => Subtype.ext x.2⟩
  rw [D, Fintype.sum_unique, Fintype.prod_unique]
  have : (default : Perm {i : Fin n // id i = a}) = 1 := Subsingleton.elim _ _
  rw [this, Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Subsingleton.elim (default : {i : Fin n // id i = a}) ⟨a, rfl⟩]
  rfl

/-- grp.linear.determinant-laws.proof-expand-the-alternating-sum.

For `D A = ∑_σ sgn(σ) ∏_j a_{σ(j), j}` on `n × n` matrices over a field: `D` is linear in each
column and each row, vanishes when two columns or two rows coincide, `D I = 1`, `D Aᵀ = D A`,
`D (AB) = D A · D B`, `A` is invertible exactly when `D A ≠ 0`, and for a matrix that is block upper
or block lower triangular `D A` is the product of the `D` of the diagonal blocks, which for a
triangular matrix is the product of the diagonal entries. -/
theorem laws (F : Type*) [Field F] (n : ℕ) :
    ((∀ (A : Matrix (Fin n) (Fin n) F) j u v,
        D (A.updateCol j (u + v)) = D (A.updateCol j u) + D (A.updateCol j v)) ∧
      (∀ (A : Matrix (Fin n) (Fin n) F) j c v,
        D (A.updateCol j (c • v)) = c * D (A.updateCol j v)) ∧
      (∀ (A : Matrix (Fin n) (Fin n) F) p q, p ≠ q → (∀ i, A i p = A i q) → D A = 0) ∧
      D (1 : Matrix (Fin n) (Fin n) F) = 1 ∧
      (∀ A : Matrix (Fin n) (Fin n) F, D Aᵀ = D A) ∧
      (∀ (A : Matrix (Fin n) (Fin n) F) i u v,
        D (A.updateRow i (u + v)) = D (A.updateRow i u) + D (A.updateRow i v)) ∧
      (∀ (A : Matrix (Fin n) (Fin n) F) i c v,
        D (A.updateRow i (c • v)) = c * D (A.updateRow i v)) ∧
      (∀ (A : Matrix (Fin n) (Fin n) F) p q, p ≠ q → (∀ j, A p j = A q j) → D A = 0)) ∧
    ((∀ A B : Matrix (Fin n) (Fin n) F, D (A * B) = D A * D B) ∧
      ∀ A : Matrix (Fin n) (Fin n) F, (∃ B, A * B = 1 ∧ B * A = 1) ↔ D A ≠ 0) ∧
    ((∀ (k : ℕ) (b : Fin n → Fin k) (A : Matrix (Fin n) (Fin n) F),
        ((∀ i j, b j < b i → A i j = 0) ∨ ∀ i j, b i < b j → A i j = 0) →
          D A = ∏ a, D (of fun (i j : {i // b i = a}) => A i.1 j.1)) ∧
      ∀ A : Matrix (Fin n) (Fin n) F,
        ((∀ i j, j < i → A i j = 0) ∨ ∀ i j, i < j → A i j = 0) → D A = ∏ i, A i i) := by
  refine ⟨⟨add_col, smul_col, fun A p q => equal_cols A, one, transpose, ?_, ?_, ?_⟩,
    ⟨mul, isUnit_iff⟩, ?_, ?_⟩
  · intro A i u v
    simp only [← transpose (A.updateRow i _), ← updateCol_transpose, add_col]
  · intro A i c v
    simp only [← transpose (A.updateRow i _), ← updateCol_transpose, smul_col]
  · intro A p q ne eq
    rw [← transpose]
    exact equal_cols Aᵀ ne eq
  · rintro k b A (h | h)
    · exact upper A b h
    · exact lower A b h
  · rintro A (h | h)
    · rw [upper A id h]
      exact Finset.prod_congr rfl fun a _ => single_block A a
    · rw [lower A id h]
      exact Finset.prod_congr rfl fun a _ => single_block A a

end Arche.Lessons.CertFour.LinBasics.DeterminantLaws

import Arche.Lessons.CliffordAlgebras.SharedA
import Arche.Lessons.NoncommutativeRings.Quaternions

/-! Certificate for `ring.clifford.periodicity.proof`: two, four and eight more generators.
The complex algebra `C_n ⊗ ℂ` is written `ℂ ⊗[ℝ] C n`, so that `ℂ` acts on the left factor. -/

namespace Arche.Lessons.CliffordAlgebras.Periodicity

open CliffordAlgebra Module Universal SharedA Defs
open scoped TensorProduct Quaternion

/-! ### Step 1: two generators -/

lemma std_ortho_neg {n : ℕ} : ∀ i j, i ≠ j → (negForm n).IsOrtho (stdBasis n i) (stdBasis n j) :=
  fun i j h => by simpa using negForm_ortho (single_inner h)

lemma std_ortho_pos {n : ℕ} : ∀ i j, i ≠ j → (posForm n).IsOrtho (stdBasis n i) (stdBasis n j) :=
  fun i j h => by simpa using posForm_ortho (single_inner h)

theorem finrank_C (n : ℕ) : finrank ℝ (C n) = 2 ^ n := finrank_eq _ std_ortho_neg

theorem finrank_C' (n : ℕ) : finrank ℝ (C' n) = 2 ^ n := finrank_eq _ std_ortho_pos

/-- A homomorphism from `C_n` is given by anticommuting elements with the square `-1`. -/
theorem lift_C {n : ℕ} {A : Type*} [Ring A] [Algebra ℝ A] (a : Fin n → A)
    (sq : ∀ i, a i * a i = -1) (anti : ∀ i j, i ≠ j → a i * a j = -(a j * a i)) :
    ∃ F : C n →ₐ[ℝ] A, ∀ i, F (e i) = a i := by
  obtain ⟨F, hF⟩ := exists_lift_basis (stdBasis n) (q := negForm n) std_ortho_neg a
    (fun i => by simp [sq]) anti
  exact ⟨F, fun i => by simpa [e] using hF i⟩

/-- A homomorphism from `C'_n` is given by anticommuting elements with the square `1`. -/
theorem lift_C' {n : ℕ} {A : Type*} [Ring A] [Algebra ℝ A] (a : Fin n → A)
    (sq : ∀ i, a i * a i = 1) (anti : ∀ i j, i ≠ j → a i * a j = -(a j * a i)) :
    ∃ F : C' n →ₐ[ℝ] A, ∀ i, F (e' i) = a i := by
  obtain ⟨F, hF⟩ := exists_lift_basis (stdBasis n) (q := posForm n) std_ortho_pos a
    (fun i => by simp [sq]) anti
  exact ⟨F, fun i => by simpa [e'] using hF i⟩

/-- A subalgebra that contains the generators is everything. -/
lemma gen_C {n : ℕ} (S : Subalgebra ℝ (C n)) (h : ∀ i, e i ∈ S) (x : C n) : x ∈ S := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact S.algebraMap_mem r
  | ι v =>
    rw [← (stdBasis n).sum_equivFun v, map_sum]
    refine S.sum_mem fun i _ => ?_
    rw [map_smul, stdBasis_apply]
    exact S.smul_mem (h i) _
  | mul a b ha hb => exact S.mul_mem ha hb
  | add a b ha hb => exact S.add_mem ha hb

lemma gen_C' {n : ℕ} (S : Subalgebra ℝ (C' n)) (h : ∀ i, e' i ∈ S) (x : C' n) : x ∈ S := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact S.algebraMap_mem r
  | ι v =>
    rw [← (stdBasis n).sum_equivFun v, map_sum]
    refine S.sum_mem fun i _ => ?_
    rw [map_smul, stdBasis_apply]
    exact S.smul_mem (h i) _
  | mul a b ha hb => exact S.mul_mem ha hb
  | add a b ha hb => exact S.add_mem ha hb

/-- `C_2 ≅ ℍ`. -/
theorem C_two : Nonempty (C 2 ≃ₐ[ℝ] ℍ[ℝ]) := by
  let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  obtain ⟨F, hF⟩ := lift_C ![i, j] (by intro l; fin_cases l <;> ext <;> simp [i, j])
    (by intro l m h; fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | (ext <;> simp [i, j]))
  have surj : Function.Surjective F := by
    intro x
    refine ⟨x.re • 1 + x.imI • e 0 + x.imJ • e 1 + x.imK • (e 0 * e 1), ?_⟩
    simp only [map_add, map_smul, map_mul, map_one, hF]
    ext <;> simp [i, j]
  obtain ⟨T, -⟩ := equiv_of_surj F surj (by rw [finrank_C, Quaternion.finrank_eq_four]; norm_num)
    (by rw [finrank_C]; norm_num)
  exact ⟨T⟩

/-- `C'_2 ≅ M_2(ℝ)`. -/
theorem C'_two : Nonempty (C' 2 ≃ₐ[ℝ] Mat 2 ℝ) := by
  obtain ⟨F, hF⟩ := lift_C' (A := Mat 2 ℝ) ![!![1, 0; 0, -1], !![0, 1; 1, 0]]
    (by intro l; fin_cases l <;> simp [Matrix.one_fin_two])
    (by intro l m h; fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | simp)
  have surj : Function.Surjective F := by
    intro x
    refine ⟨((x 0 0 + x 1 1) / 2) • 1 + ((x 0 0 - x 1 1) / 2) • e' 0 + ((x 0 1 + x 1 0) / 2) • e' 1 +
      ((x 0 1 - x 1 0) / 2) • (e' 0 * e' 1), ?_⟩
    simp only [map_add, map_smul, map_mul, map_one, hF]
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> ring
  obtain ⟨T, -⟩ := equiv_of_surj F surj (by rw [finrank_C', finrank_matrix]; simp)
    (by rw [finrank_C']; norm_num)
  exact ⟨T⟩

/-! ### Step 2: adding two generators -/

section AddTwo
variable {A B : Type*} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B] {n : ℕ}

/-- The old generators times `f₁f₂`, and then the two new ones. -/
noncomputable def newGen (g : Fin n → A) (f : Fin 2 → B) : Fin (n + 2) → A ⊗[ℝ] B :=
  Fin.append (fun i => g i ⊗ₜ (f 0 * f 1)) (fun i => 1 ⊗ₜ f i)

variable {g : Fin n → A} {f : Fin 2 → B} {s : ℝ}

/-- `(f₁f₂)² = -1` when both squares are the same sign. -/
lemma prod_sq (hs : s * s = 1) (fs : ∀ i, f i * f i = algebraMap ℝ B s) (fa : f 0 * f 1 = -(f 1 * f 0)) :
    (f 0 * f 1) * (f 0 * f 1) = -1 := by
  calc _ = f 0 * (f 1 * f 0) * f 1 := by noncomm_ring
    _ = f 0 * (-(f 0 * f 1)) * f 1 := by rw [fa, neg_neg]
    _ = -((f 0 * f 0) * (f 1 * f 1)) := by noncomm_ring
    _ = -1 := by rw [fs, fs, ← map_mul, hs, map_one]

omit [Algebra ℝ B] in
/-- `f₁f₂` anticommutes with `f₁` and `f₂`. -/
lemma prod_anti (fa : f 0 * f 1 = -(f 1 * f 0)) (i : Fin 2) :
    (f 0 * f 1) * f i = -(f i * (f 0 * f 1)) := by
  fin_cases i
  · change (f 0 * f 1) * f 0 = -(f 0 * (f 0 * f 1))
    conv_rhs => rw [fa]
    noncomm_ring
  · change (f 0 * f 1) * f 1 = -(f 1 * (f 0 * f 1))
    conv_lhs => rw [fa]
    noncomm_ring

lemma newGen_sq (hs : s * s = 1) (gs : ∀ i, g i * g i = algebraMap ℝ A (-s))
    (fs : ∀ i, f i * f i = algebraMap ℝ B s) (fa : f 0 * f 1 = -(f 1 * f 0)) (i : Fin (n + 2)) :
    newGen g f i * newGen g f i = algebraMap ℝ _ s := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [newGen, Fin.append_left, Algebra.TensorProduct.tmul_mul_tmul, gs, prod_sq hs fs fa]
    simp [Algebra.TensorProduct.algebraMap_apply, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  · simp only [newGen, Fin.append_right, Algebra.TensorProduct.tmul_mul_tmul, fs, one_mul]
    exact ((Algebra.TensorProduct.includeRight (R := ℝ) (A := A) (B := B)).commutes s)

lemma newGen_anti (ga : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (fa : f 0 * f 1 = -(f 1 * f 0)) (i j : Fin (n + 2)) (h : i ≠ j) :
    newGen g f i * newGen g f j = -(newGen g f j * newGen g f i) := by
  revert h
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro h <;>
    simp only [newGen, Fin.append_left, Fin.append_right, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
  · rw [ga i j (fun e => h (by rw [e])), TensorProduct.neg_tmul]
  · rw [prod_anti fa, TensorProduct.tmul_neg]
  · rw [prod_anti fa, TensorProduct.tmul_neg, neg_neg]
  · have fa' : ∀ i j : Fin 2, i ≠ j → f i * f j = -(f j * f i) := by
      intro i j h
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl h | exact fa | (change f 1 * f 0 = -(f 0 * f 1); rw [fa, neg_neg])
    rw [fa' i j (fun e => h (by rw [e])), TensorProduct.tmul_neg]

/-- A subalgebra with the new generators is everything, if the `g` and the `f` generate. -/
lemma newGen_gen (hs : s * s = 1) (fs : ∀ i, f i * f i = algebraMap ℝ B s)
    (fa : f 0 * f 1 = -(f 1 * f 0))
    (gg : ∀ S : Subalgebra ℝ A, (∀ i, g i ∈ S) → S = ⊤)
    (fg : ∀ S : Subalgebra ℝ B, (∀ i, f i ∈ S) → S = ⊤)
    (S : Subalgebra ℝ (A ⊗[ℝ] B)) (h : ∀ i, newGen g f i ∈ S) : S = ⊤ := by
  -- `1 ⊗ B`
  have right : ∀ b : B, (1 : A) ⊗ₜ[ℝ] b ∈ S := by
    have := fg (S.comap (Algebra.TensorProduct.includeRight (R := ℝ) (A := A) (B := B)))
      (fun i => by simpa [newGen] using h (Fin.natAdd n i))
    intro b
    exact (this ▸ Algebra.mem_top : b ∈ S.comap _)
  -- `g i ⊗ 1`
  have left : ∀ a : A, a ⊗ₜ[ℝ] (1 : B) ∈ S := by
    have := gg (S.comap (Algebra.TensorProduct.includeLeft (R := ℝ) (S := ℝ) (A := A) (B := B)))
      (fun i => by
        have h1 := S.mul_mem (h (Fin.castAdd 2 i)) (right (-(f 0 * f 1)))
        simp only [newGen, Fin.append_left, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_neg,
          prod_sq hs fs fa, neg_neg] at h1
        exact h1)
    intro a
    exact (this ▸ Algebra.mem_top : a ∈ S.comap _)
  refine Algebra.eq_top_iff.2 fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b => simpa using S.mul_mem (left a) (right b)
  | add x y hx hy => exact S.add_mem hx hy

end AddTwo

lemma top_C {n : ℕ} (S : Subalgebra ℝ (C n)) (h : ∀ i, e i ∈ S) : S = ⊤ :=
  Algebra.eq_top_iff.2 (gen_C S h)

lemma top_C' {n : ℕ} (S : Subalgebra ℝ (C' n)) (h : ∀ i, e' i ∈ S) : S = ⊤ :=
  Algebra.eq_top_iff.2 (gen_C' S h)

/-- `C_{n+2} ≅ C'_n ⊗ C_2`. -/
theorem add_two_C (n : ℕ) : ∃ T : C (n + 2) ≃ₐ[ℝ] C' n ⊗[ℝ] C 2,
    ∀ i, T (e i) = newGen (e' (n := n)) (e (n := 2)) i := by
  have hs : (-1 : ℝ) * -1 = 1 := by norm_num
  have fs : ∀ i : Fin 2, (e i : C 2) * e i = algebraMap ℝ _ (-1) := fun i => by simp [e_sq]
  have fa : (e 0 : C 2) * e 1 = -(e 1 * e 0) := e_anticomm (by decide)
  obtain ⟨F, hF⟩ := lift_C (newGen (e' (n := n)) (e (n := 2)))
    (fun i => by
      rw [newGen_sq hs (fun i => by simp [e'_sq]) fs fa, map_neg, map_one])
    (newGen_anti (fun i j h => e'_anticomm h) fa)
  have surj : Function.Surjective F := by
    rw [← AlgHom.range_eq_top]
    exact newGen_gen hs fs fa top_C' top_C _ (fun i => ⟨_, hF i⟩)
  obtain ⟨T, hT⟩ := equiv_of_surj F surj
    (by rw [finrank_tensorProduct, finrank_C, finrank_C', finrank_C, pow_add])
    (by rw [finrank_C]; positivity)
  exact ⟨T, fun i => (hT _).trans (hF i)⟩

/-- `C'_{n+2} ≅ C_n ⊗ C'_2`. -/
theorem add_two_C' (n : ℕ) : ∃ T : C' (n + 2) ≃ₐ[ℝ] C n ⊗[ℝ] C' 2,
    ∀ i, T (e' i) = newGen (e (n := n)) (e' (n := 2)) i := by
  have hs : (1 : ℝ) * 1 = 1 := by norm_num
  have fs : ∀ i : Fin 2, (e' i : C' 2) * e' i = algebraMap ℝ _ 1 := fun i => by simp [e'_sq]
  have fa : (e' 0 : C' 2) * e' 1 = -(e' 1 * e' 0) := e'_anticomm (by decide)
  obtain ⟨F, hF⟩ := lift_C' (newGen (e (n := n)) (e' (n := 2)))
    (fun i => by
      rw [newGen_sq hs (fun i => by simp [e_sq]) fs fa, map_one])
    (newGen_anti (fun i j h => e_anticomm h) fa)
  have surj : Function.Surjective F := by
    rw [← AlgHom.range_eq_top]
    exact newGen_gen hs fs fa top_C top_C' _ (fun i => ⟨_, hF i⟩)
  obtain ⟨T, hT⟩ := equiv_of_surj F surj
    (by rw [finrank_tensorProduct, finrank_C, finrank_C', finrank_C', pow_add])
    (by rw [finrank_C']; positivity)
  exact ⟨T, fun i => (hT _).trans (hF i)⟩

/-- Part (a), first isomorphism. -/
theorem partA (n : ℕ) : Nonempty (C (n + 2) ≃ₐ[ℝ] C' n ⊗[ℝ] ℍ[ℝ]) := by
  obtain ⟨T, -⟩ := add_two_C n
  obtain ⟨S⟩ := C_two
  exact ⟨T.trans (Algebra.TensorProduct.congr AlgEquiv.refl S)⟩

/-- Part (a), second isomorphism. -/
theorem partA' (n : ℕ) : Nonempty (C' (n + 2) ≃ₐ[ℝ] C n ⊗[ℝ] Mat 2 ℝ) := by
  obtain ⟨T, -⟩ := add_two_C' n
  obtain ⟨S⟩ := C'_two
  exact ⟨T.trans (Algebra.TensorProduct.congr AlgEquiv.refl S)⟩

/-! ### Step 3: adding four generators -/

/-- `M_2(ℝ) ⊗ ℍ ≅ M_2(ℍ)`. -/
noncomputable def realQuat : Mat 2 ℝ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℝ] Mat 2 ℍ[ℝ] :=
  (Algebra.TensorProduct.comm ℝ (Mat 2 ℝ) ℍ[ℝ]).trans (tensorMat ℍ[ℝ] 2)

/-- Part (b). -/
theorem partB (n : ℕ) : Nonempty (C (n + 4) ≃ₐ[ℝ] C n ⊗[ℝ] Mat 2 ℍ[ℝ]) := by
  obtain ⟨T⟩ := partA (n + 2)
  obtain ⟨S⟩ := partA' n
  exact ⟨T.trans <| (Algebra.TensorProduct.congr S AlgEquiv.refl).trans <|
    (Algebra.TensorProduct.assoc ℝ ℝ ℝ (C n) (Mat 2 ℝ) ℍ[ℝ]).trans <|
      Algebra.TensorProduct.congr AlgEquiv.refl realQuat⟩

/-! ### Step 4: two quaternion algebras -/

/-- `ℍ ⊗ ℍ ≅ M_4(ℝ)`: `p ⊗ q` acts by `x ↦ p x q̄`, and the kernel is `0` because the tensor
product is simple. The proof is that of `x.ring.noncomm.quaternions.solution`, which is the same. -/
theorem quat_quat : Nonempty (ℍ[ℝ] ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℝ] Mat 4 ℝ) := by
  obtain ⟨-, -, h⟩ := NoncommutativeRings.Quaternions.matrices
  exact h

/-! ### Step 5: adding eight generators -/

/-- `M_2(ℍ) ⊗ M_2(ℍ) ≅ M_16(ℝ)`. -/
theorem matQuat_sq : Nonempty (Mat 2 ℍ[ℝ] ⊗[ℝ] Mat 2 ℍ[ℝ] ≃ₐ[ℝ] Mat 16 ℝ) := by
  obtain ⟨T⟩ := quat_quat
  exact ⟨(matTensorMat ℍ[ℝ] ℍ[ℝ] 2 2).trans <| T.mapMatrix.trans (matMat ℝ 4 4)⟩

/-- Part (c). -/
theorem partC (n : ℕ) : Nonempty (C (n + 8) ≃ₐ[ℝ] Mat 16 (C n)) := by
  obtain ⟨T⟩ := partB (n + 4)
  obtain ⟨S⟩ := partB n
  obtain ⟨R⟩ := matQuat_sq
  exact ⟨T.trans <| (Algebra.TensorProduct.congr S AlgEquiv.refl).trans <|
    (Algebra.TensorProduct.assoc ℝ ℝ ℝ (C n) (Mat 2 ℍ[ℝ]) (Mat 2 ℍ[ℝ])).trans <|
      (Algebra.TensorProduct.congr AlgEquiv.refl R).trans (tensorMat (C n) 16)⟩

/-! ### Step 6: complex coefficients -/

/-- `C'_n ⊗ ℂ ≅ C_n ⊗ ℂ`, by `e'_j ↦ e_j ⊗ i`. -/
theorem complex_swap (n : ℕ) : Nonempty (ℂ ⊗[ℝ] C' n ≃ₐ[ℂ] ℂ ⊗[ℝ] C n) := by
  obtain ⟨F, hF⟩ := lift_C' (fun j : Fin n => Complex.I ⊗ₜ[ℝ] (e j : C n))
    (fun j => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, e_sq, Complex.I_mul_I, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, neg_neg]; rfl)
    (fun i j h => by
      simp only [Algebra.TensorProduct.tmul_mul_tmul]
      rw [e_anticomm h, TensorProduct.tmul_neg])
  let G : ℂ ⊗[ℝ] C' n →ₐ[ℂ] ℂ ⊗[ℝ] C n :=
    Algebra.TensorProduct.lift (Algebra.ofId ℂ _) F (fun z x => Algebra.commutes z (F x))
  have hG : ∀ z x, G (z ⊗ₜ x) = z • F x := fun z x =>
    (Algebra.TensorProduct.lift_tmul _ _ _ z x).trans (Algebra.smul_def z (F x)).symm
  have right : ∀ x : C n, (1 : ℂ) ⊗ₜ[ℝ] x ∈ G.range := by
    have := top_C ((G.range.restrictScalars ℝ).comap
      (Algebra.TensorProduct.includeRight (R := ℝ) (A := ℂ) (B := C n))) (fun j => by
        refine ⟨(-Complex.I) ⊗ₜ e' j, ?_⟩
        change G _ = (1 : ℂ) ⊗ₜ[ℝ] (e j : C n)
        rw [hG, hF, TensorProduct.smul_tmul']
        simp)
    intro x
    exact (this ▸ Algebra.mem_top : x ∈ (G.range.restrictScalars ℝ).comap _)
  have surj : Function.Surjective G := by
    intro x
    change x ∈ G.range
    induction x using TensorProduct.inductionOn with
    | tmul z x =>
      have := G.range.smul_mem (right x) z
      rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at this
    | add x y hx hy => exact G.range.add_mem hx hy
  obtain ⟨T, -⟩ := equiv_of_surj G surj
    (by rw [finrank_baseChange, finrank_baseChange, finrank_C, finrank_C'])
    (by rw [finrank_baseChange, finrank_C']; positivity)
  exact ⟨T⟩

/-- `M_2(ℝ) ⊗ ℂ ≅ M_2(ℂ)` over `ℂ`. -/
theorem complex_mat : Nonempty (ℂ ⊗[ℝ] Mat 2 ℝ ≃ₐ[ℂ] Mat 2 ℂ) := by
  let T := tensorMat ℂ 2
  refine ⟨AlgEquiv.ofLinearEquiv
    { T.toLinearEquiv with
      map_smul' := fun z x => ?_ } (fun x y => T.map_mul x y)⟩
  change T (z • x) = z • T x
  induction x using TensorProduct.inductionOn with
  | tmul w M =>
    simp only [T, tensorMat, TensorProduct.smul_tmul', matrixEquivTensor_apply_symm]
    ext a b
    simp [mul_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- `ℍ ⊗ ℂ ≅ M_2(ℂ)`. -/
theorem complex_quat : Nonempty (ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] Mat 2 ℂ) := by
  obtain ⟨S⟩ := C_two
  obtain ⟨S'⟩ := C'_two
  obtain ⟨X⟩ := complex_swap 2
  obtain ⟨M⟩ := complex_mat
  exact ⟨(Algebra.TensorProduct.congr AlgEquiv.refl S.symm).trans <| X.symm.trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl S').trans M⟩

/-- `X ⊗ B ≅ X ⊗_K (K ⊗ B)` for a `K`-algebra `X`; below `K = ℂ`. -/
noncomputable def cancelScalars (K X B : Type*) [Field K] [Algebra ℝ K] [Ring X] [Ring B]
    [Algebra K X] [Algebra ℝ X] [IsScalarTower ℝ K X] [Algebra ℝ B] :
    X ⊗[ℝ] B ≃ₐ[K] X ⊗[K] (K ⊗[ℝ] B) :=
  AlgEquiv.ofLinearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange ℝ K K X B).symm
    (LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ => by simp))

/-- Part (d). -/
theorem partD (n : ℕ) : Nonempty (ℂ ⊗[ℝ] C (n + 2) ≃ₐ[ℂ] Mat 2 (ℂ ⊗[ℝ] C n)) := by
  obtain ⟨T⟩ := partA n
  obtain ⟨X⟩ := complex_swap n
  obtain ⟨Q⟩ := complex_quat
  -- `(C'_n ⊗ ℍ) ⊗ ℂ ≅ (C'_n ⊗ ℂ) ⊗_ℂ (ℍ ⊗ ℂ)`
  let D : ℂ ⊗[ℝ] (C' n ⊗[ℝ] ℍ[ℝ]) ≃ₐ[ℂ] (ℂ ⊗[ℝ] C' n) ⊗[ℂ] (ℂ ⊗[ℝ] ℍ[ℝ]) :=
    (Algebra.TensorProduct.assoc ℝ ℝ ℂ ℂ (C' n) ℍ[ℝ]).symm.trans
      (cancelScalars ℂ (ℂ ⊗[ℝ] C' n) ℍ[ℝ])
  exact ⟨(Algebra.TensorProduct.congr AlgEquiv.refl T).trans <| D.trans <|
    (Algebra.TensorProduct.congr X Q).trans
      (matrixEquivTensor (Fin 2) ℂ (ℂ ⊗[ℝ] C n)).symm⟩

/-- **`ring.clifford.periodicity.proof`**. All isomorphisms (a)–(d), for every `n ≥ 0`. The
tensor products have the usual product. -/
theorem periodicity (n : ℕ) :
    -- (a)
    (Nonempty (C (n + 2) ≃ₐ[ℝ] C' n ⊗[ℝ] ℍ[ℝ]) ∧
      Nonempty (C' (n + 2) ≃ₐ[ℝ] C n ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ)) ∧
    -- (b)
    Nonempty (C (n + 4) ≃ₐ[ℝ] C n ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ∧
    -- (c)
    Nonempty (C (n + 8) ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) (C n)) ∧
    -- (d)
    Nonempty (ℂ ⊗[ℝ] C (n + 2) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) (ℂ ⊗[ℝ] C n)) :=
  ⟨⟨partA n, partA' n⟩, partB n, partC n, partD n⟩

end Arche.Lessons.CliffordAlgebras.Periodicity

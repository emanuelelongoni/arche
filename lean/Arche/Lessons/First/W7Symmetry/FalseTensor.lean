import Arche.Lessons.First.W7Symmetry.BaseChange

/-!
# Two square roots of two

Certifies `fld.symmetry.false-tensor.witness`: `ℚ(√2) ⊗ ℚ(√2)` has zero divisors.
-/

namespace Arche.Lessons.First.W7Symmetry.FalseTensor

open Polynomial IntermediateField TensorProduct Module
open W7Extensions.OneElement W7Extensions.MinimalPolynomial

/-- The claim: the tensor product of two extensions of a field is a field. -/
def Claim : Prop :=
  ∀ (K E L : Type) [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L], IsField (E ⊗[K] L)

/-- The field `ℚ(√2)`, inside `ℝ`. -/
noncomputable abbrev F : IntermediateField ℚ ℝ := ℚ⟮√2⟯

/-- The element `√2` of the field. -/
noncomputable def s : F := AdjoinSimple.gen ℚ √2

theorem s_sq : s ^ 2 = 2 := Subtype.ext (Real.sq_sqrt (by norm_num))

theorem s_coe : (s : ℝ) = √2 := rfl

theorem s_ne : s ≠ 0 := fun h => by have := s_sq; norm_num [h] at this

theorem irred : Irreducible (X ^ 2 - C 2 : ℚ[X]) := by
  have hd : (X ^ 2 - C 2 : ℚ[X]).natDegree = 2 := natDegree_X_pow_sub_C _
  rw [(monic_X_pow_sub_C (2 : ℚ) two_ne_zero).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega) (by omega), Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have h : r ^ 2 = 2 := by simpa [sub_eq_zero] using isRoot_of_mem_roots hr
  have h' : (r : ℝ) ^ 2 = 2 := by exact_mod_cast h
  apply irrational_sqrt_two
  refine ⟨|r|, ?_⟩
  rw [Rat.cast_abs, ← h', Real.sqrt_sq_eq_abs]

theorem minpoly_s : minpoly ℚ s = X ^ 2 - C 2 := by
  have h := minimal_polynomial s _ (monic_X_pow_sub_C (2 : ℚ) two_ne_zero) (by simp [s_sq])
  exact (h.2.2 ((h.1.out 1 3).2 irred)).symm

theorem algebraic : IsAlgebraic ℚ s :=
  ⟨X ^ 2 - C 2, (monic_X_pow_sub_C (2 : ℚ) two_ne_zero).ne_zero, by simp [s_sq]⟩

/-- `1, √2` is a basis of `ℚ(√2)`. -/
noncomputable def pair : Basis (Fin 2) ℚ F :=
  (BaseChange.powersTop algebraic (BaseChange.gen_top ℚ √2)).reindex
    (finCongr (by rw [minpoly_s]; exact natDegree_X_pow_sub_C (2 : ℚ)))

theorem pair_apply (i : Fin 2) : pair i = s ^ (i : ℕ) := by
  rw [pair, Basis.reindex_apply]
  exact BaseChange.powersTop_apply algebraic (BaseChange.gen_top ℚ √2) _

/-- The basis `1 ⊗ 1, 1 ⊗ s, s ⊗ 1, s ⊗ s` over `ℚ`. -/
noncomputable def four : Basis (Fin 2 × Fin 2) ℚ (F ⊗[ℚ] F) := pair.tensorProduct pair

theorem four_apply (i j : Fin 2) : four (i, j) = (s ^ (i : ℕ)) ⊗ₜ (s ^ (j : ℕ)) := by
  rw [four, Basis.tensorProduct_apply, pair_apply, pair_apply]

/-- The difference is not `0`, because the basis elements are independent. -/
theorem u_ne : s ⊗ₜ 1 - 1 ⊗ₜ s ≠ (0 : F ⊗[ℚ] F) := by
  intro h
  have h1 : four (1, 0) - four (0, 1) = 0 := by simpa [four_apply] using h
  have h2 := congrArg (fun x => four.repr x (1, 0)) h1
  simp at h2

/-- The sum is not `0`, because the basis elements are independent. -/
theorem v_ne : s ⊗ₜ 1 + 1 ⊗ₜ s ≠ (0 : F ⊗[ℚ] F) := by
  intro h
  have h1 : four (1, 0) + four (0, 1) = 0 := by simpa [four_apply] using h
  have h2 := congrArg (fun x => four.repr x (1, 0)) h1
  simp at h2

/-- The number `2` can be moved from one side to the other. -/
theorem move_two : (2 : F) ⊗ₜ[ℚ] (1 : F) = 1 ⊗ₜ 2 := by
  have h : (2 : F) = (2 : ℚ) • 1 := by rw [Algebra.smul_def]; simp
  rw [h, smul_tmul]

theorem left_sq : (s ⊗ₜ 1 : F ⊗[ℚ] F) ^ 2 = 2 := by
  rw [Algebra.TensorProduct.tmul_pow, s_sq, one_pow]
  exact map_ofNat (Algebra.TensorProduct.includeLeft : F →ₐ[ℚ] F ⊗[ℚ] F) 2

theorem right_sq : (1 ⊗ₜ s : F ⊗[ℚ] F) ^ 2 = 2 := by
  rw [Algebra.TensorProduct.tmul_pow, s_sq, one_pow, ← move_two]
  exact map_ofNat (Algebra.TensorProduct.includeLeft : F →ₐ[ℚ] F ⊗[ℚ] F) 2

theorem uv : (s ⊗ₜ 1 - 1 ⊗ₜ s) * (s ⊗ₜ 1 + 1 ⊗ₜ s) = (0 : F ⊗[ℚ] F) := by
  calc _ = (s ^ 2) ⊗ₜ 1 - 1 ⊗ₜ (s ^ 2) := by
        have h (A B : F ⊗[ℚ] F) : (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
        rw [h, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
    _ = (0 : F ⊗[ℚ] F) := by rw [s_sq, move_two, sub_self]

/-- The four roots of `X² - 2`, by comparing coordinates in the basis `1 ⊗ 1, 1 ⊗ s` over the
left factor. -/
theorem roots (w : F ⊗[ℚ] F) (hw : w ^ 2 = 2) :
    w = s ⊗ₜ 1 ∨ w = -(s ⊗ₜ 1) ∨ w = 1 ⊗ₜ s ∨ w = -(1 ⊗ₜ s) := by
  let B : Basis (Fin 2) F (F ⊗[ℚ] F) := Algebra.TensorProduct.basis F pair
  have hB0 : B 0 = 1 := by
    rw [Algebra.TensorProduct.basis_apply, pair_apply]
    rfl
  have hB1 : B 1 = 1 ⊗ₜ s := by
    rw [Algebra.TensorProduct.basis_apply, pair_apply]
    simp
  obtain ⟨x, y, hxy⟩ : ∃ x y : F, w = x • B 0 + y • B 1 :=
    ⟨B.repr w 0, B.repr w 1, by rw [← Fin.sum_univ_two (fun i => B.repr w i • B i), B.sum_repr]⟩
  -- `ι x = x ⊗ 1`, and `t = 1 ⊗ s` satisfies `t² = 2`.
  let ι : F →ₐ[ℚ] F ⊗[ℚ] F := Algebra.TensorProduct.includeLeft
  have hι : ι 1 = 1 := rfl
  have h0 (c : F) : c • B 0 = ι c := by
    rw [hB0, Algebra.TensorProduct.one_def, smul_tmul', smul_eq_mul, mul_one]
    rfl
  have h1 (c : F) : c • B 1 = ι c * 1 ⊗ₜ s := by
    change _ = c ⊗ₜ 1 * 1 ⊗ₜ s
    rw [hB1, smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
  have hsq : (x ^ 2 + 2 * y ^ 2 - 2) • B 0 + (2 * x * y) • B 1 = 0 := by
    rw [hxy, h0, h1] at hw
    rw [h0, h1]
    have h2 (c : F) : ι (c ^ 2) = ι c ^ 2 := by
      rw [pow_two, pow_two, map_mul]
    simp only [map_add, map_sub, map_mul, h2, map_ofNat]
    linear_combination hw - (ι y) ^ 2 * right_sq
  have hc := Fintype.linearIndependent_iff.1 B.linearIndependent
    ![x ^ 2 + 2 * y ^ 2 - 2, 2 * x * y] (by simpa [Fin.sum_univ_two] using hsq)
  have e0 : x ^ 2 + 2 * y ^ 2 - 2 = 0 := hc 0
  have e1 : 2 * x * y = 0 := hc 1
  rcases mul_eq_zero.1 e1 with hx | hy
  · have hx : x = 0 := by simpa using hx
    have hy : y ^ 2 = 1 := by
      apply mul_left_cancel₀ (two_ne_zero (α := F))
      linear_combination e0 - x * hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hy.trans (one_pow 2).symm) with rfl | rfl
    · right; right; left; rw [hxy, h0, h1, hx, map_zero, zero_add, hι, one_mul]
    · right; right; right; rw [hxy, h0, h1, hx, map_zero, zero_add, map_neg, hι]; ring
  · have hx : x ^ 2 = s ^ 2 := by rw [s_sq]; linear_combination e0 - 2 * y * hy
    have hxs : x • B 0 = x ⊗ₜ 1 := by
      rw [hB0, Algebra.TensorProduct.one_def, smul_tmul', smul_eq_mul, mul_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx with rfl | rfl
    · left; rw [hxy, hy, hxs]; simp
    · right; left; rw [hxy, hy, hxs, neg_tmul]; simp

theorem two_ne : (2 : F ⊗[ℚ] F) ≠ 0 := by
  intro h
  have h1 : (2 : ℚ) • (1 : F ⊗[ℚ] F) = 0 := by rw [two_smul, one_add_one_eq_two, h]
  exact one_ne_zero ((smul_eq_zero.1 h1).resolve_left two_ne_zero)

theorem ne_neg {w : F ⊗[ℚ] F} (hw : w ^ 2 = 2) : w ≠ -w := by
  intro h
  apply two_ne
  have h1 : (2 : ℚ) • w = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel w
  have h2 : w = 0 := (smul_eq_zero.1 h1).resolve_left two_ne_zero
  exact hw.symm.trans (by rw [h2, pow_two, mul_zero])

/-- The four roots are different. -/
theorem four_roots : {w : F ⊗[ℚ] F | w ^ 2 = 2} =
      {s ⊗ₜ 1, -(s ⊗ₜ 1), 1 ⊗ₜ s, -(1 ⊗ₜ s)} ∧
    {w : F ⊗[ℚ] F | w ^ 2 = 2}.ncard = 4 := by
  classical
  have h : {w : F ⊗[ℚ] F | w ^ 2 = 2} = {s ⊗ₜ 1, -(s ⊗ₜ 1), 1 ⊗ₜ s, -(1 ⊗ₜ s)} := by
    ext w
    refine ⟨fun hw => by simpa using roots w hw, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact left_sq
    · exact (neg_sq _).trans left_sq
    · exact right_sq
    · exact (neg_sq _).trans right_sq
  refine ⟨h, ?_⟩
  have h1 : (s ⊗ₜ 1 : F ⊗[ℚ] F) ≠ 1 ⊗ₜ s := sub_ne_zero.1 u_ne
  have h2 : (s ⊗ₜ 1 : F ⊗[ℚ] F) ≠ -(1 ⊗ₜ s) := fun h => v_ne (by rw [h, neg_add_cancel])
  have h3 : -(s ⊗ₜ 1 : F ⊗[ℚ] F) ≠ 1 ⊗ₜ s := fun h => h2 (by rw [← h, neg_neg])
  have h4 : -(s ⊗ₜ 1 : F ⊗[ℚ] F) ≠ -(1 ⊗ₜ s) := fun h => h1 (neg_injective h)
  rw [h, Set.ncard_insert_of_notMem (by simp [ne_neg left_sq, h1, h2]),
    Set.ncard_insert_of_notMem (by simp [h3, h1]), Set.ncard_pair (ne_neg right_sq)]

/-- `fld.symmetry.false-tensor.witness`. For `s = √2` and `K = ℚ` the four products are a basis,
`u = s ⊗ 1 - 1 ⊗ s` and `v = s ⊗ 1 + 1 ⊗ s` are not `0` and have the product `0`, so the claim is
false. The polynomial `X² - 2` has exactly four roots in the tensor product, while in a field two
roots agree up to the sign. -/
theorem witness :
    ((s : ℝ) = √2 ∧ ∃ B : Basis (Fin 2 × Fin 2) ℚ (F ⊗[ℚ] F), B (0, 0) = 1 ⊗ₜ 1 ∧
      B (1, 0) = s ⊗ₜ 1 ∧ B (0, 1) = 1 ⊗ₜ s ∧ B (1, 1) = s ⊗ₜ s) ∧
    (s ⊗ₜ 1 - 1 ⊗ₜ s ≠ (0 : F ⊗[ℚ] F) ∧ s ⊗ₜ 1 + 1 ⊗ₜ s ≠ (0 : F ⊗[ℚ] F) ∧
      (s ⊗ₜ 1 - 1 ⊗ₜ s) * (s ⊗ₜ 1 + 1 ⊗ₜ s) = (0 : F ⊗[ℚ] F)) ∧
    ¬ IsField (F ⊗[ℚ] F) ∧ ¬ Claim ∧
    ({w : F ⊗[ℚ] F | w ^ 2 = 2} = {s ⊗ₜ 1, -(s ⊗ₜ 1), 1 ⊗ₜ s, -(1 ⊗ₜ s)} ∧
      {w : F ⊗[ℚ] F | w ^ 2 = 2}.ncard = 4) ∧
    ∀ (M : Type*) [Field M] (x y : M), x ^ 2 = 2 → y ^ 2 = 2 → y = x ∨ y = -x := by
  have hF : ¬ IsField (F ⊗[ℚ] F) := fun h => by
    obtain ⟨u', hu⟩ := h.mul_inv_cancel u_ne
    apply v_ne
    linear_combination u' * uv - (s ⊗ₜ 1 + 1 ⊗ₜ s : F ⊗[ℚ] F) * hu
  exact ⟨⟨s_coe, four, by simp [four_apply], by simp [four_apply], by simp [four_apply],
    by simp [four_apply]⟩, ⟨u_ne, v_ne, uv⟩, hF, fun h => hF (h ℚ F F), four_roots,
    fun M _ x y hx hy => sq_eq_sq_iff_eq_or_eq_neg.1 (hy.trans hx.symm)⟩

end Arche.Lessons.First.W7Symmetry.FalseTensor

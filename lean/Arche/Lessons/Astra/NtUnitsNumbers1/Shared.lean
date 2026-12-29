import Mathlib

namespace Arche.Lessons.Astra.NtUnitsNumbers1.Shared
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open NumberField NumberField.InfinitePlace Module
open scoped IntermediateField nonZeroDivisors

/- The power basis and the signature use the same construction as in
   NumberFieldUnits.CubeRootTwo, now for θ³ = 6. -/
/-- The real cube root of `6`. -/
noncomputable def θ : ℝ := (6:ℝ)^((1:ℝ)/3)

lemma θ_cube : θ^3 = 6 := by
  rw [θ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

lemma θ_pos : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _

lemma θ_unique {x : ℝ} (h : x^3 = 6) : x = θ :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective (by simp only [h, θ_cube])

/-- `K = ℚ(θ)`. -/
noncomputable abbrev K : IntermediateField ℚ ℝ := ℚ⟮θ⟯

lemma θ_integral : IsIntegral ℤ θ := IsIntegral.of_pow (n := 3) (by norm_num) (by
  rw [θ_cube]; exact_mod_cast isIntegral_algebraMap (A := ℝ) (x := (6:ℤ)))

lemma θ_integralQ : IsIntegral ℚ θ := θ_integral.tower_top

instance : NumberField K where
  to_finiteDimensional := IntermediateField.adjoin.finiteDimensional θ_integralQ

/-- The number `θ` as an element of `K`. -/
noncomputable def t : K := IntermediateField.AdjoinSimple.gen ℚ θ

lemma t_real : ((t : K) : ℝ) = θ := rfl
lemma t_cube : t^3 = 6 := Subtype.ext (by push_cast; rw [t_real, θ_cube]; rfl)

/-- The polynomial `X³ - 6` is irreducible, since `6` is not the cube of a rational number. -/
lemma min_poly : minpoly ℚ θ = Polynomial.X^3 - Polynomial.C 6 := by
  have irr : Irreducible (Polynomial.X^3 - Polynomial.C (6:ℚ)) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_three fun b hb => by
      have I : Irrational ((b:ℚ):ℝ) := irrational_nrt_of_notint_nrt 3 6 (by exact_mod_cast hb) (by
        rintro ⟨y, hy⟩
        have : y^3 = 6 := by
          have : (b:ℝ)^3 = 6 := by exact_mod_cast hb
          rw [hy] at this; exact_mod_cast this
        have mono := (show Odd 3 by decide).strictMono_pow (R := ℤ)
        have h1 : 1 < y := mono.lt_iff_lt.mp (by simpa only [this] using (show (1:ℤ)^3 < 6 by decide))
        have h2 : y < 2 := mono.lt_iff_lt.mp (by simpa only [this] using (show (6:ℤ) < 2^3 by decide))
        omega) (by norm_num)
      exact I ⟨b, rfl⟩
  exact (minpoly.eq_of_irreducible_of_monic irr (by simp [θ_cube])
    (Polynomial.monic_X_pow_sub_C _ (by norm_num))).symm

lemma minimal : (minpoly ℚ θ).natDegree = 3 := by
  rw [min_poly, Polynomial.natDegree_X_pow_sub_C]

/-- The basis `1, θ, θ²` of `K`. -/
noncomputable def B : Basis (Fin 3) ℚ K :=
  (IntermediateField.adjoin.powerBasis θ_integralQ).basis.reindex
    (finCongr (by rw [IntermediateField.adjoin.powerBasis_dim, minimal]))

lemma B_apply (i : Fin 3) : B i = t^(i:ℕ) := by
  simp [B, t, IntermediateField.adjoin.powerBasis_gen]

/-- The element `a + bθ + cθ²`. -/
noncomputable def el (a b c : ℚ) : K := a + b*t + c*t^2

lemma B_repr (a b c : ℚ) (i : Fin 3) : B.repr (el a b c) i = ![a, b, c] i := by
  have : el a b c = ∑ i, ![a, b, c] i • B i := by
    simp [Fin.sum_univ_three, B_apply, el, Rat.smul_def]
  rw [this, Basis.repr_sum_self]

lemma elements (z : K) : ∃ a b c : ℚ, z = el a b c :=
  ⟨B.repr z 0, B.repr z 1, B.repr z 2, by
    conv_lhs => rw [← B.sum_repr z]
    simp [Fin.sum_univ_three, B_apply, el, Rat.smul_def]⟩

lemma el_mul (a b c a' b' c' : ℚ) : el a b c*el a' b' c' =
    el (a*a'+6*b*c'+6*c*b') (a*b'+b*a'+6*c*c') (a*c'+b*b'+c*a') := by
  unfold el; push_cast; linear_combination ((b:K)*c'+c*b'+c*c'*t)*t_cube

/-- The matrix of the multiplication by `a + bθ + cθ²`. -/
lemma multiplication (a b c : ℚ) :
    Algebra.leftMulMatrix B (el a b c) = !![a, 6*c, 6*b; b, a, 6*c; c, b, a] := by
  have B0 : B 0 = el 1 0 0 := by simp [B_apply, el]
  have B1 : B 1 = el 0 1 0 := by simp [B_apply, el]
  have B2 : B 2 = el 0 0 1 := by simp [B_apply, el]
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j
  · change B.repr (el a b c*B 0) i = _
    rw [B0, el_mul, B_repr]; fin_cases i <;> simp
  · change B.repr (el a b c*B 1) i = _
    rw [B1, el_mul, B_repr]; fin_cases i <;> simp
  · change B.repr (el a b c*B 2) i = _
    rw [B2, el_mul, B_repr]; fin_cases i <;> simp

lemma trace_el (a b c : ℚ) : Algebra.trace ℚ K (el a b c) = 3*a := by
  rw [Algebra.trace_eq_matrix_trace B, multiplication, Matrix.trace_fin_three]
  simp; ring

/-- The norm is the product of the conjugates; here it is computed as a determinant. -/
lemma norm_el (a b c : ℚ) : Algebra.norm ℚ (el a b c) = a^3+6*b^3+36*c^3-18*a*b*c := by
  rw [Algebra.norm_eq_matrix_det B, multiplication, Matrix.det_fin_three]
  simp; ring

noncomputable def τ : 𝓞 K := ⟨t, (isIntegral_algHom_iff ((algebraMap K ℝ).toIntAlgHom)
  Subtype.val_injective).mp θ_integral⟩

lemma τ_coe : ((τ : 𝓞 K) : K) = t := rfl

lemma τ_cube : τ^3 = 6 := RingOfIntegers.ext (by
  change t^3 = _; rw [t_cube]; rfl)

open Polynomial in
lemma min_poly_int : minpoly ℤ τ = X^3 - C 6 := by
  have H := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K τ.isIntegral
  have T := minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ K ℝ) Subtype.val_injective t
  change minpoly ℚ θ = minpoly ℚ t at T
  change minpoly ℚ t = _ at H
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective _ _)
  rw [← H, ← T, min_poly]
  simp [map_ofNat]

lemma generates : IntermediateField.adjoin ℚ {(τ : K)} = ⊤ := by
  apply top_le_iff.mp
  intro z _
  obtain ⟨a, b, c, rfl⟩ := elements z
  have m : t ∈ IntermediateField.adjoin ℚ {(τ : K)} :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have r (q : ℚ) : (q : K) ∈ IntermediateField.adjoin ℚ {(τ : K)} := by
    simp
  exact add_mem (add_mem (r a) (mul_mem (r b) m)) (mul_mem (r c) (pow_mem m 2))

lemma degree : finrank ℚ K = 3 := by rw [finrank_eq_card_basis B, Fintype.card_fin]

/-- `r₁ = r₂ = 1`: if all homomorphisms were real, they would all send `θ` to the only real root of
`X³ - 6`, so there would be only one. -/
theorem signature : nrRealPlaces K = 1 ∧ nrComplexPlaces K = 1 := by
  classical
  have S := card_add_two_mul_card_eq_rank K
  rw [degree] at S
  have : nrComplexPlaces K ≠ 0 := by
    intro h
    rw [nrComplexPlaces, Fintype.card_eq_zero_iff] at h
    have root (φ : K →+* ℂ) : φ t = (θ:ℂ) := by
      have r : ComplexEmbedding.IsReal φ := by
        by_contra H
        exact h.false (InfinitePlace.mkComplex ⟨φ, H⟩)
      have im : (φ t).im = 0 := Complex.conj_eq_iff_im.mp
        (congrArg (fun f : K →+* ℂ => f t) (ComplexEmbedding.isReal_iff.mp r))
      have re : φ t = ((φ t).re : ℂ) := Complex.ext rfl (by simpa using im)
      have c : (φ t)^3 = 6 := by rw [← map_pow, t_cube, map_ofNat]
      rw [re] at c ⊢
      rw [θ_unique (x := (φ t).re) (by exact_mod_cast c)]
    have sub : Subsingleton (K →+* ℂ) := ⟨fun φ ψ => RingHom.ext fun z => by
      obtain ⟨a, b, c, rfl⟩ := elements z
      simp only [el, map_add, map_mul, map_pow, map_ratCast, root]⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr sub
    rw [Embeddings.card, degree] at this
    omega
  omega
end
end Arche.Lessons.Astra.NtUnitsNumbers1.Shared


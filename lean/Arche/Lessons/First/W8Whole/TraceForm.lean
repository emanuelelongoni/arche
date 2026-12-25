import Mathlib

/-! The discriminant of a list of `n` elements of a number field of degree `n`. -/

namespace Arche.Lessons.First.W8Whole.TraceForm

open Matrix Polynomial Finset

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The matrix `G` of the traces of the products `bᵢ bⱼ`. -/
noncomputable def gram (b : Fin n → K) : Matrix (Fin n) (Fin n) ℚ :=
  of fun i j => Algebra.trace ℚ K (b i * b j)

/-- The discriminant of a list, as in `nt.whole.discriminant`. -/
noncomputable def disc (b : Fin n → K) : ℚ := (gram b).det

/-- The list is a basis of `K` over `ℚ`. -/
def IsBasis (b : Fin n → K) : Prop :=
  LinearIndependent ℚ b ∧ Submodule.span ℚ (Set.range b) = ⊤

/-- As many independent elements as the degree are a basis. -/
theorem isBasis_iff (hn : Module.finrank ℚ K = n) (b : Fin n → K) :
    IsBasis b ↔ LinearIndependent ℚ b :=
  ⟨And.left, fun h => ⟨h, h.span_eq_top_of_card_eq_finrank' (by simp [hn])⟩⟩

/-- Step 1: the new matrix is `Cᵀ G C`. -/
theorem gram_change (b : Fin n → K) (C : Matrix (Fin n) (Fin n) ℚ) :
    gram (fun j => ∑ i, C i j • b i) = Cᵀ * gram b * C := by
  ext i j
  have : (∑ k, C k i • b k) * (∑ l, C l j • b l) =
      ∑ l, ∑ k, (C k i * C l j) • (b k * b l) := by
    rw [sum_mul_sum, sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm]
  rw [Matrix.mul_apply, gram, of_apply, this, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, sum_mul, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul, transpose_apply, gram, of_apply, smul_eq_mul]
  ring

/-- Part (b). -/
theorem disc_change (b : Fin n → K) (C : Matrix (Fin n) (Fin n) ℚ) :
    disc (fun j => ∑ i, C i j • b i) = C.det ^ 2 * disc b := by
  rw [disc, gram_change, det_mul, det_mul, det_transpose, disc]; ring

/-- `G x` lists the traces of the products `bᵢ β` with `β = ∑ xⱼ bⱼ`. -/
theorem gram_mulVec (b : Fin n → K) (x : Fin n → ℚ) (i : Fin n) :
    (gram b *ᵥ x) i = Algebra.trace ℚ K (b i * ∑ j, x j • b j) := by
  simp only [gram, mulVec, dotProduct, of_apply, mul_sum, map_sum, mul_smul_comm, map_smul,
    smul_eq_mul]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- Step 2: the discriminant of a basis is not zero. -/
theorem disc_ne_zero {b : Fin n → K} (hb : IsBasis b) : disc b ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hG⟩ := exists_mulVec_eq_zero_iff.mpr h0
  set β := ∑ j, x j • b j with hβ
  have h1 : ∀ i, Algebra.trace ℚ K (b i * β) = 0 := fun i => by
    rw [hβ, ← gram_mulVec, hG]; rfl
  have h2 : ∀ γ : K, Algebra.trace ℚ K (γ * β) = 0 := fun γ => by
    have hγ : γ ∈ Submodule.span ℚ (Set.range b) := hb.2 ▸ Submodule.mem_top
    induction hγ using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact h1 i
    | zero => simp
    | add _ _ _ _ h h' => rw [add_mul, map_add, h, h', add_zero]
    | smul c _ _ h => rw [smul_mul_assoc, map_smul, h, smul_zero]
  have hβ0 : β = 0 := by
    by_contra hne
    have := h2 β⁻¹
    rw [inv_mul_cancel₀ hne, ← map_one (algebraMap ℚ K), Algebra.trace_algebraMap,
      nsmul_one, Nat.cast_eq_zero] at this
    exact Module.finrank_pos.ne' this
  exact hx (funext (Fintype.linearIndependent_iff.mp hb.1 x hβ0))

/-- Step 3: the discriminant of dependent elements is zero. -/
theorem disc_eq_zero {b : Fin n → K} (hb : ¬ LinearIndependent ℚ b) : disc b = 0 := by
  obtain ⟨x, h, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hb
  refine exists_mulVec_eq_zero_iff.mp ⟨x, fun h0 => hi (congrFun h0 i), funext fun k => ?_⟩
  rw [gram_mulVec, h, mul_zero, map_zero]; rfl

/-- The matrix `S` with the entry `σₖ(bⱼ)` in row `k` and column `j`. -/
def images (σ : Fin n → (K →+* ℂ)) (b : Fin n → K) : Matrix (Fin n) (Fin n) ℂ :=
  of fun k j => σ k (b j)

/-- The cited fact that the trace is the sum of the images. -/
theorem trace_eq_sum (σ : Fin n ≃ (K →+* ℂ)) (α : K) :
    ((Algebra.trace ℚ K α : ℚ) : ℂ) = ∑ k, σ k α := by
  have := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := α)
  rw [eq_ratCast] at this
  rw [this, ← (σ.trans (RingHom.equivRatAlgHom K ℂ)).sum_comp]
  rfl

/-- Step 4: `G = Sᵀ S`. -/
theorem gram_eq (σ : Fin n ≃ (K →+* ℂ)) (b : Fin n → K) :
    (gram b).map (Rat.castHom ℂ) = (images σ b)ᵀ * images σ b := by
  ext i j
  simp [gram, images, Matrix.mul_apply, trace_eq_sum σ]

/-- Part (c), the square of a determinant. -/
theorem disc_eq_sq (σ : Fin n ≃ (K →+* ℂ)) (b : Fin n → K) :
    ((disc b : ℚ) : ℂ) = (images σ b).det ^ 2 := by
  have := congrArg det (gram_eq σ b)
  rw [det_mul, det_transpose, ← sq] at this
  rw [← this, disc, ← eq_ratCast (Rat.castHom ℂ), RingHom.map_det]
  rfl

/-- Part (c), whole numbers have an integer as discriminant. -/
theorem disc_integer {b : Fin n → K} (hb : ∀ i, IsIntegral ℤ (b i)) :
    ∃ d : ℤ, disc b = d := by
  have h : ∀ i j, ∃ z : ℤ, (z : ℚ) = Algebra.trace ℚ K (b i * b j) := fun i j =>
    IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace ((hb i).mul (hb j)))
  choose z hz using h
  refine ⟨(of z).det, ?_⟩
  rw [disc, ← eq_intCast (Int.castRingHom ℚ), RingHom.map_det]
  congr 1
  ext i j
  simp [gram, hz]

/-- If `θ` generates the field, the images `σₖ(θ)` are the roots of the minimal polynomial, each
once. -/
theorem minpoly_eq_prod (hn : Module.finrank ℚ K = n) (σ : Fin n ≃ (K →+* ℂ)) {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    Function.Injective (fun k => σ k θ) ∧
    (minpoly ℚ θ).map (algebraMap ℚ ℂ) = ∏ k, (X - C (σ k θ)) := by
  have int : IsIntegral ℚ θ := .of_finite ℚ θ
  have inj : Function.Injective (fun k => σ k θ) := by
    intro k l hkl
    have : (σ k).toRatAlgHom = (σ l).toRatAlgHom :=
      AlgHom.ext_of_adjoin_eq_top (s := {θ})
        (by rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic int.isAlgebraic, hθ,
          IntermediateField.top_toSubalgebra])
        (by simpa using hkl)
    exact σ.injective ((RingHom.equivRatAlgHom K ℂ).injective this)
  refine ⟨inj, ?_⟩
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _)
    ((minpoly.monic int).map _) ?_ ?_
  · refine prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun k _ => ?_
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (inj.ne hij)).isUnit
    · rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
      have := minpoly.aeval ℚ θ
      have h2 := congrArg (σ k).toRatAlgHom this
      rw [← aeval_algHom_apply, map_zero] at h2
      exact h2
  · rw [natDegree_map, natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin,
      ← IntermediateField.adjoin.finrank int, hθ, IntermediateField.finrank_top', hn]

/-- Part (d), the product. -/
theorem disc_powers (σ : Fin n ≃ (K →+* ℂ)) (θ : K) :
    ((disc (fun j : Fin n => θ ^ (j : ℕ)) : ℚ) : ℂ) =
      ∏ i, ∏ j ∈ Ioi i, (σ i θ - σ j θ) ^ 2 := by
  have : images σ (fun j : Fin n => θ ^ (j : ℕ)) = vandermonde fun k => σ k θ := by
    ext k j; simp [images, vandermonde_apply]
  rw [disc_eq_sq σ, this, det_vandermonde, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow]
  exact prod_congr rfl fun j _ => by ring

/-- `nt.whole.trace-form.proof`: the four properties of the discriminant. -/
theorem trace_form (hn : Module.finrank ℚ K = n) (σ : Fin n ≃ (K →+* ℂ)) (b : Fin n → K) :
    (disc b ≠ 0 ↔ IsBasis b) ∧
    (∀ C : Matrix (Fin n) (Fin n) ℚ,
      disc (fun j => ∑ i, C i j • b i) = C.det ^ 2 * disc b) ∧
    (((disc b : ℚ) : ℂ) = (of fun k j => σ k (b j)).det ^ 2 ∧
      ((∀ i, IsIntegral ℤ (b i)) → ∃ d : ℤ, disc b = d)) ∧
    (∀ θ : K, IntermediateField.adjoin ℚ {θ} = ⊤ →
      ((minpoly ℚ θ).map (algebraMap ℚ ℂ) = ∏ k, (X - C (σ k θ)) ∧
      ((disc (fun j : Fin n => θ ^ (j : ℕ)) : ℚ) : ℂ) =
        ∏ i, ∏ j ∈ Ioi i, (σ i θ - σ j θ) ^ 2)) := by
  refine ⟨⟨fun h => ?_, disc_ne_zero⟩, disc_change b, ⟨disc_eq_sq σ b, disc_integer⟩,
    fun θ hθ => ⟨(minpoly_eq_prod hn σ hθ).2, disc_powers σ θ⟩⟩
  rw [isBasis_iff hn]
  exact not_imp_comm.mp disc_eq_zero h

/-- A number field of degree `n` has exactly `n` homomorphisms to `ℂ`, so a list `σ` exists. -/
theorem exists_images (hn : Module.finrank ℚ K = n) : Nonempty (Fin n ≃ (K →+* ℂ)) :=
  ⟨(Fintype.equivFinOfCardEq ((NumberField.Embeddings.card K ℂ).trans hn)).symm⟩

end Arche.Lessons.First.W8Whole.TraceForm

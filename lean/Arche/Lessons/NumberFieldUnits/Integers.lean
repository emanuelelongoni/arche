import Arche.Lessons.NumberFieldUnits.SharedA

/-!
The ring of integers of a number field as a lattice in `ℝ^{r₁} × ℂ^{r₂}`.

`mixedEmbedding K : K → mixedSpace K` is the map `α ↦ (σ₁(α), …, σ_{r₁+r₂}(α))` of Mathlib: it has
one coordinate for every real homomorphism and one for a chosen member of every conjugate pair.
-/

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module MeasureTheory
open scoped Matrix

set_option linter.unusedSectionVars false

namespace Arche.Lessons.NumberFieldUnits.Integers

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Step 1. The matrix of all conjugates -/

/-- The matrix `(τ_k(ω_i))`. -/
def conjugates (e : ι ≃ (K →+* ℂ)) (ω : ι → K) : Matrix ι ι ℂ := .of fun i k => e k (ω i)

/-- The matrix `(tr(ω_i ω_j))`. -/
noncomputable def traces (ω : ι → K) : Matrix ι ι ℚ :=
  .of fun i j => Algebra.trace ℚ K (ω i * ω j)

/-- `det (tr(ω_i ω_j)) = det (τ_k(ω_i))²`. -/
theorem determinantSquare (e : ι ≃ (K →+* ℂ)) (ω : ι → K) :
    (((traces ω).det : ℚ) : ℂ) = (conjugates e ω).det ^ 2 := by
  have M : (traces ω).map (Rat.castHom ℂ) = conjugates e ω * (conjugates e ω)ᵀ := by
    ext i j
    simp only [traces, conjugates, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [Rat.coe_castHom, SharedA.traceSum, ← e.sum_comp]
    simp only [map_mul]
  have D := Matrix.det_mul (conjugates e ω) (conjugates e ω)ᵀ
  rw [Matrix.det_transpose, ← sq, ← M] at D
  rw [← D]
  exact RingHom.map_det (Rat.castHom ℂ) _

/-- Another family multiplies the matrix of conjugates by a rational matrix. -/
lemma changeFamily (e : ι ≃ (K →+* ℂ)) (b : Basis ι ℚ K) (ω : ι → K) :
    conjugates e ω = ((b.toMatrix ω)ᵀ.map (Rat.castHom ℂ)) * conjugates e b := by
  ext i k
  simp only [conjugates, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Basis.toMatrix_apply]
  conv_lhs => rw [← b.sum_repr (ω i), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]; rfl

/-- The matrix of conjugates of a basis is invertible. -/
theorem determinantNonzero (e : ι ≃ (K →+* ℂ)) (b : Basis ι ℚ K) :
    (conjugates e b).det ≠ 0 := by
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let f : Fin pb.dim ≃ ι := pb.basis.indexEquiv b
  -- the determinant of Vandermonde for the powers of a primitive element
  have V : (conjugates e (pb.basis.reindex f)).det ≠ 0 := by
    have E : conjugates e (pb.basis.reindex f) =
        ((Matrix.vandermonde fun k => e (f k) pb.gen)ᵀ).submatrix f.symm f.symm := by
      ext i k
      simp [conjugates, Matrix.vandermonde_apply]
    rw [E, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
    refine Matrix.det_vandermonde_ne_zero_iff.mpr fun j k h => f.injective (e.injective ?_)
    exact (RingHom.equivRatAlgHom K ℂ).injective (pb.algHom_ext h)
  -- another basis multiplies it by the determinant of a rational matrix
  intro H
  apply V
  rw [changeFamily e b, Matrix.det_mul, H, mul_zero]

/-! ### Step 2. A basis -/

/-- An integral basis is also a basis of `K` over `ℚ`: every element of `K` has a multiple in `𝓞`. -/
noncomputable def rationalBasis (b : Basis ι ℤ (𝓞 K)) : Basis ι ℚ K :=
  b.localizationLocalization ℚ (nonZeroDivisors ℤ) K

lemma rationalBasis_apply (b : Basis ι ℤ (𝓞 K)) (i : ι) : rationalBasis b i = (b i : K) :=
  b.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) K i

/-- The matrix of traces of an integral basis has integer entries. -/
noncomputable def intTraces (b : ι → 𝓞 K) : Matrix ι ι ℤ :=
  .of fun i j => Algebra.trace ℤ (𝓞 K) (b i * b j)

lemma intTraces_cast (b : ι → 𝓞 K) :
    ((intTraces b).det : ℚ) = (traces fun i => (b i : K)).det := by
  have : traces (fun i => (b i : K)) = (intTraces b).map (Int.castRingHom ℚ) := by
    ext i j
    simp only [traces, intTraces, Matrix.of_apply, Matrix.map_apply]
    rw [eq_intCast, Algebra.coe_trace_int]; simp
  rw [this]
  exact RingHom.map_det (Int.castRingHom ℚ) _

/-- Two bases differ by an integer matrix with the determinant `±1`. -/
lemma sameDeterminant (b c : Basis ι ℤ (𝓞 K)) : (intTraces b).det = (intTraces c).det := by
  have M : intTraces b = (c.toMatrix b)ᵀ * intTraces c * c.toMatrix b := by
    ext i j
    simp only [intTraces, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Basis.toMatrix_apply]
    conv_lhs => rw [← c.sum_repr (b i), ← c.sum_repr (b j), Finset.sum_mul_sum, Finset.sum_comm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_smul_comm, map_zsmul, smul_eq_mul]; ring
  have U : (c.toMatrix b).det * (b.toMatrix c).det = 1 := by
    rw [← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  have S : (c.toMatrix b).det ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one U with h | h <;> rw [h] <;> norm_num
  rw [M, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  linear_combination (intTraces c).det * S

/-- The determinant of the traces of any integral basis is the number that Mathlib calls the
discriminant of `K`. -/
theorem determinantDiscr (b : Basis ι ℤ (𝓞 K)) : (intTraces b).det = discr K := by
  classical
  let c := (RingOfIntegers.basis K).reindex ((RingOfIntegers.basis K).indexEquiv b)
  rw [sameDeterminant b c]
  let g := (RingOfIntegers.basis K).indexEquiv b
  have : intTraces c = (Algebra.traceMatrix ℤ (RingOfIntegers.basis K)).submatrix g.symm g.symm := by
    ext i j
    simp [intTraces, c, g, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  rw [this, Matrix.det_submatrix_equiv_self]
  rfl

/-- The discriminant is not `0`. -/
theorem discrNonzero (b : Basis ι ℤ (𝓞 K)) (e : ι ≃ (K →+* ℂ)) : discr K ≠ 0 := by
  intro H
  have D := determinantSquare e (rationalBasis b)
  have N := determinantNonzero e (rationalBasis b)
  rw [show (rationalBasis b : ι → K) = fun i => (b i : K) from funext (rationalBasis_apply b),
    ← intTraces_cast, determinantDiscr, H] at D
  rw [show (rationalBasis b : ι → K) = fun i => (b i : K) from funext (rationalBasis_apply b)] at N
  exact pow_ne_zero 2 N (by rw [← D]; simp)

/-! ### Step 3. The covolume -/

/-- The map `𝓞 → ℝ^{r₁} × ℂ^{r₂}`. -/
noncomputable def image (K : Type*) [Field K] [NumberField K] : 𝓞 K →ₗ[ℤ] mixedSpace K :=
  ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap

omit [NumberField K] in
lemma image_apply [NumberField K] (x : 𝓞 K) : image K x = mixedEmbedding K (x : K) := rfl

/-- The coordinates `x_i`, `Re z_j`, `Im z_j`, indexed by `ι`. -/
noncomputable def coordinates (e : ι ≃ index K) : Basis ι ℝ (mixedSpace K) :=
  (stdBasis K).reindex e.symm

/-- Replacing each pair of columns `σ, σ̄` by `Re σ, Im σ` divides the determinant by `-2i`, up to
the sign that depends on the order of the two columns. -/
lemma realDeterminant (e : ι ≃ index K) (ω : ι → K) :
    (((coordinates e).det (fun i => mixedEmbedding K (ω i)) : ℝ) : ℂ) =
      (conjugates (e.trans (indexEquiv K)) ω).det * (2⁻¹ * Complex.I) ^ nrComplexPlaces K := by
  classical
  have M : ((coordinates e).toMatrix (fun i => mixedEmbedding K (ω i))).map Complex.ofRealHom =
      (matrixToStdBasis K).submatrix e e * (conjugates (e.trans (indexEquiv K)) ω)ᵀ := by
    ext c i
    rw [Matrix.map_apply, Basis.toMatrix_apply, coordinates, Basis.repr_reindex_apply,
      Equiv.symm_symm, ← commMap_canonical_eq_mixed, Complex.ofRealHom_eq_coe,
      stdBasis_repr_eq_matrixToStdBasis_mul K _ (fun _ => rfl)]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, conjugates, Matrix.of_apply]
    rw [← e.sum_comp]; rfl
  rw [Basis.det_apply]
  refine (RingHom.map_det Complex.ofRealHom _).trans ?_
  rw [RingHom.mapMatrix_apply, M, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_submatrix_equiv_self, det_matrixToStdBasis, mul_comm]

/-- The absolute value of the determinant of the real coordinates of an integral basis. -/
theorem realDeterminantBasis (e : ι ≃ index K) (b : Basis ι ℤ (𝓞 K)) :
    |(coordinates e).det (fun i => image K (b i))| =
      2⁻¹ ^ nrComplexPlaces K * √|(discr K : ℝ)| := by
  have R := congrArg norm (realDeterminant e fun i => (b i : K))
  have S := determinantSquare (e.trans (indexEquiv K)) (fun i => (b i : K))
  rw [← intTraces_cast, determinantDiscr] at S
  have S' := congrArg norm S
  rw [Rat.cast_intCast, Complex.norm_intCast, norm_pow] at S'
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow, norm_mul, Complex.norm_I, norm_inv,
    Complex.norm_ofNat, mul_one] at R
  rw [S', Real.sqrt_sq (norm_nonneg _), mul_comm]
  exact R

/-- The image of an ideal in `ℝ^{r₁} × ℂ^{r₂}`. -/
noncomputable def lattice (I : Ideal (𝓞 K)) : Submodule ℤ (mixedSpace K) :=
  (I.restrictScalars ℤ).map (image K)

lemma mem_lattice {I : Ideal (𝓞 K)} {x : mixedSpace K} :
    x ∈ lattice I ↔ ∃ α ∈ I, mixedEmbedding K (α : K) = x := Iff.rfl

open scoped Classical in
/-- `L` is a lattice with the covolume `c`: it has a basis that is a basis of the real vector space,
and the box of this basis has the volume `c`. -/
def IsLatticeWithCovolume (L : Submodule ℤ (mixedSpace K)) (c : ℝ) : Prop :=
  ∃ v : Basis (Fin (finrank ℚ K)) ℝ (mixedSpace K), Submodule.span ℤ (Set.range v) = L ∧
    volume.real (ZSpan.fundamentalDomain (K := ℝ) (E := mixedSpace K) v) = c

open scoped Classical in
/-- The number `c` is the covolume in the sense of Mathlib, so it does not depend on the basis. -/
lemma covolume_eq {L : Submodule ℤ (mixedSpace K)} {c : ℝ} (h : IsLatticeWithCovolume L c)
    [DiscreteTopology L] [IsZLattice ℝ L] : ZLattice.covolume L = c := by
  obtain ⟨v, rfl, rfl⟩ := h
  exact ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain v volume)

open scoped Classical in
lemma coordinates_volume (e : ι ≃ index K) :
    volume.real (ZSpan.fundamentalDomain (K := ℝ) (E := mixedSpace K) (coordinates e)) = 1 := by
  rw [coordinates, ZSpan.fundamentalDomain_reindex, measureReal_def,
    volume_fundamentalDomain_stdBasis, ENNReal.toReal_one]

open scoped Classical in
/-- Vectors whose coordinates have a determinant different from `0` are the basis of a lattice, and
its covolume is the absolute value of the determinant. -/
lemma latticeOfDet (e : Fin (finrank ℚ K) ≃ index K) (w : Fin (finrank ℚ K) → mixedSpace K)
    (h : (coordinates e).det w ≠ 0) :
    IsLatticeWithCovolume (Submodule.span ℤ (Set.range w)) |(coordinates e).det w| := by
  obtain ⟨li, sp⟩ := (Basis.is_basis_iff_det (coordinates e)).mpr (isUnit_iff_ne_zero.mpr h)
  refine ⟨Basis.mk li sp.ge, by rw [Basis.coe_mk], ?_⟩
  rw [ZSpan.measureReal_fundamentalDomain _ volume (coordinates e), coordinates_volume, mul_one,
    Basis.coe_mk]

open scoped Classical in
lemma numbering (K : Type*) [Field K] [NumberField K] :
    Nonempty (Fin (finrank ℚ K) ≃ index K) :=
  ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_congr (indexEquiv K), Embeddings.card])⟩

lemma sqrtDiscr_ne (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) :
    2⁻¹ ^ nrComplexPlaces K * √|(discr K : ℝ)| ≠ 0 := by
  obtain ⟨e⟩ := numbering K
  have : (discr K : ℝ) ≠ 0 := by exact_mod_cast discrNonzero b (e.trans (indexEquiv K))
  positivity

/-! ### Step 4. Ideals -/

/-- `N(I) = |𝓞/I|`. -/
noncomputable def N (I : Ideal (𝓞 K)) : ℕ := Nat.card (𝓞 K ⧸ I)

/-- If `α` is in `I`, then `N(α)` is in `I`. -/
lemma norm_mem {I : Ideal (𝓞 K)} {α : 𝓞 K} (h : α ∈ I) :
    algebraMap ℤ (𝓞 K) (Algebra.norm ℤ α) ∈ I := by
  obtain ⟨β, e⟩ := SharedA.normMultiple α
  rw [← e]; exact I.mul_mem_right β h

/-- An ideal `I ≠ 0` contains `m𝓞` with an integer `m ≠ 0`. -/
lemma integer_mem {I : Ideal (𝓞 K)} (h : I ≠ ⊥) : ∃ m : ℤ, m ≠ 0 ∧ algebraMap ℤ (𝓞 K) m ∈ I := by
  obtain ⟨α, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨_, Algebra.norm_ne_zero_iff.mpr h0, norm_mem ha⟩

/-- `𝓞/I` is a finitely generated group in which every element has a finite order. -/
theorem finiteQuotient {I : Ideal (𝓞 K)} (h : I ≠ ⊥) : Finite (𝓞 K ⧸ I) := by
  obtain ⟨m, m0, hm⟩ := integer_mem h
  have : Module.Finite ℤ (𝓞 K ⧸ I) :=
    Module.Finite.of_surjective ((Submodule.mkQ I).restrictScalars ℤ) (Submodule.mkQ_surjective I)
  refine Module.finite_of_fg_torsion _ fun {x} => ⟨⟨m, mem_nonZeroDivisors_of_ne_zero m0⟩, ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change m • Ideal.Quotient.mk I y = 0
  rw [← map_zsmul, Ideal.Quotient.eq_zero_iff_mem, zsmul_eq_mul]
  exact I.mul_mem_right _ (by simpa using hm)

lemma N_top : N (⊤ : Ideal (𝓞 K)) = 1 := by
  have : Subsingleton (𝓞 K ⧸ (⊤ : Ideal (𝓞 K))) := Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Nat.card_unique

lemma N_pos {I : Ideal (𝓞 K)} (h : I ≠ ⊥) : 0 < N I := by
  have := finiteQuotient h
  exact Nat.card_pos

/-- An ideal `I ≠ 0` is a free group of rank `n`. -/
lemma idealBasis {I : Ideal (𝓞 K)} (h : I ≠ ⊥) :
    Nonempty (Basis (Fin (finrank ℚ K)) ℤ (I.restrictScalars ℤ)) := by
  obtain ⟨m, m0, hm⟩ := integer_mem h
  let f : 𝓞 K →ₗ[ℤ] I.restrictScalars ℤ :=
    (LinearMap.lsmul ℤ (𝓞 K) m).codRestrict _ fun x => by
      change m • x ∈ I
      rw [zsmul_eq_mul]; exact I.mul_mem_right _ (by simpa using hm)
  have inj : Function.Injective f := fun x y e => by
    have : m • x = m • y := congrArg Subtype.val e
    exact smul_right_injective (𝓞 K) m0 this
  have r : finrank ℤ (I.restrictScalars ℤ) = finrank ℚ K := by
    rw [← RingOfIntegers.rank]
    exact le_antisymm (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective inj)
  exact ⟨Module.finBasisOfFinrankEq ℤ _ r⟩

/-- The determinant for a basis of `I` is that for a basis of `𝓞` times an integer, whose absolute
value is the index. -/
lemma idealDeterminant (e : ι ≃ index K) (b : Basis ι ℤ (𝓞 K)) {I : Ideal (𝓞 K)}
    (w : Basis ι ℤ (I.restrictScalars ℤ)) :
    |(coordinates e).det fun i => image K (w i)| =
      N I * |(coordinates e).det fun i => image K (b i)| := by
  have M : (coordinates e).toMatrix (fun i => image K (w i)) =
      (coordinates e).toMatrix (fun i => image K (b i)) *
        (b.toMatrix (fun i => (w i : 𝓞 K))).map (Int.castRingHom ℝ) := by
    ext c i
    simp only [Matrix.mul_apply, Basis.toMatrix_apply, Matrix.map_apply]
    conv_lhs => rw [← b.sum_repr (w i : 𝓞 K), map_sum, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, map_zsmul, _root_.smul_apply, zsmul_eq_mul, mul_comm]; rfl
  have D : ((b.det ((↑) ∘ w)).natAbs : ℝ) = N I := by
    exact_mod_cast Submodule.natAbs_det_basis_change b _ w
  rw [Basis.det_apply, M, Matrix.det_mul, abs_mul, mul_comm, ← D, Nat.cast_natAbs, Int.cast_abs]
  congr 2
  exact (RingHom.map_det (Int.castRingHom ℝ) _).symm

lemma lattice_span {I : Ideal (𝓞 K)} (w : Basis ι ℤ (I.restrictScalars ℤ)) :
    Submodule.span ℤ (Set.range fun i => image K (w i)) = lattice I := by
  have : (Set.range fun i => image K (w i)) =
      (image K ∘ₗ (I.restrictScalars ℤ).subtype) '' Set.range w := by
    rw [← Set.range_comp]; rfl
  rw [this, Submodule.span_image, w.span_eq, Submodule.map_comp, Submodule.map_top,
    Submodule.range_subtype]
  rfl

/-- The image of `I` is a lattice with the covolume `2^{-r₂} √|d| N(I)`. -/
theorem idealCovolume {I : Ideal (𝓞 K)} (h : I ≠ ⊥) :
    IsLatticeWithCovolume (lattice I) (2⁻¹ ^ nrComplexPlaces K * √|(discr K : ℝ)| * N I) := by
  obtain ⟨e⟩ := numbering K
  obtain ⟨w⟩ := idealBasis h
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)
  have D := idealDeterminant e b w
  rw [realDeterminantBasis, mul_comm] at D
  have nz : (coordinates e).det (fun i => image K (w i)) ≠ 0 := by
    rw [← abs_ne_zero, D]
    exact mul_ne_zero (sqrtDiscr_ne b) (by exact_mod_cast (N_pos h).ne')
  have L := latticeOfDet e _ nz
  rwa [lattice_span, D] at L

/-- Multiplication by `α` on `ℝ^{r₁} × ℂ^{r₂}` has a determinant with the absolute value `|N(α)|`. -/
theorem multiplicationDeterminant (x : K) :
    |LinearMap.det (LinearMap.mulLeft ℝ (mixedEmbedding K x))| = |(Algebra.norm ℚ x : ℝ)| := by
  classical
  have M : LinearMap.mulLeft ℝ (mixedEmbedding K x) =
      LinearMap.prodMap
        (LinearMap.pi fun w => LinearMap.mulLeft ℝ ((mixedEmbedding K x).1 w) ∘ₗ LinearMap.proj w)
        (LinearMap.pi fun w => LinearMap.mulLeft ℝ ((mixedEmbedding K x).2 w) ∘ₗ LinearMap.proj w) := by
    ext <;> rfl
  have R (r : ℝ) : LinearMap.det (LinearMap.mulLeft ℝ r) = r := by
    rw [LinearMap.det_ring]; simp
  have C (z : ℂ) : LinearMap.det (LinearMap.mulLeft ℝ z) = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply]; rfl
  rw [M, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi, abs_mul, Finset.abs_prod,
    Finset.abs_prod]
  simp_rw [R, C, abs_pow, abs_norm]
  have P := prod_eq_abs_norm x
  rw [Rat.cast_abs] at P
  rw [← P, prod_eq_prod_mul_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isReal, pow_one, mixedEmbedding_apply_isReal, ← Real.norm_eq_abs,
      norm_embedding_of_isReal]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isComplex, mixedEmbedding_apply_isComplex, norm_embedding_eq]

/-- `N((α)) = |N(α)|`: compute the covolume of the image of `(α)` in two ways. -/
theorem principalIndex {α : 𝓞 K} (h : α ≠ 0) :
    (N (Ideal.span {α}) : ℝ) = |(Algebra.norm ℚ (α : K) : ℝ)| := by
  obtain ⟨e⟩ := numbering K
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)
  let E : 𝓞 K ≃ₗ[ℤ] (Ideal.span {α}).restrictScalars ℤ :=
    (LinearEquiv.toSpanNonzeroSingleton (𝓞 K) (𝓞 K) α h).restrictScalars ℤ
  let w : Basis (Fin (finrank ℚ K)) ℤ ((Ideal.span {α}).restrictScalars ℤ) := b.map E
  have hw (i) : image K (w i) = LinearMap.mulLeft ℝ (mixedEmbedding K (α : K)) (image K (b i)) := by
    have : (w i : 𝓞 K) = b i * α := rfl
    rw [LinearMap.mulLeft_apply, image_apply, image_apply, ← map_mul, this, mul_comm]
    simp
  have A := idealDeterminant e b w
  simp_rw [hw] at A
  have B := Basis.det_comp (coordinates e) (LinearMap.mulLeft ℝ (mixedEmbedding K (α : K)))
    (fun i => image K (b i))
  rw [show (coordinates e).det (fun i => LinearMap.mulLeft ℝ (mixedEmbedding K (α : K))
    (image K (b i))) = _ from B, abs_mul, multiplicationDeterminant] at A
  refine (mul_right_cancel₀ ?_ A).symm
  rw [realDeterminantBasis]
  exact sqrtDiscr_ne b

/-- There is no ideal strictly between `IQ` and `I` for a prime ideal `Q ≠ 0`. -/
lemma nothingBetween {I Q J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hQ : Q.IsMaximal)
    (h1 : I * Q ≤ J) (h2 : J ≤ I) : J = I * Q ∨ J = I := by
  obtain ⟨L, rfl⟩ := Ideal.dvd_iff_le.mpr h2
  have : Q ≤ L := by
    obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr h1
    rw [mul_assoc] at hM
    rw [mul_left_cancel₀ hI hM]
    exact Ideal.mul_le_left
  rcases hQ.out.le_iff.mp this with rfl | rfl
  · right; exact Ideal.mul_top I
  · left; rfl

/-- `|I/IQ| = |𝓞/Q|`: a class of `I/IQ` different from `0` spans it over the field `𝓞/Q`. -/
lemma oneDimensional {I Q : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hQ : Q.IsMaximal) :
    (I * Q).toAddSubgroup.relIndex I.toAddSubgroup = N Q := by
  have lt : I * Q < I := lt_of_le_of_ne Ideal.mul_le_left fun e =>
    hQ.ne_top (mul_left_cancel₀ hI (by rw [e, Ideal.mul_top]))
  obtain ⟨a, aI, aQ⟩ := exists_mem_notMem_of_lt lt
  let f : 𝓞 K →+ 𝓞 K := AddMonoidHom.mulRight a
  -- the preimage of `IQ` under `r ↦ ra` is `Q`
  have ker : (I * Q).toAddSubgroup.comap f = Q.toAddSubgroup := by
    let J : Ideal (𝓞 K) := Submodule.comap (LinearMap.mulRight (𝓞 K) a) (I * Q)
    have hJ : Q ≤ J := fun r hr => by
      change r * a ∈ I * Q
      rw [mul_comm r a]; exact Ideal.mul_mem_mul aI hr
    have : J = Q := (hQ.out.le_iff.mp hJ).resolve_left fun e => aQ (by
      have : (1 : 𝓞 K) ∈ J := by rw [e]; trivial
      change 1 * a ∈ I * Q at this
      rwa [one_mul] at this)
    exact congrArg Submodule.toAddSubgroup this
  -- the multiples of `a` and `IQ` generate `I`
  have gen : f.range ⊔ (I * Q).toAddSubgroup = I.toAddSubgroup := by
    have between := nothingBetween hI hQ (J := Ideal.span {a} ⊔ I * Q) le_sup_right
      (sup_le ((Ideal.span_singleton_le_iff_mem I).mpr aI) Ideal.mul_le_left)
    have e : Ideal.span {a} ⊔ I * Q = I := between.resolve_left fun e =>
      aQ (e ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))
    rw [← congrArg Submodule.toAddSubgroup e, Submodule.sup_toAddSubgroup]
    congr 1
    ext x
    simp [f, Ideal.mem_span_singleton']
  calc _ = (I * Q).toAddSubgroup.relIndex (f.range ⊔ (I * Q).toAddSubgroup) := by rw [gen]
    _ = (I * Q).toAddSubgroup.relIndex f.range := AddSubgroup.relIndex_sup_right _ _
    _ = ((I * Q).toAddSubgroup.comap f).index := (AddSubgroup.index_comap _ _).symm
    _ = _ := by rw [ker]; rfl

lemma N_mul_prime {I Q : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hQ : Q.IsMaximal) :
    N (I * Q) = N I * N Q := by
  have := AddSubgroup.relIndex_mul_index (H := (I * Q).toAddSubgroup) (K := I.toAddSubgroup)
    Ideal.mul_le_left
  rw [oneDimensional hI hQ] at this
  rw [mul_comm (N I)]; exact this.symm

/-- `N(IJ) = N(I) N(J)`, by the factorisation of `J` into prime ideals. -/
theorem N_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : N (I * J) = N I * N J := by
  revert hJ
  refine UniqueFactorizationMonoid.induction_on_prime
    (P := fun J => J ≠ ⊥ → N (I * J) = N I * N J) J (fun h => absurd rfl h) ?_ ?_
  · intro J u _
    rw [Ideal.isUnit_iff] at u
    rw [u, Ideal.mul_top, N_top, mul_one]
  · intro A Q hA hQ ih _
    have mx : Q.IsMaximal := (Ideal.isPrime_of_prime hQ).isMaximal hQ.ne_zero
    rw [mul_comm Q A, ← mul_assoc, N_mul_prime (mul_ne_zero hI hA) mx, ih hA, N_mul_prime hA mx,
      mul_assoc]

/-- `N(I) ∈ I`. -/
lemma N_mem (I : Ideal (𝓞 K)) : (N I : 𝓞 K) ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have : N I • (1 : 𝓞 K ⧸ I) = 0 := card_nsmul_eq_zero'
  simpa [nsmul_eq_mul] using this

/-- Only finitely many ideals have the index `m`: they contain `m𝓞`, and `𝓞/m𝓞` is finite. -/
theorem finitelyMany (m : ℕ) : {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ N I = m}.Finite := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Set.eq_empty_of_forall_notMem (s := {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ N I = 0})
      fun I hI => (N_pos hI.1).ne' hI.2]
    exact Set.finite_empty
  let M : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have hM : M ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hm.ne'
  have := finiteQuotient hM
  have : Finite (Ideal (𝓞 K ⧸ M)) := Finite.of_injective (fun I => (I : Set (𝓞 K ⧸ M)))
    SetLike.coe_injective
  refine (Set.finite_range fun J : Ideal (𝓞 K ⧸ M) => J.comap (Ideal.Quotient.mk M)).subset ?_
  rintro I ⟨-, rfl⟩
  refine ⟨I.map (Ideal.Quotient.mk M), ?_⟩
  change (I.map (Ideal.Quotient.mk M)).comap (Ideal.Quotient.mk M) = I
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left]
  exact (Ideal.span_singleton_le_iff_mem I).mpr (N_mem I)

/-- nt.units.integers.proof. The number of homomorphisms; (a) a basis of `𝓞` over `ℤ`, which is a
basis of `K` over `ℚ`, and the discriminant; (b) the lattice of `𝓞`; (c) the norm of ideals. -/
theorem certificate (K : Type*) [Field K] [NumberField K] :
    (Fintype.card (K →+* ℂ) = finrank ℚ K ∧
      finrank ℚ K = nrRealPlaces K + 2 * nrComplexPlaces K ∧
      ∀ x : K, ((Algebra.norm ℚ x : ℚ) : ℂ) = ∏ φ : K →+* ℂ, φ x) ∧
    -- (a)
    ((∃ (ω : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (ω' : Basis (Fin (finrank ℚ K)) ℚ K),
        ∀ i, ω' i = (ω i : K)) ∧
      discr K ≠ 0 ∧
      ∀ ω : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K),
        (Matrix.of fun i j => Algebra.trace ℚ K ((ω i : K) * ω j)).det = (discr K : ℚ)) ∧
    -- (b)
    IsLatticeWithCovolume (lattice (⊤ : Ideal (𝓞 K)))
      ((2 ^ nrComplexPlaces K)⁻¹ * √|(discr K : ℝ)|) ∧
    -- (c)
    ((∀ I : Ideal (𝓞 K), I ≠ ⊥ → Finite (𝓞 K ⧸ I) ∧
        IsLatticeWithCovolume (lattice I)
          ((2 ^ nrComplexPlaces K)⁻¹ * √|(discr K : ℝ)| * Nat.card (𝓞 K ⧸ I))) ∧
      (∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ →
        Nat.card (𝓞 K ⧸ I * J) = Nat.card (𝓞 K ⧸ I) * Nat.card (𝓞 K ⧸ J)) ∧
      (∀ α : 𝓞 K, α ≠ 0 →
        (Nat.card (𝓞 K ⧸ Ideal.span {α}) : ℝ) = |(Algebra.norm ℚ (α : K) : ℝ)|) ∧
      ∀ m : ℕ, {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ Nat.card (𝓞 K ⧸ I) = m}.Finite) := by
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)
  obtain ⟨e⟩ := numbering K
  refine ⟨⟨Embeddings.card K ℂ, (card_add_two_mul_card_eq_rank K).symm, SharedA.normProduct⟩,
    ⟨⟨b, rationalBasis b, rationalBasis_apply b⟩, discrNonzero b (e.trans (indexEquiv K)),
      fun ω => ?_⟩, ?_,
    fun I hI => ⟨finiteQuotient hI, ?_⟩, fun I J => N_mul, fun α => principalIndex, finitelyMany⟩
  · rw [← determinantDiscr ω, intTraces_cast]; rfl
  · have T := idealCovolume (K := K) (I := ⊤) top_ne_bot
    rwa [N_top, Nat.cast_one, mul_one, inv_pow] at T
  · have T := idealCovolume hI
    rwa [inv_pow] at T

end Arche.Lessons.NumberFieldUnits.Integers

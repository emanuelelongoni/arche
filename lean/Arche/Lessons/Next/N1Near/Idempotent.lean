import Arche.Lessons.First.L2Annihilate.Examples
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Near every point an idempotent matrix is diagonal

Certificate for `ring.near.idempotent.proof`.  A basis of eigenvectors over the field `k(P)` is lifted
to `R` and repaired with `E`.  Mathlib's theorem that finitely generated projective modules over a
local ring are free is not used.
-/

open Module Matrix

namespace Arche.Lessons.Next.N1Near.Idempotent

/-- The matrix `diag(1, …, 1, 0, …, 0)` with `r` ones. -/
def ones (A : Type*) [CommRing A] (n r : ℕ) : Matrix (Fin n) (Fin n) A :=
  Matrix.diagonal fun i => if i.1 < r then 1 else 0

theorem ones_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (n r : ℕ) :
    (ones A n r).map φ = ones B n r := by
  rw [ones, Matrix.diagonal_map (map_zero φ), ones]
  congr 1; ext i; simp only [apply_ite φ, map_one, map_zero]

theorem rank_ones (k : Type*) [Field k] {n r : ℕ} (h : r ≤ n) : (ones k n r).rank = r := by
  classical
  rw [ones, Matrix.rank_diagonal, Fintype.card_subtype]
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  rw [Fin.card_filter_val_lt, min_eq_right h]

/-- Step 1, first half: over a field there is a basis of columns `v_i` with `E v_i = v_i` for `i < r`
and `E v_i = 0` for the others, where `r` is the rank. -/
theorem eigenbasis {k : Type*} [Field k] {n : ℕ} (E : Matrix (Fin n) (Fin n) k) (h : E * E = E) :
    ∃ v : Basis (Fin n) k (Fin n → k),
      ∀ i, E *ᵥ v i = if i.1 < E.rank then v i else 0 := by
  have hE : E.mulVecLin * E.mulVecLin = E.mulVecLin := by
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, h]
  obtain ⟨-, -, hU, hK⟩ := First.L2Annihilate.Examples.splits hE
  obtain ⟨e, he, he', -⟩ := First.L2Annihilate.Examples.diagonal hE (finBasis k _) (finBasis k _)
  have hr : finrank k (LinearMap.range E.mulVecLin) = E.rank :=
    E.finrank_range_mulVecLin
  have hn : finrank k (LinearMap.range E.mulVecLin) +
      finrank k (LinearMap.ker E.mulVecLin) = n := by
    rw [LinearMap.finrank_range_add_finrank_ker, finrank_fin_fun]
  let g := finSumFinEquiv.trans (finCongr hn)
  refine ⟨e.reindex g, fun i => ?_⟩
  rw [← hr]
  obtain ⟨j, rfl⟩ := g.surjective i
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  rcases j with j | j
  · have : (g (.inl j)).1 = j.1 := by simp [g]
    rw [this, ite_eq_left j.2, he]
    exact hU _ (finBasis k _ j).2
  · have : ¬ (g (.inr j)).1 < finrank k (LinearMap.range E.mulVecLin) := by simp [g]
    rw [ite_eq_right this, he']
    exact hK _ (finBasis k _ j).2

/-- Step 1, second half: finitely many elements of `k(P)` have a common denominator outside `P`. -/
theorem numerators {R ι : Type*} [CommRing R] [Finite ι] (P : Ideal R) [P.IsPrime]
    (g : ι → P.ResidueField) :
    ∃ a : P.ResidueField, a ≠ 0 ∧ ∃ u : ι → R, ∀ i, algebraMap R P.ResidueField (u i) = a * g i := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (R ⧸ P)) g
  choose c hc using hb
  choose u hu using fun i => Ideal.Quotient.mk_surjective (c i)
  refine ⟨algebraMap (R ⧸ P) _ b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2, u,
    fun i => ?_⟩
  rw [← Ideal.algebraMap_quotient_residueField_mk, hu, hc, Algebra.smul_def]

/-- Steps 1 to 3 over `R`: there is a matrix `W` with `det W ∉ P` and `E W = W diag(1, …, 1, 0, …, 0)`. -/
theorem repaired {R : Type*} [CommRing R] {n : ℕ} (E : Matrix (Fin n) (Fin n) R) (hE : E * E = E)
    (P : Ideal R) [P.IsPrime] :
    ∃ W : Matrix (Fin n) (Fin n) R, W.det ∉ P ∧
      E * W = W * ones R n (E.map (algebraMap R P.ResidueField)).rank := by
  set φ := algebraMap R P.ResidueField
  have hE' : E.map φ * E.map φ = E.map φ := by rw [← Matrix.map_mul, hE]
  -- Step 1
  obtain ⟨v, hv⟩ := eigenbasis (E.map φ) hE'
  set r := (E.map φ).rank
  obtain ⟨a, ha, u, hu⟩ := numerators P fun p : Fin n × Fin n => v p.1 p.2
  let u' (i : Fin n) : Fin n → R := fun j => u (i, j)
  have hu' (i) : φ ∘ u' i = a • v i := funext fun j => hu (i, j)
  have image (x : Fin n → R) : φ ∘ (E *ᵥ x) = E.map φ *ᵥ (φ ∘ x) :=
    funext fun j => RingHom.map_mulVec φ E x j
  -- Step 2
  let w (i : Fin n) : Fin n → R := if i.1 < r then E *ᵥ u' i else u' i - E *ᵥ u' i
  have hw (i) : φ ∘ w i = a • v i := by
    by_cases h : i.1 < r
    · simp only [w, ite_eq_left h]
      rw [image, hu', Matrix.mulVec_smul, hv, ite_eq_left h]
    · simp only [w, ite_eq_right h]
      have : φ ∘ (u' i - E *ᵥ u' i) = φ ∘ u' i - φ ∘ (E *ᵥ u' i) :=
        funext fun j => map_sub φ _ _
      rw [this, image, hu', Matrix.mulVec_smul, hv, ite_eq_right h, smul_zero, sub_zero]
  have hEw (i) : E *ᵥ w i = if i.1 < r then w i else 0 := by
    by_cases h : i.1 < r
    · simp only [w, ite_eq_left h]
      rw [Matrix.mulVec_mulVec, hE]
    · simp only [w, ite_eq_right h]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hE, sub_self]
  -- Step 3
  refine ⟨Matrix.of fun j i => w i j, fun hP => ?_, ?_⟩
  · have h0 : ((Matrix.of fun j i => w i j).map φ).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact Ideal.algebraMap_residueField_eq_zero.2 hP
    have ind : LinearIndependent P.ResidueField
        ((Matrix.of fun j i => w i j).map φ).col := by
      have := v.linearIndependent.units_smul fun _ => Units.mk0 a ha
      convert this using 1
      ext i j
      exact congrFun (hw i) j
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_col_iff_isUnit.1 ind)).ne_zero h0
  · ext j i
    rw [ones, Matrix.mul_diagonal]
    have := congrFun (hEw i) j
    change (E *ᵥ w i) j = w i j * _
    rw [this]
    split_ifs <;> simp

/-- Step 3 over any ring over `R` in which `det W` is invertible. -/
theorem conjugate {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A) {n r : ℕ}
    {E W : Matrix (Fin n) (Fin n) R} (h : E * W = W * ones R n r) (hW : IsUnit (φ W.det)) :
    ∃ V V' : Matrix (Fin n) (Fin n) A, V = W.map φ ∧ V * V' = 1 ∧ V' * V = 1 ∧
      V' * E.map φ * V = ones A n r := by
  have hd : IsUnit (W.map φ).det := by
    rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  refine ⟨W.map φ, (W.map φ)⁻¹, rfl, Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.map_mul, h, Matrix.map_mul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hd, Matrix.one_mul, ones_map]

/-- Step 4: over a field, a matrix similar to `diag(1, …, 1, 0, …, 0)` has the rank `r`. -/
theorem rank_of_conjugate {k : Type*} [Field k] {n r : ℕ} (hr : r ≤ n)
    {E V V' : Matrix (Fin n) (Fin n) k} (h : V * V' = 1) (h' : V' * V = 1)
    (hE : V' * E * V = ones k n r) : E.rank = r := by
  rw [← rank_ones k hr, ← hE, Matrix.rank_mul_eq_left_of_isUnit_det _ _
    (Matrix.isUnit_det_of_left_inverse h'), Matrix.rank_mul_eq_right_of_isUnit_det _ _
    (Matrix.isUnit_det_of_left_inverse h)]

theorem rank_le {k : Type*} [Field k] {n : ℕ} (E : Matrix (Fin n) (Fin n) k) : E.rank ≤ n := by
  simpa using E.rank_le_card_width

/-- Step 5: if `π σ = 1`, then `M` is isomorphic to the image of `σ π`. -/
theorem retract {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] (σ : M →ₗ[A] N) (π : N →ₗ[A] M) (h : π ∘ₗ σ = LinearMap.id) :
    Nonempty (M ≃ₗ[A] LinearMap.range (σ ∘ₗ π)) := by
  have hx (x : M) : π (σ x) = x := LinearMap.congr_fun h x
  have inj : Function.Injective σ := Function.LeftInverse.injective hx
  have : LinearMap.range σ = LinearMap.range (σ ∘ₗ π) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨σ x, by simp [hx]⟩
    · exact LinearMap.range_comp_le_range _ _
  exact ⟨(LinearEquiv.ofInjective σ inj).trans (LinearEquiv.ofEq _ _ this)⟩

/-- Step 5: if `E` is similar to `diag(1, …, 1, 0, …, 0)` by `V`, then the first `r` columns of `V`
are a basis of the image of `E`. -/
theorem columns {A : Type*} [CommRing A] {n r : ℕ} {E V V' : Matrix (Fin n) (Fin n) A}
    (h : V * V' = 1) (h' : V' * V = 1) (hE : V' * E * V = ones A n r) :
    ∃ b : Basis {i : Fin n // i.1 < r} A (LinearMap.range E.mulVecLin),
      ∀ i, (b i : Fin n → A) = V.col i := by
  have hEV : E * V = V * ones A n r := by
    rw [← hE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul]
  have col (i : Fin n) (hi : i.1 < r) : E *ᵥ V.col i = V.col i := by
    ext j
    have := congrFun (congrFun hEV j) i
    rw [ones, Matrix.mul_diagonal, ite_eq_left hi, mul_one] at this
    exact this
  let w (i : {i : Fin n // i.1 < r}) : LinearMap.range E.mulVecLin :=
    ⟨V.col i, V.col i, col i i.2⟩
  have ind : LinearIndependent A w := by
    apply LinearIndependent.of_comp (Submodule.subtype _)
    have : Function.Injective V.mulVecLin := Function.LeftInverse.injective (g := V'.mulVecLin)
      fun x => by simp [Matrix.mulVec_mulVec, h']
    have h1 : LinearIndependent A fun i : Fin n => V.col i := by
      have := (Pi.basisFun A (Fin n)).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 this)
      convert this using 1
      ext i j
      simp
    exact h1.comp _ Subtype.val_injective
  have gen : ⊤ ≤ Submodule.span A (Set.range w) := ?_
  · exact ⟨Basis.mk ind gen, fun i => by rw [Basis.mk_apply]⟩
  rintro ⟨_, y, rfl⟩ -
  -- `E y = V D V' y` is a combination of the first `r` columns
  have : (⟨E.mulVecLin y, y, rfl⟩ : LinearMap.range E.mulVecLin) =
      ∑ i : {i : Fin n // i.1 < r}, (V' *ᵥ y) i • w i := by
    apply Subtype.ext
    have e : E *ᵥ y = V *ᵥ (ones A n r *ᵥ (V' *ᵥ y)) := by
      rw [Matrix.mulVec_mulVec, ← hEV, Matrix.mulVec_mulVec, Matrix.mul_assoc, h, Matrix.mul_one]
    change E *ᵥ y = _
    rw [e, Submodule.coe_sum]
    ext j
    have hs : ((∑ i : {i : Fin n // i.1 < r}, ((V' *ᵥ y) i • w i : LinearMap.range E.mulVecLin).1) :
        Fin n → A) j = ∑ i : {i : Fin n // i.1 < r}, (V' *ᵥ y) i * V j i := by
      rw [Finset.sum_apply]; rfl
    rw [hs, ← Finset.sum_subtype (Finset.univ.filter fun i : Fin n => i.1 < r) (by simp)
      (fun i => (V' *ᵥ y) i * V j i), Finset.sum_filter]
    change ∑ i, V j i * (ones A n r *ᵥ (V' *ᵥ y)) i = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ones, Matrix.mulVec_diagonal]
    split_ifs <;> simp [mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Step 5: a projective module with `n` generators is the image of an idempotent matrix. -/
theorem image {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] :
    ∃ (n : ℕ) (π : (Fin n → R) →ₗ[R] M) (σ : M →ₗ[R] (Fin n → R)) (E : Matrix (Fin n) (Fin n) R),
      Function.Surjective π ∧ π ∘ₗ σ = LinearMap.id ∧ E.mulVecLin = σ ∘ₗ π ∧ E * E = E := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have e : (LinearMap.toMatrix' (σ ∘ₗ π)).mulVecLin = σ ∘ₗ π := by
    rw [LinearMap.mulVecLin_toMatrix']
  refine ⟨n, π, σ, LinearMap.toMatrix' (σ ∘ₗ π), hπ, hσ, e, ?_⟩
  rw [← LinearMap.toMatrix'_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc π, hσ,
    LinearMap.id_comp]

/-- `ring.near.idempotent.proof`. The rank of `E` over `k(Q)` is that of the image of `E` over the
residue field `Q.ResidueField = R_Q / Q R_Q`. -/
theorem idempotent :
    (∀ (R : Type*) [CommRing R] (n : ℕ) (E : Matrix (Fin n) (Fin n) R), E * E = E →
      ∀ (P : Ideal R) [P.IsPrime], ∃ f : R, f ∉ P ∧
        (∃ W W' : Matrix (Fin n) (Fin n) (Localization.Away f), W * W' = 1 ∧ W' * W = 1 ∧
          W' * E.map (algebraMap R (Localization.Away f)) * W =
            Matrix.diagonal fun i =>
              if i.1 < (E.map (algebraMap R P.ResidueField)).rank then 1 else 0) ∧
        ∀ (Q : Ideal R) [Q.IsPrime], f ∉ Q →
          (E.map (algebraMap R Q.ResidueField)).rank =
            (E.map (algebraMap R P.ResidueField)).rank) ∧
    ∀ (R : Type*) [CommRing R], (∃! m : Ideal R, m.IsMaximal) →
      ∀ (M : Type*) [AddCommGroup M] [Module R M], Module.Finite R M → Module.Projective R M →
        ∃ n : ℕ, Nonempty (Basis (Fin n) R M) := by
  refine ⟨fun R _ n E hE P _ => ?_, fun R _ hR M _ _ _ _ => ?_⟩
  · obtain ⟨W, hW, h⟩ := repaired E hE P
    refine ⟨W.det, hW, ?_, fun Q _ hQ => ?_⟩
    · obtain ⟨V, V', -, h1, h2, h3⟩ := conjugate (algebraMap R (Localization.Away W.det)) h
        (IsLocalization.Away.algebraMap_isUnit _)
      exact ⟨V, V', h1, h2, h3⟩
    · obtain ⟨V, V', -, h1, h2, h3⟩ := conjugate (algebraMap R Q.ResidueField) h
        (isUnit_iff_ne_zero.2 fun h0 => hQ (Ideal.algebraMap_residueField_eq_zero.1 h0))
      exact rank_of_conjugate (rank_le _) h1 h2 h3
  · -- Step 5
    obtain ⟨m, hm, uniq⟩ := hR
    have := hm.isPrime
    obtain ⟨n, π, σ, E, -, hσ, hE, hEE⟩ := image (R := R) (M := M)
    obtain ⟨W, hW, h⟩ := repaired E hEE m
    have unit : IsUnit W.det := by
      by_contra hu
      obtain ⟨m', hm', hd⟩ := exists_max_ideal_of_mem_nonunits hu
      exact hW (uniq m' hm' ▸ hd)
    obtain ⟨V, V', -, h1, h2, h3⟩ := conjugate (RingHom.id R) h unit
    obtain ⟨b, -⟩ := columns h1 h2 h3
    obtain ⟨e⟩ := retract σ π hσ
    have hid : E.map (RingHom.id R) = E := by ext; simp
    rw [hid, hE] at b
    exact ⟨_, ⟨(b.map e.symm).reindex (Fintype.equivFin _)⟩⟩

end Arche.Lessons.Next.N1Near.Idempotent

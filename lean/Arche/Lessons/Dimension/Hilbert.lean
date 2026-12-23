import Arche.Lessons.Dimension.HilbertFunction
import Arche.Lessons.Dimension.HomogeneousParameters

/-!
The Hilbert polynomial and its degree.
-/

namespace Arche.Lessons.Dimension.Hilbert
open MvPolynomial Shared2 GradedModules GradedPrimes HomogeneousParameters

-- These instances of Mathlib find that a field is a Noetherian ring by way of its height theorem.
attribute [-instance] IsRegularLocalRing.instOfIsLocalRingOfIsDomainOfIsPrincipalIdealRing
attribute [-instance] instIsRegularRingOfIsDedekindDomain
attribute [-instance] Ideal.finiteHeight_of_isNoetherianRing
attribute [-instance] instFiniteRingKrullDimOfIsLocalRing
attribute [local instance] MvPolynomial.gradedAlgebra

universe u v
variable {K : Type u} [Field K] {σ : Type*} [Finite σ]

/-! ### The existence of the polynomial for `A = S/I` -/

/-- The polynomial ring is a graded module; the parts of negative degree are `0`. -/
noncomputable def ring : Graded (K := K) (σ := σ) (M := MvPolynomial σ K)
    fun k : ℤ => if 0 ≤ k then homogeneousSubmodule σ K k.toNat else ⊥ where
  π k := if 0 ≤ k then homogeneousComponent k.toNat else 0
  mem k p := by
    split_ifs
    · exact homogeneousComponent_mem _ p
    · exact zero_mem _
  self k p hp := by
    split_ifs at hp ⊢
    · exact homogeneousComponent_eq_self hp
    · exact ((Submodule.mem_bot K).mp hp).symm
  other j k p hp ne := by
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk]
      split_ifs at hp
      · rw [homogeneousComponent_of_mem hp, ite_eq_right (by omega)]
      · rw [(Submodule.mem_bot K).mp hp, map_zero]
    · rw [ite_eq_right hk]; rfl
  sum p := ⟨(Finset.range (p.totalDegree + 1)).image Nat.cast, by
    rw [Finset.sum_image Nat.cast_injective.injOn]
    conv_lhs => rw [← sum_homogeneousComponent p]
    exact Finset.sum_congr rfl fun k _ => by simp⟩
  mul a k p hp := by
    split_ifs at hp with hk
    · rw [ite_eq_left (by omega), show (k + a.degree).toNat = a.degree + k.toNat by omega]
      exact (isHomogeneous_monomial 1 rfl).mul hp
    · rw [(Submodule.mem_bot K).mp hp, smul_zero]
      exact zero_mem _

lemma exists_polynomial {n : ℕ} {I : Ideal (MvPolynomial (Fin n) K)} (hI : Hom I) :
    ∃ p : Polynomial ℚ, p.degree < n ∧
      ∃ N : ℕ, ∀ k ≥ N, (Module.finrank K (part I k) : ℚ) = p.eval (k : ℚ) := by
  let g := HilbertFunction.quotient (ring (K := K) (σ := Fin n)) I (by
    intro k p hp
    change (if 0 ≤ k then homogeneousComponent k.toNat else 0 : _ →ₗ[K] _) p ∈ I
    split_ifs
    · exact homogeneousComponent_mem_of_mem hI hp _
    · exact zero_mem _)
  obtain ⟨p, hp, N, hN⟩ := HilbertFunction.polynomial_of_graded Finset.univ g
    fun i hi => (hi (Finset.mem_univ i)).elim
  rw [Finset.card_univ, Fintype.card_fin] at hp
  refine ⟨p, hp, N.toNat, fun k hk => ?_⟩
  have := hN k (by omega)
  simp only [Int.toNat_natCast, Int.cast_natCast] at this
  exact this

/-! ### Step 3: the degree -/

/-- The monomials of degree `j` in the parameters are independent elements of degree `ej`. -/
lemma lower {I : Ideal (MvPolynomial σ K)} {c e : ℕ} {y : Fin (c + 1) → MvPolynomial σ K}
    (hy : ∀ i, (y i).IsHomogeneous e)
    (indep : AlgebraicIndependent K fun i => Ideal.Quotient.mk I (y i)) (j : ℕ) :
    (j + c).choose c ≤ Module.finrank K (part I (e * j)) := by
  let Y := aeval (R := K) fun i => Ideal.Quotient.mk I (y i)
  have le : (homogeneousSubmodule (Fin (c + 1)) K j).map Y.toLinearMap ≤ part I (e * j) := by
    rintro _ ⟨p, hp, rfl⟩
    refine mem_part.mpr ⟨aeval y p, IsHomogeneous.aeval hp y hy, ?_⟩
    exact (comp_aeval_apply y (Ideal.Quotient.mkₐ K I) p)
  rw [← finrank_forms (K := K) c j,
    (Submodule.equivMapOfInjective Y.toLinearMap indep _).finrank_eq]
  exact Submodule.finrank_mono le

lemma finrank_sup_le {V ι : Type*} [AddCommGroup V] [Module K V] (s : Finset ι) (U : ι → Submodule K V)
    [∀ i, Module.Finite K (U i)] : Module.finrank K ↥(s.sup U) ≤ ∑ i ∈ s, Module.finrank K (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

/-- The number of the products `y^β x^α` of degree `ej` is at most the number of the `α` times the
number of the monomials of degree `j`. -/
lemma upper {I : Ideal (MvPolynomial σ K)} {c e N : ℕ} {y : Fin (c + 1) → MvPolynomial σ K}
    (he : 0 < e) (gen : ∀ k, part I k ≤ Submodule.span K (products I y e N k)) : ∃ q : ℕ, ∀ j,
      Module.finrank K (part I (e * j)) ≤ q * (j + c).choose c := by
  let Y := aeval (R := K) fun i => Ideal.Quotient.mk I (y i)
  let F := (Finsupp.finite_of_degree_lt (σ := σ) N).toFinset
  refine ⟨F.card, fun j => ?_⟩
  let U (α : σ →₀ ℕ) : Submodule K (MvPolynomial σ K ⧸ I) :=
    (homogeneousSubmodule (Fin (c + 1)) K (j - α.degree / e)).map
      (LinearMap.mulRight K (Ideal.Quotient.mk I (monomial α 1)) ∘ₗ Y.toLinearMap)
  have le : part I (e * j) ≤ F.sup U := by
    refine (gen _).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨β, α, hα, deg, rfl⟩
    refine Finset.le_sup (f := U) (b := α) ((Finsupp.finite_of_degree_lt N).mem_toFinset.mpr hα)
      ⟨monomial β 1, isHomogeneous_monomial 1 ?_, rfl⟩
    have le : β.degree ≤ j := Nat.le_of_mul_le_mul_left (by omega) he
    have : α.degree = e * (j - β.degree) := by rw [Nat.mul_sub]; omega
    rw [this, Nat.mul_div_cancel_left _ he]
    omega
  calc Module.finrank K (part I (e * j)) ≤ _ := Submodule.finrank_mono le
    _ ≤ ∑ α ∈ F, Module.finrank K (U α) := finrank_sup_le F U
    _ ≤ ∑ α ∈ F, (j + c).choose c := Finset.sum_le_sum fun α _ => by
        refine (Submodule.finrank_map_le _ _).trans ?_
        rw [finrank_forms]
        exact Nat.choose_le_choose c (Nat.add_le_add_right (Nat.sub_le _ _) c)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- Degrees of polynomials are compared by their values. -/
lemma degree_le_of_le {P Q : Polynomial ℚ} (N : ℕ)
    (h : ∀ j : ℕ, N ≤ j → 0 ≤ Q.eval (j : ℚ) ∧ Q.eval (j : ℚ) ≤ P.eval (j : ℚ)) :
    Q.degree ≤ P.degree := by
  by_contra! lt
  have small := (Polynomial.isLittleO_atTop_of_degree_lt P Q lt).def (c := 1 / 2) (by norm_num)
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp small
  obtain ⟨M, hM⟩ := exists_nat_ge b
  have : Q = 0 := eq_of_eventually_eq (max N M) fun j hj => by
    have h₁ := h j (by omega)
    have h₂ := hb j (hM.trans (by exact_mod_cast (le_max_right N M).trans hj))
    rw [← Rat.norm_cast_real, ← Rat.norm_cast_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by exact_mod_cast h₁.1.trans h₁.2), abs_of_nonneg (by exact_mod_cast h₁.1)] at h₂
    have h₂ : P.eval (j : ℚ) ≤ 1 / 2 * Q.eval (j : ℚ) := by
      have : ((P.eval (j : ℚ) : ℚ) : ℝ) ≤ ((1 / 2 * Q.eval (j : ℚ) : ℚ) : ℝ) := by
        push_cast
        exact h₂
      exact_mod_cast this
    rw [Polynomial.eval_zero]
    linarith
  rw [this] at lt
  simp at lt

/-- ring.dimension.hilbert.proof, Step 3. -/
theorem degree_eq {I : Ideal (MvPolynomial σ K)}
    (hI : ∃ T : Set (MvPolynomial σ K), (∀ f ∈ T, ∃ k, f.IsHomogeneous k) ∧ I = Ideal.span T)
    (ne : I ≠ ⊤) {d : ℕ} (hd : ringKrullDim (MvPolynomial σ K ⧸ I) = d) {p : Polynomial ℚ} {N₀ : ℕ}
    (hp : ∀ k ≥ N₀, (Module.finrank K (part I k) : ℚ) = p.eval (k : ℚ)) :
    (1 ≤ d → p.degree = (d - 1 : ℕ)) ∧ (d = 0 → p = 0) := by
  have hom : Hom I := by
    obtain ⟨T, hT, rfl⟩ := hI
    exact Ideal.homogeneous_span _ _ hT
  obtain ⟨y, e, N, he, hy, indep, -, gen⟩ := homogeneous_parameters hom ne hd
  cases d with
  | zero =>
    refine ⟨by omega, fun _ => eq_of_eventually_eq (max N₀ N) fun k hk => ?_⟩
    -- There are no products of large degree.
    have empty : products I y e N k = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro _ ⟨β, α, hα, deg, -⟩
      rw [Subsingleton.elim β 0, map_zero, mul_zero] at deg
      omega
    have zero : part I k = ⊥ := le_bot_iff.mp ((gen k).trans (by rw [empty, Submodule.span_empty]))
    rw [← hp k (by omega), zero]
    simp
  | succ c =>
    refine ⟨fun _ => ?_, by omega⟩
    rw [Nat.add_sub_cancel]
    obtain ⟨q, hq⟩ := upper he gen
    let B := Polynomial.preHilbertPoly ℚ c 0
    have evB (j : ℕ) : B.eval (j : ℚ) = (j + c).choose c :=
      Polynomial.preHilbertPoly_eq_choose_add_sub ℚ c (Nat.zero_le _)
    have B0 : B ≠ 0 := fun h => by
      have := Polynomial.leadingCoeff_preHilbertPoly ℚ c 0
      rw [show Polynomial.preHilbertPoly ℚ c 0 = 0 from h, Polynomial.leadingCoeff_zero] at this
      exact inv_ne_zero (by positivity) this.symm
    have degB : B.degree = c := by
      rw [Polynomial.degree_eq_natDegree B0, Polynomial.natDegree_preHilbertPoly]
    let p' := p.comp (Polynomial.C (e : ℚ) * Polynomial.X)
    have evp (j : ℕ) (hj : N₀ ≤ j) : p'.eval (j : ℚ) = Module.finrank K (part I (e * j)) := by
      rw [hp _ (hj.trans (Nat.le_mul_of_pos_left j he))]
      simp [p']
    -- `p(ej)` lies between the number of the monomials of degree `j` and a multiple of it.
    have low : B.degree ≤ p'.degree := degree_le_of_le N₀ fun j hj => by
      rw [evB, evp j hj]
      exact ⟨by positivity, by exact_mod_cast lower hy indep j⟩
    have high : p'.degree ≤ (Polynomial.C (q : ℚ) * B).degree := degree_le_of_le N₀ fun j hj => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, evB, evp j hj]
      exact ⟨by positivity, by exact_mod_cast hq j⟩
    have deg : p'.degree = c := by
      rw [← degB]
      refine le_antisymm (high.trans ((Polynomial.degree_mul_le _ _).trans ?_)) low
      exact (add_le_add_left Polynomial.degree_C_le _).trans (zero_add _).le
    have p0 : p ≠ 0 := by
      rintro rfl
      simp [p'] at deg
    rw [Polynomial.degree_eq_natDegree p0, ← Polynomial.natDegree_eq_of_degree_eq_some deg,
      Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (by positivity), mul_one]

/-- ring.dimension.hilbert.proof: (a) for a finitely generated graded module `M` with the parts `G k`,
where degree less than `n` admits the zero polynomial; (b) for `A = S/I` with an ideal `I ≠ S` generated
by homogeneous polynomials. -/
theorem hilbert (K : Type u) [Field K] (n : ℕ) :
    (∀ (M : Type v) [AddCommGroup M] [Module K M] [Module (MvPolynomial (Fin n) K) M]
      [IsScalarTower K (MvPolynomial (Fin n) K) M] [Module.Finite (MvPolynomial (Fin n) K) M]
      (G : ℤ → Submodule K M), DirectSum.IsInternal G →
      (∀ (j : ℕ) (k : ℤ) (f : MvPolynomial (Fin n) K) (m : M), f.IsHomogeneous j → m ∈ G k →
        f • m ∈ G (j + k)) →
      (∀ k, Module.Finite K (G k)) ∧ ∃ p : Polynomial ℚ, p.degree < n ∧
        ∃ N : ℤ, ∀ k ≥ N, (Module.finrank K (G k) : ℚ) = p.eval (k : ℚ)) ∧
    ∀ T : Set (MvPolynomial (Fin n) K), (∀ f ∈ T, ∃ k, f.IsHomogeneous k) → Ideal.span T ≠ ⊤ →
      ∃ (d : ℕ) (p : Polynomial ℚ), ringKrullDim (MvPolynomial (Fin n) K ⧸ Ideal.span T) = d ∧
        (∀ q : Polynomial ℚ, (∃ N : ℕ, ∀ k ≥ N,
          (Module.finrank K (part (Ideal.span T) k) : ℚ) = q.eval (k : ℚ)) ↔ q = p) ∧
        (1 ≤ d → p.degree = (d - 1 : ℕ)) ∧ (d = 0 → p = 0) := by
  refine ⟨fun M _ _ _ _ _ G int mul => HilbertFunction.hilbert_function G int mul, fun T hT ne => ?_⟩
  obtain ⟨p, -, N, hN⟩ := exists_polynomial (Ideal.homogeneous_span _ _ hT)
  -- The dimension is a natural number.
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (MvPolynomial (Fin n) K ⧸ Ideal.span T) = d := by
    have : Nontrivial (MvPolynomial (Fin n) K ⧸ Ideal.span T) := Ideal.Quotient.nontrivial_iff.mpr ne
    have le := ringKrullDim_quotient_le (Ideal.span T)
    rw [CommutativeRings.Dimension.polynomialDim] at le
    rw [dim_eq_height (Ideal.homogeneous_span _ _ hT) ne] at le ⊢
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (by exact_mod_cast le))
    exact ⟨d, by rw [← hd]; rfl⟩
  refine ⟨d, p, hd, fun q => ⟨?_, fun h => h ▸ ⟨N, hN⟩⟩, degree_eq ⟨T, hT, rfl⟩ ne hd hN⟩
  rintro ⟨N', hN'⟩
  exact eq_of_eventually_eq (max N N') fun k hk =>
    (hN' k (by omega)).symm.trans (hN k (by omega))

end Arche.Lessons.Dimension.Hilbert

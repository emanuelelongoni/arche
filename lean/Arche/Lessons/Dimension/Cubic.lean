import Arche.Lessons.Dimension.Transcendence

/-!
The twisted cubic: an ideal of height two that needs three generators.
-/

namespace Arche.Lessons.Dimension.Cubic
open MvPolynomial

-- These instances of Mathlib find that a field is a Noetherian ring by way of its height theorem.
attribute [-instance] IsRegularLocalRing.instOfIsLocalRingOfIsDomainOfIsPrincipalIdealRing
attribute [-instance] instIsRegularRingOfIsDedekindDomain
attribute [-instance] Ideal.finiteHeight_of_isNoetherianRing
attribute [-instance] instFiniteRingKrullDimOfIsLocalRing

variable (K : Type*) [Field K]

/-- `x ↦ s³`, `y ↦ s²t`, `z ↦ st²`, `w ↦ t³`. -/
noncomputable def φ : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0 ^ 3, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3]

/-- The three equations. -/
noncomputable def q : Fin 3 → MvPolynomial (Fin 4) K :=
  ![X 1 ^ 2 - X 0 * X 2, X 1 * X 2 - X 0 * X 3, X 2 ^ 2 - X 1 * X 3]

noncomputable def I : Ideal (MvPolynomial (Fin 4) K) :=
  Ideal.span {X 1 ^ 2 - X 0 * X 2, X 1 * X 2 - X 0 * X 3, X 2 ^ 2 - X 1 * X 3}

variable {K}

lemma q_mem (i : Fin 3) : q K i ∈ I K := by
  fin_cases i <;> exact Ideal.subset_span (by simp [q])

/-! ### Step 1: the kernel -/

/-- The monomials `x^a w^b`, `x^a w^b y`, `x^a w^b z`. -/
noncomputable def normal (j : ℕ × ℕ × Fin 3) : MvPolynomial (Fin 4) K :=
  X 0 ^ j.1 * X 3 ^ j.2.1 * ![1, X 1, X 2] j.2.2

/-- The exponents of their images. -/
noncomputable def expo (j : ℕ × ℕ × Fin 3) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![3 * j.1 + ![0, 2, 1] j.2.2, 3 * j.2.1 + ![0, 1, 2] j.2.2]

lemma φ_normal (j : ℕ × ℕ × Fin 3) : φ K (normal j) = monomial (expo j) 1 := by
  obtain ⟨a, b, i⟩ := j
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  fin_cases i <;> simp [φ, normal, expo] <;> ring

/-- Different members of the list have different images. -/
lemma expo_injective : Function.Injective expo := by
  rintro ⟨a, b, i⟩ ⟨a', b', i'⟩ h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [expo, Finsupp.equivFunOnFinite_symm_apply_apply] at h0 h1
  fin_cases i <;> fin_cases i' <;> simp at h0 h1 ⊢ <;> omega

/-- Replace `y²` by `xz`, `yz` by `xw` and `z²` by `yw`. -/
lemma reduce (n : ℕ) : ∀ a b c d : ℕ, b + c = n →
    (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d : MvPolynomial (Fin 4) K) ∈
      Submodule.span K (Set.range normal) ⊔ (I K).restrictScalars K := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c d h
    have step (u v r : MvPolynomial (Fin 4) K) (i : Fin 3)
        (hv : v ∈ Submodule.span K (Set.range normal) ⊔ (I K).restrictScalars K)
        (e : u = v + r * q K i) : u ∈ Submodule.span K (Set.range normal) ⊔
          (I K).restrictScalars K := by
      rw [e]
      exact add_mem hv (Submodule.mem_sup_right ((I K).mul_mem_left r (q_mem i)))
    have base (j) : (normal j : MvPolynomial (Fin 4) K) ∈
        Submodule.span K (Set.range normal) ⊔ (I K).restrictScalars K :=
      Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
    match b, c, h with
    | b + 2, c, h =>
      exact step _ _ (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d) 0
        (ih (b + (c + 1)) (by omega) (a + 1) b (c + 1) d rfl) (by simp only [q, Matrix.cons_val]; ring)
    | b + 1, c + 1, h =>
      exact step _ _ (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d) 1
        (ih (b + c) (by omega) (a + 1) b c (d + 1) rfl) (by simp only [q, Matrix.cons_val]; ring)
    | b, c + 2, h =>
      exact step _ _ (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d) 2
        (ih (b + 1 + c) (by omega) a (b + 1) c (d + 1) rfl) (by simp only [q, Matrix.cons_val]; ring)
    | 0, 0, h => simpa [normal] using base (a, d, 0)
    | 1, 0, h => simpa [normal, mul_right_comm] using base (a, d, 1)
    | 0, 1, h => simpa [normal, mul_right_comm] using base (a, d, 2)

lemma reduce_all (p : MvPolynomial (Fin 4) K) :
    p ∈ Submodule.span K (Set.range normal) ⊔ (I K).restrictScalars K := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have := Submodule.smul_mem _ c (reduce (K := K) _ (m 0) (m 1) (m 2) (m 3) rfl)
    rwa [show monomial m c = c • (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * X 3 ^ m 3 :
      MvPolynomial (Fin 4) K) by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four, C_mul']]
  | add p r hp hr => exact add_mem hp hr

/-- A combination of the normal monomials lies in the kernel only if it is `0`. -/
lemma eq_zero_of_normal {v : MvPolynomial (Fin 4) K} (hv : v ∈ Submodule.span K (Set.range normal))
    (h : φ K v = 0) : v = 0 := by
  rw [← Finsupp.range_linearCombination] at hv
  obtain ⟨c, rfl⟩ := hv
  have indep : LinearIndependent K fun j => (φ K).toLinearMap (normal j) := by
    have := (basisMonomials (Fin 2) K).linearIndependent.comp expo expo_injective
    convert this using 2 with j
    simp [φ_normal]
  have : Finsupp.linearCombination K (fun j => (φ K).toLinearMap (normal j)) c = 0 := by
    rw [← h]
    exact (Finsupp.apply_linearCombination K (φ K).toLinearMap normal c).symm
  rw [linearIndependent_iff.mp indep c this, map_zero]

theorem ker_eq : RingHom.ker (φ K).toRingHom = I K := by
  have le : I K ≤ RingHom.ker (φ K).toRingHom := by
    rw [I, Ideal.span_le]
    rintro _ (rfl | rfl | rfl) <;> simp [φ, RingHom.mem_ker] <;> ring
  refine le_antisymm (fun p hp => ?_) le
  obtain ⟨v, hv, r, hr, rfl⟩ := Submodule.mem_sup.mp (reduce_all p)
  have hr : r ∈ I K := hr
  have : φ K v = 0 := by
    have h1 : φ K (v + r) = 0 := hp
    rwa [map_add, show φ K r = 0 from le hr, add_zero] at h1
  rw [eq_zero_of_normal hv this, zero_add]
  exact hr

/-! ### Step 2: the height -/

/-- `s³` and `t³` are algebraically independent. -/
lemma cubes : AlgebraicIndependent K ![(X 0 ^ 3 : MvPolynomial (Fin 2) K), X 1 ^ 3] := by
  have : aeval ![(X 0 ^ 3 : MvPolynomial (Fin 2) K), X 1 ^ 3] = expand 3 := by
    ext i; fin_cases i <;> simp
  rw [AlgebraicIndependent, this]
  exact expand_injective (by norm_num)

theorem dim_quotient : ringKrullDim (MvPolynomial (Fin 4) K ⧸ I K) = 2 := by
  rw [← ker_eq]
  have : (RingHom.ker (φ K).toRingHom).IsPrime := RingHom.ker_isPrime _
  let ψ : (MvPolynomial (Fin 4) K ⧸ RingHom.ker (φ K).toRingHom) →ₐ[K] MvPolynomial (Fin 2) K :=
    Ideal.kerLiftAlg (φ K)
  have inj : Function.Injective ψ := Ideal.kerLiftAlg_injective _
  obtain ⟨d, ⟨⟨u, hu⟩, max⟩, dim, -⟩ := Transcendence.dimension_transcendence K
    (MvPolynomial (Fin 4) K ⧸ RingHom.ker (φ K).toRingHom)
  obtain ⟨d', ⟨-, max'⟩, dim', -⟩ := Transcendence.dimension_transcendence K (MvPolynomial (Fin 2) K)
  rw [CommutativeRings.Dimension.polynomialDim] at dim'
  have two : d' = 2 := by exact_mod_cast dim'.symm
  -- Any three elements are dependent.
  have le : d ≤ 2 := two ▸ max' ⟨_, (ψ.algebraicIndependent_iff inj).mpr hu⟩
  -- The classes of `x` and `w` are independent.
  have ge : 2 ≤ d := max ⟨![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 3)],
    (ψ.algebraicIndependent_iff inj).mp (by
      convert cubes (K := K) using 1
      ext i : 1
      fin_cases i
      · exact (Ideal.kerLiftAlg_mk (φ K) (X 0)).trans (by simp [φ])
      · exact (Ideal.kerLiftAlg_mk (φ K) (X 3)).trans (by simp [φ]))⟩
  rw [dim, le_antisymm le ge]
  rfl

theorem height_eq : (I K).height = 2 := by
  have : (I K).IsPrime := ker_eq (K := K) ▸ RingHom.ker_isPrime _
  obtain ⟨d, -, -, all⟩ := Transcendence.dimension_transcendence K (MvPolynomial (Fin 4) K)
  have h := all (I K) this
  rw [dim_quotient, CommutativeRings.Dimension.polynomialDim] at h
  have : ((I K).height : WithBot ℕ∞) + (2 : ℕ) = (2 : ℕ) + (2 : ℕ) := h.trans (by norm_num)
  exact WithBot.coe_injective (ENat.WithBot.add_natCast_cancel.mp this)

/-! ### Step 3: the number of generators -/

/-- All elements of `I` have only terms of degree at least two. -/
lemma low : I K ≤ idealOfVars (Fin 4) K ^ 2 := by
  have m (i j : Fin 4) : (X i * X j : MvPolynomial (Fin 4) K) ∈ idealOfVars (Fin 4) K ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (Ideal.subset_span ⟨j, rfl⟩)
  rw [I, Ideal.span_le]
  rintro _ (rfl | rfl | rfl)
  · rw [pow_two (X 1)]; exact sub_mem (m _ _) (m _ _)
  · exact sub_mem (m _ _) (m _ _)
  · rw [pow_two (X 2)]; exact sub_mem (m _ _) (m _ _)

/-- The terms of degree two of `a f` are `a₀ f₂`. -/
lemma second (a : MvPolynomial (Fin 4) K) {f : MvPolynomial (Fin 4) K} (hf : f ∈ I K) :
    homogeneousComponent 2 (a * f) = a.coeff 0 • homogeneousComponent 2 f := by
  have h1 : a - C (a.coeff 0) ∈ idealOfVars (Fin 4) K ^ 1 := by
    rw [mem_pow_idealOfVars_iff']
    intro x hx
    rw [show x = 0 from (Finsupp.degree_eq_zero_iff x).mp (by omega)]
    simp
  have h3 : (a - C (a.coeff 0)) * f ∈ idealOfVars (Fin 4) K ^ 3 := by
    rw [show 3 = 1 + 2 from rfl, pow_add]
    exact Ideal.mul_mem_mul h1 (low hf)
  have zero : homogeneousComponent 2 ((a - C (a.coeff 0)) * f) = 0 := by
    ext x
    rw [coeff_homogeneousComponent]
    split_ifs with hx
    · exact (mem_pow_idealOfVars_iff' _ _).mp h3 x (by rw [hx]; norm_num)
    · simp
  rw [sub_mul, map_sub, sub_eq_zero, homogeneousComponent_C_mul] at zero
  rw [zero, C_mul']

/-- `y² - xz`, `yz - xw` and `z² - yw` are linearly independent. -/
lemma q_independent : LinearIndependent K (q K) := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  rw [Fin.sum_univ_three] at h
  -- The values at three points; only the terms `y²`, `yz` and `z²` matter.
  have h0 := congrArg (eval ![0, 1, 0, 0]) h
  have h2 := congrArg (eval ![0, 0, 1, 0]) h
  have h1 := congrArg (eval ![0, 1, 1, 0]) h
  simp [q, smul_eval] at h0 h1 h2
  intro i
  fin_cases i
  · exact h0
  · simpa [h0, h2] using h1
  · exact h2

theorem not_two (f g : MvPolynomial (Fin 4) K) : I K ≠ Ideal.span {f, g} := by
  classical
  intro h
  have hf : f ∈ I K := h ▸ Ideal.subset_span (by simp)
  have hg : g ∈ I K := h ▸ Ideal.subset_span (by simp)
  let w : Finset (MvPolynomial (Fin 4) K) := {homogeneousComponent 2 f, homogeneousComponent 2 g}
  have quad (i : Fin 3) : homogeneousComponent 2 (q K i) = q K i := by
    apply homogeneousComponent_eq_self
    have m (i j : Fin 4) : (X i * X j : MvPolynomial (Fin 4) K).IsHomogeneous 2 :=
      (isHomogeneous_X K i).mul (isHomogeneous_X K j)
    fin_cases i
    · simpa [q, pow_two] using (m 1 1).sub (m 0 2)
    · simpa [q] using (m 1 2).sub (m 0 3)
    · simpa [q, pow_two] using (m 2 2).sub (m 1 3)
  have sub : Set.range (q K) ≤ Submodule.span K (w : Set (MvPolynomial (Fin 4) K)) := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.mp (h ▸ q_mem (K := K) i)
    rw [← quad i, ← e, map_add, second a hf, second b hg]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [w])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [w])))
  have := linearIndependent_le_span_aux' (q K) q_independent _ sub
  have card : w.card ≤ 2 := Finset.card_le_two
  simp at this
  omega

/-- x.ring.dimension.cubic.solution: the kernel, its height, and two elements do not generate it. -/
theorem cubic (K : Type*) [Field K] :
    let S := MvPolynomial (Fin 4) K
    let φ : S →ₐ[K] MvPolynomial (Fin 2) K :=
      aeval ![X 0 ^ 3, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3]
    let I : Ideal S := Ideal.span {X 1 ^ 2 - X 0 * X 2, X 1 * X 2 - X 0 * X 3, X 2 ^ 2 - X 1 * X 3}
    RingHom.ker φ.toRingHom = I ∧ I.height = 2 ∧ ¬ ∃ f g : S, I = Ideal.span {f, g} :=
  ⟨ker_eq, height_eq, fun ⟨f, g, h⟩ => not_two f g h⟩

end Arche.Lessons.Dimension.Cubic

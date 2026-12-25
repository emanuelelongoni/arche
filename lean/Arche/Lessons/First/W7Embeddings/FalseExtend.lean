import Arche.Lessons.First.W7Embeddings.Extend

/-!
# An automorphism of a middle field that does not extend

Certifies `fld.embeddings.false-extend.witness`.
-/

namespace Arche.Lessons.First.W7Embeddings.FalseExtend

open Polynomial IntermediateField W7Extensions W7Extensions.OneElement
  W7Extensions.MinimalPolynomial

/-! ### The change of sign on `ℚ(√2)` -/

theorem ns2 : ¬ IsSquare (2 : ℚ) := by norm_num

section Flip
variable {F : Type*} [Field F] [Algebra ℚ F] {s : F} (hs : s ^ 2 = 2)
include hs

theorem hs' : s ^ 2 = algebraMap ℚ F 2 := by rw [hs, map_ofNat]

/-- `1, s` is a basis of `ℚ(s)`: existence of the coordinates. -/
theorem coords (z : ℚ⟮s⟯) : ∃ p : ℚ × ℚ, (z : F) = algebraMap ℚ F p.1 + algebraMap ℚ F p.2 * s := by
  obtain ⟨p, q, h⟩ := (Quadratic.mem_iff ns2 (hs' hs) z).1 z.2
  exact ⟨(p, q), h⟩

/-- `1, s` is a basis of `ℚ(s)`: uniqueness of the coordinates. -/
theorem unique {p q p' q' : ℚ} (h : algebraMap ℚ F p + algebraMap ℚ F q * s =
    algebraMap ℚ F p' + algebraMap ℚ F q' * s) : p = p' ∧ q = q' := by
  have := Quadratic.coords_zero (Quadratic.not_mem ns2 (hs' hs)) (x := p - p') (y := q - q')
    (by simp only [map_sub]; linear_combination h)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

/-- The map `p + q s ↦ p - q s`. -/
noncomputable def flipFun (z : ℚ⟮s⟯) : ℚ⟮s⟯ :=
  ⟨algebraMap ℚ F (coords hs z).choose.1 - algebraMap ℚ F (coords hs z).choose.2 * s,
    sub_mem (ℚ⟮s⟯.algebraMap_mem _) (mul_mem (ℚ⟮s⟯.algebraMap_mem _) (mem_adjoin_simple_self ℚ s))⟩

theorem flipFun_eq {z : ℚ⟮s⟯} {p q : ℚ} (h : (z : F) = algebraMap ℚ F p + algebraMap ℚ F q * s) :
    (flipFun hs z : F) = algebraMap ℚ F p - algebraMap ℚ F q * s := by
  obtain ⟨h1, h2⟩ := unique hs ((coords hs z).choose_spec.symm.trans h)
  change algebraMap ℚ F (coords hs z).choose.1 - algebraMap ℚ F (coords hs z).choose.2 * s = _
  rw [h1, h2]

/-- The change of sign is an automorphism of `ℚ(s)`. -/
theorem flip : ∃ τ : ℚ⟮s⟯ ≃ₐ[ℚ] ℚ⟮s⟯, ∀ (z : ℚ⟮s⟯) (p q : ℚ),
    (z : F) = algebraMap ℚ F p + algebraMap ℚ F q * s →
      (τ z : F) = algebraMap ℚ F p - algebraMap ℚ F q * s := by
  have key := fun {z p q} => flipFun_eq hs (z := z) (p := p) (q := q)
  have const (c : ℚ) : flipFun hs (algebraMap ℚ ℚ⟮s⟯ c) = algebraMap ℚ ℚ⟮s⟯ c := by
    apply Subtype.ext
    rw [key (p := c) (q := 0) (by simp)]
    simp
  let φ : ℚ⟮s⟯ →+* ℚ⟮s⟯ :=
    { toFun := flipFun hs
      map_one' := by simpa using const 1
      map_zero' := by simpa using const 0
      map_add' := fun z w => by
        obtain ⟨⟨p, q⟩, hz⟩ := coords hs z
        obtain ⟨⟨p', q'⟩, hw⟩ := coords hs w
        apply Subtype.ext
        rw [IntermediateField.coe_add, key hz, key hw, key (p := p + p') (q := q + q') (by
          rw [IntermediateField.coe_add, hz, hw]; simp only [map_add]; ring)]
        simp only [map_add]; ring
      map_mul' := fun z w => by
        obtain ⟨⟨p, q⟩, hz⟩ := coords hs z
        obtain ⟨⟨p', q'⟩, hw⟩ := coords hs w
        apply Subtype.ext
        rw [IntermediateField.coe_mul, key hz, key hw,
          key (p := p * p' + 2 * (q * q')) (q := p * q' + q * p') (by
            rw [IntermediateField.coe_mul, hz, hw]
            simp only [map_add, map_mul, map_ofNat]
            linear_combination (algebraMap ℚ F q * algebraMap ℚ F q') * hs)]
        simp only [map_add, map_mul, map_ofNat]
        linear_combination (-(algebraMap ℚ F q * algebraMap ℚ F q')) * hs }
  have invol : Function.Involutive φ := fun z => by
    obtain ⟨⟨p, q⟩, hz⟩ := coords hs z
    apply Subtype.ext
    have h1 : (φ z : F) = algebraMap ℚ F p + algebraMap ℚ F (-q) * s := by
      rw [map_neg, neg_mul, ← sub_eq_add_neg]
      exact key hz
    refine (key h1).trans ?_
    rw [hz, map_neg]; ring
  exact ⟨AlgEquiv.ofCommutes (RingEquiv.ofBijective φ invol.bijective) const, fun z p q h => key h⟩

/-- `s` is not a square in `ℚ(s)`. -/
theorem not_square : ¬ IsSquare (OneRoot.gen ℚ s) := by
  rintro ⟨z, hz⟩
  obtain ⟨⟨p, q⟩, h⟩ := coords hs z
  have h1 : s = z * z := congrArg Subtype.val hz
  have h2 := unique hs (p := 0) (q := 1) (p' := p ^ 2 + 2 * q ^ 2) (q' := 2 * p * q) (by
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, map_one, zero_add, one_mul]
    rw [h] at h1
    linear_combination h1 + (algebraMap ℚ F q) ^ 2 * hs)
  have p0 : p = 0 := by nlinarith [h2.1, sq_nonneg p, sq_nonneg q]
  have := h2.2
  rw [p0] at this
  norm_num at this

end Flip

/-! ### The fields -/

/-- The real fourth root of 2. -/
noncomputable def g : ℝ := √(√2)

theorem g_sq : g ^ 2 = √2 := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem g_four : g ^ 4 = 2 := by
  rw [show g ^ 4 = (g ^ 2) ^ 2 by ring, g_sq, Real.sq_sqrt (by norm_num)]

theorem g_alg : IsAlgebraic ℚ g :=
  ⟨X ^ 4 - C 2, (monic_X_pow_sub_C 2 (by norm_num)).ne_zero, by simp [g_four]⟩

/-- `L = ℚ(⁴√2)`, inside the real numbers. -/
noncomputable abbrev L : IntermediateField ℚ ℝ := ℚ⟮g⟯

/-- `√2` as an element of `L`. -/
noncomputable def s : L := OneRoot.gen ℚ g ^ 2

theorem s_eq : (s : ℝ) = √2 := g_sq

theorem s_sq : s ^ 2 = 2 := by
  apply Subtype.ext
  rw [IntermediateField.coe_pow, s_eq]
  exact Real.sq_sqrt (by norm_num)

/-- `M = ℚ(√2)`, inside `L`. -/
noncomputable abbrev M : IntermediateField ℚ L := ℚ⟮s⟯

/-- The square of a real number is not `-√2`. -/
theorem no_root (b : L) : b ^ 2 ≠ -s := by
  intro h
  have h1 : (b : ℝ) ^ 2 = -√2 := by
    rw [← s_eq]
    exact congrArg Subtype.val h
  have : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  nlinarith [sq_nonneg (b : ℝ)]

/-- No extension: `b = σ(⁴√2)` would satisfy `b² = σ(√2) = -√2 < 0`. -/
theorem no_extension {τ : M ≃ₐ[ℚ] M} (hτ : (τ (OneRoot.gen ℚ s) : L) = -s) (σ : L ≃ₐ[ℚ] L) :
    ¬ ∀ z : M, σ z = τ z := by
  intro h
  refine no_root (σ (OneRoot.gen ℚ g)) ?_
  rw [← map_pow, ← hτ]
  exact h (OneRoot.gen ℚ s)

/-! ### The larger field `ℚ(⁴√2, i)` -/

/-- `N = ℚ(⁴√2, i)`, inside the complex numbers. -/
noncomputable abbrev N : IntermediateField ℚ ℂ := adjoin ℚ {(g : ℂ), Complex.I}

noncomputable def gN : N := ⟨g, subset_adjoin ℚ _ (by simp)⟩
noncomputable def iN : N := ⟨Complex.I, subset_adjoin ℚ _ (by simp)⟩

theorem gN_four : gN ^ 4 = 2 := by
  apply Subtype.ext
  change (g : ℂ) ^ 4 = 2
  exact_mod_cast g_four

theorem iN_sq : iN ^ 2 = -1 := Subtype.ext Complex.I_sq

theorem gN_sq : ((gN ^ 2 : N) : ℂ) = ((√2 : ℝ) : ℂ) := by
  change (g : ℂ) ^ 2 = _
  exact_mod_cast g_sq

/-- `N` is generated by the two elements. -/
theorem N_gen : adjoin ℚ (Set.range ![gN, iN]) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  rw [← mem_lift]
  refine adjoin_le_iff.2 ?_ z.2
  rintro w (rfl | rfl)
  · exact (mem_lift gN).2 (subset_adjoin ℚ _ ⟨0, rfl⟩)
  · exact (mem_lift iN).2 (subset_adjoin ℚ _ ⟨1, rfl⟩)

theorem N_fin : FiniteDimensional ℚ N := by
  refine finiteDimensional_adjoin ?_
  rintro w (rfl | rfl)
  · refine IsAlgebraic.isIntegral ⟨X ^ 4 - C 2, (monic_X_pow_sub_C 2 (by norm_num)).ne_zero, ?_⟩
    have := congrArg Subtype.val gN_four
    change (g : ℂ) ^ 4 = 2 at this
    simp [this]
  · exact IsAlgebraic.isIntegral ⟨X ^ 2 - C (-1), (monic_X_pow_sub_C _ (by norm_num)).ne_zero,
      by simp⟩

/-- The two polynomials `X⁴ - 2` and `X² + 1` are products of polynomials of degree 1 over `N`. -/
theorem N_splits : ∀ j : Fin 2,
    ((![X ^ 4 - C 2, X ^ 2 - C (-1)] j : ℚ[X]).map (algebraMap ℚ N)).Splits := by
  have h4 : (C gN) ^ 4 = (2 : N[X]) := by rw [← C_pow, gN_four]; rfl
  have h2 : (C iN) ^ 2 = (-1 : N[X]) := by rw [← C_pow, iN_sq]; simp
  intro j
  fin_cases j
  · have : ((X ^ 4 - C 2 : ℚ[X]).map (algebraMap ℚ N)) =
        (X - C gN) * (X - C (-gN)) * ((X - C (iN * gN)) * (X - C (-(iN * gN)))) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_ofNat,
        Polynomial.map_ofNat, C_neg, C_mul]
      linear_combination h4 + (X ^ 2 * C gN ^ 2 - C gN ^ 4) * h2
    change ((X ^ 4 - C 2 : ℚ[X]).map (algebraMap ℚ N)).Splits
    rw [this]
    exact ((Splits.X_sub_C _).mul (.X_sub_C _)).mul ((Splits.X_sub_C _).mul (.X_sub_C _))
  · have : ((X ^ 2 - C (-1) : ℚ[X]).map (algebraMap ℚ N)) = (X - C iN) * (X - C (-iN)) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_neg, map_one,
        Polynomial.map_neg, Polynomial.map_one]
      linear_combination h2
    change ((X ^ 2 - C (-1) : ℚ[X]).map (algebraMap ℚ N)).Splits
    rw [this]
    exact (Splits.X_sub_C _).mul (.X_sub_C _)

/-- In `N` the automorphism does extend, by `fld.embeddings.extend`. -/
theorem N_extends : ∃ ρ : N ≃ₐ[ℚ] N, ∀ (z : N) (p q : ℚ),
    (z : ℂ) = p + q * (√2 : ℝ) → (ρ z : ℂ) = p - q * (√2 : ℝ) := by
  have h2 : (gN ^ 2) ^ 2 = 2 := by rw [← pow_mul]; exact gN_four
  obtain ⟨τ, hτ⟩ := flip h2
  obtain ⟨ρ, hρ⟩ := Extend.middle (σ := algebraMap ℚ N) (a := ![gN, iN])
    (f := ![X ^ 4 - C 2, X ^ 2 - C (-1)]) N_gen
    (fun j => by
      fin_cases j
      · change 0 < (X ^ 4 - C 2 : ℚ[X]).natDegree
        rw [natDegree_X_pow_sub_C]; norm_num
      · change 0 < (X ^ 2 - C (-1) : ℚ[X]).natDegree
        rw [natDegree_X_pow_sub_C]; norm_num)
    (fun j => by
      fin_cases j
      · change aeval gN (X ^ 4 - C 2 : ℚ[X]) = 0
        simp [gN_four]
      · change aeval iN (X ^ 2 - C (-1) : ℚ[X]) = 0
        simp [iN_sq])
    N_splits ℚ⟮gN ^ 2⟯ (ℚ⟮gN ^ 2⟯.val.toRingHom.comp τ.toRingEquiv.toRingHom)
    (fun c => congrArg Subtype.val (τ.commutes c))
  have := N_fin
  let φ : N →ₐ[ℚ] N := { ρ with commutes' := fun c => by simp }
  refine ⟨AlgEquiv.ofBijective φ ⟨ρ.injective,
    (LinearMap.injective_iff_surjective (f := φ.toLinearMap)).1 ρ.injective⟩, fun z p q hz => ?_⟩
  have hz' : z = algebraMap ℚ N p + algebraMap ℚ N q * gN ^ 2 := by
    apply Subtype.ext
    rw [hz, ← gN_sq]
    simp
  have mem : z ∈ ℚ⟮gN ^ 2⟯ := (Quadratic.mem_iff ns2 (hs' h2) z).2 ⟨p, q, hz'⟩
  have h : ρ z = algebraMap ℚ N p - algebraMap ℚ N q * gN ^ 2 :=
    (hρ ⟨z, mem⟩).trans (hτ ⟨z, mem⟩ p q hz')
  change ((ρ z : N) : ℂ) = _
  rw [h, ← gN_sq]
  simp

/-- `fld.embeddings.false-extend.witness`. The fields, the refutation, and the place where the
argument breaks. -/
theorem witness :
    -- The fields
    (g ^ 4 = 2 ∧ 0 < g ∧ (s : ℝ) = √2 ∧ FiniteDimensional ℚ L) ∧
    (∃ τ : M ≃ₐ[ℚ] M,
      (∀ (z : M) (p q : ℚ), ((z : L) : ℝ) = p + q * √2 → ((τ z : L) : ℝ) = p - q * √2) ∧
      -- No extension
      ¬ ∃ σ : L ≃ₐ[ℚ] L, ∀ z : M, σ z = τ z) ∧
    -- The claim is refuted
    (¬ ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
      (F : IntermediateField K E) (τ : F ≃ₐ[K] F), ∃ σ : E ≃ₐ[K] E, ∀ z : F, σ z = τ z) ∧
    -- Where the argument breaks
    (minpoly M (⟨g, mem_adjoin_simple_self ℚ g⟩ : L) =
        X ^ 2 - C (⟨s, mem_adjoin_simple_self ℚ s⟩ : M) ∧
      (∀ b : L, (b : ℝ) ^ 2 + √2 ≠ 0) ∧
      (∃ b ∈ N, b ^ 2 + ((√2 : ℝ) : ℂ) = 0) ∧
      ∃ ρ : N ≃ₐ[ℚ] N, ∀ (z : N) (p q : ℚ),
        (z : ℂ) = p + q * (√2 : ℝ) → (ρ z : ℂ) = p - q * (√2 : ℝ)) := by
  have fin : FiniteDimensional ℚ L := finite_field (generates_minpoly g_alg)
  obtain ⟨τ, hτ⟩ := flip s_sq
  have hτ' : (τ (OneRoot.gen ℚ s) : L) = -s := by
    rw [hτ _ 0 1 (by simp)]
    simp
  have none : ¬ ∃ σ : L ≃ₐ[ℚ] L, ∀ z : M, σ z = τ z := fun ⟨σ, h⟩ => no_extension hτ' σ h
  refine ⟨⟨g_four, Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num)), s_eq, fin⟩,
    ⟨τ, fun z p q hz => ?_, none⟩, fun h => none (h ℚ L M τ),
    (OneRoot.square (not_square s_sq) rfl).2.1, fun b hb => no_root b (Subtype.ext ?_), ?_,
    N_extends⟩
  · have := hτ z p q (Subtype.ext (by rw [hz, ← s_eq]; simp))
    rw [this, ← s_eq]
    simp
  · change (b : ℝ) ^ 2 = -(s : ℝ)
    rw [s_eq]
    linear_combination hb
  · refine ⟨((iN * gN : N) : ℂ), (iN * gN).2, ?_⟩
    rw [← gN_sq, ← IntermediateField.coe_pow, mul_pow, iN_sq]
    simp

end Arche.Lessons.First.W7Embeddings.FalseExtend

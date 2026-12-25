import Arche.Lessons.First.W7Symmetry.BaseChange
import Arche.Lessons.First.W7Extensions.SamePolynomial
import Arche.Lessons.First.W7Embeddings.FalseCount

/-!
# Three fields after a change of base

Certifies `fld.symmetry.eg-three-products`: `ℂ/ℝ`, `ℚ(∛2)/ℚ` and `𝔽_p(t)(b)/𝔽_p(t)` with `b^p = t`.
-/

namespace Arche.Lessons.First.W7Symmetry.ThreeProducts

open Polynomial IntermediateField TensorProduct Module
open W7Extensions.OneElement W7Extensions.MinimalPolynomial

/-! ### Equal factors -/

section Equal

theorem irred_I : Irreducible (X ^ 2 + 1 : ℝ[X]) := by
  have hm : (X ^ 2 + 1 : ℝ[X]).Monic := by monicity!
  have hd : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have h : r ^ 2 + 1 = 0 := by simpa using isRoot_of_mem_roots hr
  nlinarith [sq_nonneg r]

theorem minpoly_I : minpoly ℝ Complex.I = X ^ 2 + 1 := by
  have h := minimal_polynomial Complex.I (X ^ 2 + 1 : ℝ[X]) (by monicity!) (by simp)
  exact (h.2.2 ((h.1.out 1 3).2 irred_I)).symm

theorem top_I : ℝ⟮Complex.I⟯ = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  rw [← Complex.re_add_im z]
  exact add_mem (IntermediateField.algebraMap_mem _ z.re)
    (mul_mem (IntermediateField.algebraMap_mem _ z.im) (mem_adjoin_simple_self ℝ _))

theorem factor_I : (X ^ 2 + 1 : ℂ[X]) = (X - C Complex.I) * (X + C Complex.I) := by
  have h : (C Complex.I) ^ 2 = (-1 : ℂ[X]) := by rw [← C_pow, Complex.I_sq]; simp
  linear_combination h

/-- `ℂ ⊗ ℂ ≅ ℂ × ℂ` with `1 ⊗ i ↦ (i, -i)`. -/
theorem equal_iso : ∃ ψ : ℂ ⊗[ℝ] ℂ ≃ₐ[ℂ] ℂ × ℂ,
    ψ (1 ⊗ₜ Complex.I) = (Complex.I, -Complex.I) := by
  have hne : (X - C Complex.I : ℂ[X]) ≠ X - C (-Complex.I) := fun h => by
    have := congrArg Complex.im (C_injective (sub_right_injective h))
    norm_num at this
  obtain ⟨ψ, hψ⟩ := BaseChange.two_factors (E := ℂ)
    ⟨X ^ 2 + 1, irred_I.ne_zero, by simp⟩ top_I (monic_X_sub_C _) (monic_X_sub_C _)
    (irreducible_X_sub_C _) (irreducible_X_sub_C _) hne (by
      rw [BaseChange.up, minpoly_I, C_neg, sub_neg_eq_add, ← factor_I]
      simp)
  refine ⟨ψ.trans (AlgEquiv.prodCongr (quotientSpanXSubCAlgEquiv _)
    (quotientSpanXSubCAlgEquiv _)), ?_⟩
  change (quotientSpanXSubCAlgEquiv Complex.I (ψ (1 ⊗ₜ Complex.I)).1,
    quotientSpanXSubCAlgEquiv (-Complex.I) (ψ (1 ⊗ₜ Complex.I)).2) = _
  rw [hψ]
  exact Prod.ext (eval_X (x := Complex.I)) (eval_X (x := -Complex.I))

/-- The element `e = ½ (1 ⊗ 1 - i ⊗ i)`. -/
noncomputable def e : ℂ ⊗[ℝ] ℂ :=
  (1 / 2 : ℂ) • ((1 : ℂ) ⊗ₜ (1 : ℂ) - Complex.I ⊗ₜ Complex.I)

theorem e_image (ψ : ℂ ⊗[ℝ] ℂ ≃ₐ[ℂ] ℂ × ℂ)
    (hψ : ψ (1 ⊗ₜ Complex.I) = (Complex.I, -Complex.I)) : ψ e = (1, 0) := by
  have h : (Complex.I ⊗ₜ Complex.I : ℂ ⊗[ℝ] ℂ) = Complex.I • (1 ⊗ₜ Complex.I) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  rw [e, h, map_smul, map_sub, map_smul, hψ, ← Algebra.TensorProduct.one_def, map_one]
  ext <;> norm_num

theorem equal : (X ^ 2 + 1 : ℂ[X]) = (X - C Complex.I) * (X + C Complex.I) ∧
    (∃ ψ : ℂ ⊗[ℝ] ℂ ≃ₐ[ℂ] ℂ × ℂ,
      ψ (1 ⊗ₜ Complex.I) = (Complex.I, -Complex.I) ∧ ψ e = (1, 0)) ∧
    e ^ 2 = e ∧ e * (1 - e) = 0 ∧ e ≠ 0 ∧ e ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := equal_iso
  have he := e_image ψ hψ
  have h2 : e ^ 2 = e := ψ.injective (by rw [map_pow, he]; ext <;> simp)
  refine ⟨factor_I, ⟨ψ, hψ, he⟩, h2, by linear_combination -h2, fun h => ?_, fun h => ?_⟩
  · rw [h, map_zero] at he
    exact zero_ne_one (congrArg Prod.fst he)
  · rw [h, map_one] at he
    exact one_ne_zero (congrArg Prod.snd he)

end Equal

/-! ### Unequal factors -/

section Unequal

open W7Extensions.SamePolynomial (a ω a_cube ω_primitive a_ne_zero real_of_mem)

/-- The field `L = ℚ(∛2)`, inside `ℂ`. -/
noncomputable abbrev L : IntermediateField ℚ ℂ := ℚ⟮a⟯

/-- The element `c = ∛2` of `L`. -/
noncomputable def c : L := AdjoinSimple.gen ℚ a

theorem c_coe : (c : ℂ) = a := rfl

theorem c_cube : c ^ 3 = 2 := Subtype.ext a_cube

theorem c_ne : c ≠ 0 := fun h => a_ne_zero (congrArg Subtype.val h)

theorem minpoly_c : minpoly ℚ c = X ^ 3 - C 2 :=
  (minpoly_gen ℚ a).trans (W7Extensions.SamePolynomial.minpoly_eq a_cube).symm

/-- The second factor `X² + cX + c²`. -/
noncomputable def q : L[X] := X ^ 2 + C c * X + C (c ^ 2)

theorem q_monic : q.Monic := by unfold q; monicity!

theorem q_degree : q.natDegree = 2 := by unfold q; compute_degree!

theorem factor_c : (X ^ 3 - C 2 : L[X]) = (X - C c) * q := by
  have h : (C c) ^ 3 = (C 2 : L[X]) := by rw [← C_pow, c_cube]
  rw [q, C_pow]
  linear_combination h

/-- The second factor has no root in `L`, because `L` is real and the discriminant is negative. -/
theorem q_irred : Irreducible q := by
  rw [q_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [q_degree])
    (by rw [q_degree]; norm_num), Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have h : r ^ 2 + c * r + c ^ 2 = 0 := by simpa [q] using isRoot_of_mem_roots hr
  obtain ⟨x, hx⟩ := real_of_mem r.2
  obtain ⟨y, hy⟩ := real_of_mem c.2
  have h' : (r : ℂ) ^ 2 + c * r + (c : ℂ) ^ 2 = 0 := congrArg Subtype.val h
  rw [← hx, ← hy] at h'
  have h'' : x ^ 2 + y * x + y ^ 2 = 0 := by exact_mod_cast h'
  have hy0 : y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
  apply c_ne
  apply Subtype.ext
  rw [← hy, hy0]
  rfl

theorem c_iso : ∃ ψ : L ⊗[ℚ] L ≃ₐ[L] L × (L[X] ⧸ Ideal.span {q}),
    ψ (1 ⊗ₜ c) = (c, Ideal.Quotient.mk _ X) := by
  have hne : X - C c ≠ q := fun h => by
    have := congrArg natDegree h
    rw [q_degree, natDegree_X_sub_C] at this
    omega
  obtain ⟨ψ, hψ⟩ := BaseChange.two_factors (E := L) (a := c)
    ⟨X ^ 3 - C 2, W7Extensions.SamePolynomial.monic.ne_zero, by simp [c_cube]⟩
    (BaseChange.gen_top ℚ a) (monic_X_sub_C _) q_monic (irreducible_X_sub_C _) q_irred hne (by
      rw [BaseChange.up, minpoly_c, ← factor_c]
      simp)
  refine ⟨ψ.trans (AlgEquiv.prodCongr (quotientSpanXSubCAlgEquiv _) AlgEquiv.refl), ?_⟩
  change (quotientSpanXSubCAlgEquiv c (ψ (1 ⊗ₜ c)).1, (ψ (1 ⊗ₜ c)).2) = _
  rw [hψ]
  exact Prod.ext (eval_X (x := c)) rfl

/-- `ω c` is a root of the second factor. -/
theorem q_root : aeval (ω * a) q = 0 := by
  have h : ω ^ 2 + ω + 1 = 0 := by
    have := ω_primitive.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    linear_combination this
  have hc : algebraMap L ℂ c = a := rfl
  simp only [q, map_add, map_mul, map_pow, aeval_X, aeval_C, hc]
  linear_combination a ^ 2 * h

theorem q_minpoly : q = minpoly L (ω * a) := by
  have h := minimal_polynomial (ω * a) q q_monic q_root
  exact h.2.2 ((h.1.out 1 3).2 q_irred)

theorem q_generates : Generates (ω * a) q :=
  q_minpoly ▸ generates_minpoly ⟨q, q_monic.ne_zero, q_root⟩

theorem same_field : L⟮ω * a⟯ = L⟮ω⟯ := by
  have ha : ∀ M : IntermediateField L ℂ, a ∈ M := fun M => M.algebraMap_mem c
  refine le_antisymm (adjoin_simple_le_iff.2 (mul_mem (mem_adjoin_simple_self L ω) (ha _)))
    (adjoin_simple_le_iff.2 ?_)
  have h : ω * a / a ∈ L⟮ω * a⟯ := div_mem (mem_adjoin_simple_self L _) (ha _)
  rwa [mul_div_cancel_right₀ ω a_ne_zero] at h

/-- `L[X]/(X² + cX + c²) ≅ L(ω)`, where the class of `X` goes to `ω c`. -/
theorem q_iso : ∃ χ : (L[X] ⧸ Ideal.span {q}) ≃ₐ[L] L⟮ω⟯,
    (χ (Ideal.Quotient.mk _ X) : ℂ) = ω * a := by
  let e1 : ring L (ω * a) ≃ₐ[L] L⟮ω * a⟯ := Subalgebra.equivOfEq _ _ (ring_eq_field q_generates)
  refine ⟨((quotientEquiv q_generates).trans e1).trans (equivOfEq same_field), ?_⟩
  change (quotientEquiv q_generates (Ideal.Quotient.mk _ X) : ℂ) = _
  rw [quotientEquiv_mk, aeval_X]

/-- `L(ω) = ℚ(c, ω)`. -/
theorem two_generators : L⟮ω⟯.restrictScalars ℚ = ℚ⟮a, ω⟯ := adjoin_simple_adjoin_simple ℚ a ω

theorem q_finrank : finrank L L⟮ω⟯ = 2 := by
  rw [← same_field, degree_eq q_generates, q_degree]

/-- `L` has only one automorphism: `c` goes to a real cube root of `2`. -/
theorem one_automorphism (σ : L ≃ₐ[ℚ] L) : σ = AlgEquiv.refl := by
  have hσ : σ c = c := by
    have h3 : (σ c) ^ 3 = c ^ 3 := by rw [← map_pow, c_cube, map_ofNat]
    obtain ⟨x, hx⟩ := real_of_mem (σ c).2
    obtain ⟨y, hy⟩ := real_of_mem c.2
    have h' : ((σ c : L) : ℂ) ^ 3 = (c : ℂ) ^ 3 := congrArg Subtype.val h3
    rw [← hx, ← hy] at h'
    have h'' : x ^ 3 = y ^ 3 := by exact_mod_cast h'
    have hxy : x = y := (Odd.strictMono_pow (by decide : Odd 3)).injective h''
    exact Subtype.ext (by rw [← hx, ← hy, hxy])
  have hall : (σ : L →ₐ[ℚ] L) = AlgHom.id ℚ L := by
    refine adjoin_algHom_ext ℚ fun x hx => ?_
    obtain rfl : x = a := hx
    exact hσ
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hall x

theorem unequal :
    (c : ℂ) = (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) ∧ ω = Complex.exp (2 * Real.pi * Complex.I / 3) ∧
    q = X ^ 2 + C c * X + C (c ^ 2) ∧ (X ^ 3 - C 2 : L[X]) = (X - C c) * q ∧
    Irreducible q ∧
    (∃ ψ : L ⊗[ℚ] L ≃ₐ[L] L × (L[X] ⧸ Ideal.span {q}),
      ψ (1 ⊗ₜ c) = (c, Ideal.Quotient.mk _ X)) ∧
    (∃ χ : (L[X] ⧸ Ideal.span {q}) ≃ₐ[L] L⟮ω⟯,
      (χ (Ideal.Quotient.mk _ X) : ℂ) = ω * c) ∧
    (∃ ψ : L ⊗[ℚ] L ≃ₐ[L] L × L⟮ω⟯, (ψ (1 ⊗ₜ c)).1 = c ∧ ((ψ (1 ⊗ₜ c)).2 : ℂ) = ω * c) ∧
    L⟮ω⟯.restrictScalars ℚ = ℚ⟮(c : ℂ), ω⟯ ∧
    finrank L L⟮ω⟯ = 2 ∧ IsEmpty (L⟮ω⟯ ≃ₐ[L] L) ∧ ∀ σ : L ≃ₐ[ℚ] L, σ = AlgEquiv.refl := by
  refine ⟨rfl, rfl, rfl, factor_c, q_irred, c_iso, q_iso, ?_, two_generators, q_finrank, ⟨fun f => ?_⟩,
    one_automorphism⟩
  · obtain ⟨ψ, hψ⟩ := c_iso
    obtain ⟨χ, hχ⟩ := q_iso
    refine ⟨ψ.trans (AlgEquiv.prodCongr AlgEquiv.refl χ), ?_, ?_⟩
    · exact congrArg Prod.fst hψ
    · change (χ (ψ (1 ⊗ₜ c)).2 : ℂ) = _
      rw [hψ]
      exact hχ
  · have := f.toLinearEquiv.finrank_eq
    rw [q_finrank, finrank_self] at this
    omega

end Unequal

/-! ### A power that is zero -/

section Power

open W7Embeddings.FalseCount (Base factor algebraic exists_root)

variable {p : ℕ} [hp : Fact p.Prime] {M : Type*} [Field M] [Algebra (Base p) M] {b : M}
  (hb : b ^ p = algebraMap (Base p) M RatFunc.X) (htop : (Base p)⟮b⟯ = ⊤)
include hb

include htop in
theorem power_iso : ∃ ψ : M ⊗[Base p] M ≃ₐ[M] M[X] ⧸ Ideal.span {(X - C b) ^ p},
    ψ (1 ⊗ₜ b) = Ideal.Quotient.mk _ X := by
  have h := (BaseChange.base_change (E := M) b (algebraic hb) htop).2.1
  rwa [W7Embeddings.FalseCount.minpoly_eq hb] at h

include htop in
/-- `z` corresponds to the class of `X - b`, which `(X - b)^p` does not divide. -/
theorem z_ne : (1 ⊗ₜ b - b ⊗ₜ 1 : M ⊗[Base p] M) ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := power_iso hb htop
  intro h
  have h1 : ψ (b ⊗ₜ 1) = Ideal.Quotient.mk _ (C b) := ψ.commutes b
  have h2 := congrArg ψ h
  rw [map_sub, hψ, h1, map_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_dvd] at h2
  have h3 := natDegree_le_of_dvd h2 (X_sub_C_ne_zero b)
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at h3
  exact absurd hp.out.two_le (by omega)

/-- `z^p = 1 ⊗ t - t ⊗ 1 = 0`, because `t` lies in `K`. -/
theorem z_pow : (1 ⊗ₜ b - b ⊗ₜ 1 : M ⊗[Base p] M) ^ p =
      1 ⊗ₜ algebraMap (Base p) M RatFunc.X - algebraMap (Base p) M RatFunc.X ⊗ₜ 1 ∧
    (1 ⊗ₜ b - b ⊗ₜ 1 : M ⊗[Base p] M) ^ p = 0 := by
  have : CharP (M ⊗[Base p] M) p :=
    charP_of_injective_algebraMap (algebraMap (Base p) (M ⊗[Base p] M)).injective p
  have h : (1 ⊗ₜ b - b ⊗ₜ 1 : M ⊗[Base p] M) ^ p =
      1 ⊗ₜ algebraMap (Base p) M RatFunc.X - algebraMap (Base p) M RatFunc.X ⊗ₜ 1 := by
    rw [sub_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, hb]
  refine ⟨h, h.trans ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, smul_tmul, sub_self]

end Power

open W7Embeddings.FalseCount (Base factor exists_root) in
open W7Extensions.SamePolynomial (ω) in
/-- `fld.symmetry.eg-three-products`. The three examples: `ℂ/ℝ` with the idempotent `e`; the field
`L = ℚ(∛2)`, with the factors `L` and `L(ω) = ℚ(∛2, ω)`; and, for every prime `p`, every extension
`M = K(b)` of `K = 𝔽_p(t)` with `b^p = t`, with the nilpotent element `1 ⊗ b - b ⊗ 1`. Such an
extension exists. -/
theorem three_products :
    ((X ^ 2 + 1 : ℂ[X]) = (X - C Complex.I) * (X + C Complex.I) ∧
      (∃ ψ : ℂ ⊗[ℝ] ℂ ≃ₐ[ℂ] ℂ × ℂ, ψ (1 ⊗ₜ Complex.I) = (Complex.I, -Complex.I) ∧ ψ e = (1, 0)) ∧
      e ^ 2 = e ∧ e * (1 - e) = 0 ∧ e ≠ 0 ∧ e ≠ 1) ∧
    ((c : ℂ) = (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) ∧
      ω = Complex.exp (2 * Real.pi * Complex.I / 3) ∧
      q = X ^ 2 + C c * X + C (c ^ 2) ∧ (X ^ 3 - C 2 : L[X]) = (X - C c) * q ∧
      Irreducible q ∧
      (∃ ψ : L ⊗[ℚ] L ≃ₐ[L] L × (L[X] ⧸ Ideal.span {q}),
        ψ (1 ⊗ₜ c) = (c, Ideal.Quotient.mk _ X)) ∧
      (∃ χ : (L[X] ⧸ Ideal.span {q}) ≃ₐ[L]
          L⟮ω⟯,
        (χ (Ideal.Quotient.mk _ X) : ℂ) = ω * c) ∧
      (∃ ψ : L ⊗[ℚ] L ≃ₐ[L] L × L⟮ω⟯, (ψ (1 ⊗ₜ c)).1 = c ∧
        ((ψ (1 ⊗ₜ c)).2 : ℂ) = ω * c) ∧
      L⟮ω⟯.restrictScalars ℚ =
        ℚ⟮(c : ℂ), ω⟯ ∧
      finrank L L⟮ω⟯ = 2 ∧
      IsEmpty (L⟮ω⟯ ≃ₐ[L] L) ∧
      ∀ σ : L ≃ₐ[ℚ] L, σ = AlgEquiv.refl) ∧
    (∀ (p : ℕ) [Fact p.Prime] (M : Type*) [Field M] [Algebra (Base p) M] (b : M),
      b ^ p = algebraMap (Base p) M RatFunc.X → (Base p)⟮b⟯ = ⊤ →
      (X ^ p - C RatFunc.X : (Base p)[X]).map (algebraMap (Base p) M) = (X - C b) ^ p ∧
      (∃ ψ : M ⊗[Base p] M ≃ₐ[M] M[X] ⧸ Ideal.span {(X - C b) ^ p},
        ψ (1 ⊗ₜ b) = Ideal.Quotient.mk _ X) ∧
      (1 ⊗ₜ b - b ⊗ₜ 1 : M ⊗[Base p] M) ≠ 0 ∧
      (1 ⊗ₜ b - b ⊗ₜ 1 : M ⊗[Base p] M) ^ p =
        1 ⊗ₜ algebraMap (Base p) M RatFunc.X - algebraMap (Base p) M RatFunc.X ⊗ₜ 1 ∧
      (1 ⊗ₜ b - b ⊗ₜ 1 : M ⊗[Base p] M) ^ p = 0) ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ (M : Type) (_ : Field M) (_ : Algebra (Base p) M) (b : M),
      b ^ p = algebraMap (Base p) M RatFunc.X ∧ (Base p)⟮b⟯ = ⊤ := by
  refine ⟨equal, unequal, fun p _ M _ _ b hb htop => ⟨factor hb, power_iso hb htop, z_ne hb htop,
    (z_pow hb).1, (z_pow hb).2⟩, fun p _ => ?_⟩
  obtain ⟨Ω, _, _, b, hb⟩ := exists_root p
  exact ⟨(Base p)⟮b⟯, inferInstance, inferInstance, AdjoinSimple.gen (Base p) b,
    Subtype.ext hb, BaseChange.gen_top (Base p) b⟩

end Arche.Lessons.First.W7Symmetry.ThreeProducts

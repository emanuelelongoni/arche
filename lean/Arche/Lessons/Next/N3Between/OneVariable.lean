import Arche.Lessons.Next.N3Between.ClosedSteps
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-!
# Rational functions, and one step that is as good as all

`L = k(x)` is `RatFunc k` with the variable `X`, and `G` is the group `Aut k` of all automorphisms of
`L` over `k`. For fields between `k` and `L` the two stars are `fixedField` and `fixingSubgroup`.
-/

namespace Arche.Lessons.Next.N3Between.OneVariable

open IntermediateField ClosedSteps
open RatFunc (X C)

/-- The group of all automorphisms of `k(x)` over `k`. -/
abbrev Aut (k : Type*) [Field k] := RatFunc k ≃ₐ[k] RatFunc k

variable {k : Type*} [Field k]

/-! ### The two stars -/

theorem fixedField_toSubfield (H : Subgroup (Aut k)) : (fixedField H).toSubfield = fix H := by
  ext x
  exact ⟨fun h σ hσ => h ⟨σ, hσ⟩, fun h σ => h σ.1 σ.2⟩

theorem fixingSubgroup_eq (F : IntermediateField k (RatFunc k)) :
    F.fixingSubgroup = stab (Aut k) F.toSubfield := by
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact Iff.rfl

/-- `fld.between.closed-steps` for a finite subgroup. -/
theorem finite_closed (H : Subgroup (Aut k)) [Finite H] :
    (fixedField H).fixingSubgroup = H ∧ Module.finrank (fixedField H) (RatFunc k) = Nat.card H := by
  have h := ClosedSteps.finite_closed (L := RatFunc k) H
  rw [fixingSubgroup_eq, fixedField_toSubfield, ← IntermediateField.relfinrank_top_right]
  refine ⟨h.1, ?_⟩
  rw [← h.2, ← fixedField_toSubfield]
  rfl

theorem fixed_of_closure (F : IntermediateField k (RatFunc k)) : F ≤ fixedField F.fixingSubgroup :=
  (le_fixedField_iff_le_fixingSubgroup _ _).2 le_rfl

/-- The comparison of degrees. -/
theorem eq_fixedField {F : IntermediateField k (RatFunc k)} {H : Subgroup (Aut k)} [Finite H]
    (h : F ≤ fixedField H) [FiniteDimensional F (RatFunc k)]
    (hd : Module.finrank F (RatFunc k) ≤ Nat.card H) : F = fixedField H :=
  eq_of_le_of_finrank_le' h (hd.trans_eq (finite_closed H).2.symm)

/-! ### Substitutions -/

/-- An automorphism is known from the image of the variable. -/
theorem aut_ext {σ τ : Aut k} (h : σ X = τ X) : σ = τ := by
  have hp : ∀ (ρ : Aut k) (p : Polynomial k),
      ρ (algebraMap (Polynomial k) (RatFunc k) p) = Polynomial.aeval (ρ X) p := fun ρ p => by
    rw [← RatFunc.aeval_X_left_eq_algebraMap]
    exact (Polynomial.aeval_algHom_apply ρ.toAlgHom X p).symm
  ext z
  rw [← RatFunc.num_div_denom z, map_div₀, map_div₀, hp, hp, hp, hp, h]

/-- The substitution `x ↦ a x + b` with `a ≠ 0`. -/
theorem exists_subst (a b : k) (ha : a ≠ 0) : ∃ σ : Aut k, σ X = C a * X + C b := by
  let := invertibleOfNonzero ha
  refine ⟨IsFractionRing.fieldEquivOfAlgEquiv k (RatFunc k) (RatFunc k)
    (Polynomial.algEquivCMulXAddC a b), ?_⟩
  rw [← RatFunc.algebraMap_X, IsFractionRing.fieldEquivOfAlgEquiv_algebraMap]
  simp

theorem fix_C (σ : Aut k) (c : k) : σ (C c) = C c := σ.commutes c

/-- An automorphism is in the group of `k(f)` exactly if it fixes `f`. -/
theorem mem_fixing {f : RatFunc k} {σ : Aut k} : σ ∈ k⟮f⟯.fixingSubgroup ↔ σ f = f := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => h f (mem_adjoin_simple_self k f), fun h x hx => ?_⟩
  induction hx using adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, h]
  | algebraMap c => exact σ.commutes c
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-- If `σ` fixes `f`, then `k(f)` is in the fixed field of the group that `σ` generates. -/
theorem adjoin_le_fixed {f : RatFunc k} {σ : Aut k} (h : σ f = f) :
    k⟮f⟯ ≤ fixedField (Subgroup.zpowers σ) :=
  (le_fixedField_iff_le_fixingSubgroup _ _).2 (Subgroup.zpowers_le.2 (mem_fixing.2 h))

/-- If `x` is a root of a polynomial over `k(f)` that is not zero, then the degree of `k(x)` over
`k(f)` is at most the degree of the polynomial. -/
theorem degree_le {f : RatFunc k} {g : Polynomial k⟮f⟯} (hg : g ≠ 0)
    (h : Polynomial.aeval (X : RatFunc k) g = 0) :
    FiniteDimensional k⟮f⟯ (RatFunc k) ∧ Module.finrank k⟮f⟯ (RatFunc k) ≤ g.natDegree := by
  have hi : IsIntegral k⟮f⟯ (X : RatFunc k) := isAlgebraic_iff_isIntegral.1 ⟨g, hg, h⟩
  have ht := RatFunc.IntermediateField.adjoin_X k⟮f⟯
  have hfin := adjoin.finiteDimensional hi
  have hd := adjoin.finrank hi
  rw [ht] at hfin hd
  refine ⟨Module.Finite.equiv (topEquiv (F := k⟮f⟯) (E := RatFunc k)).toLinearEquiv, ?_⟩
  rw [← finrank_top', hd]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h) hg

/-! ### A function that is not constant is fixed by finitely many -/

theorem mem_constants {f : RatFunc k} :
    f ∈ (⊥ : IntermediateField k (RatFunc k)) ↔ ∃ c, f = C c := by
  rw [mem_bot]
  exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩

/-- The variable is a root of `P(T) - f Q(T)`, which is not zero, because otherwise `f` would be a
quotient of two coefficients. -/
theorem finite_degree {f : RatFunc k} (hf : ¬∃ c, f = C c) :
    FiniteDimensional k⟮f⟯ (RatFunc k) := by
  let g : Polynomial k⟮f⟯ := f.num.map (algebraMap k k⟮f⟯) -
    Polynomial.C (AdjoinSimple.gen k f) * f.denom.map (algebraMap k k⟮f⟯)
  have hQ : algebraMap (Polynomial k) (RatFunc k) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero f.denom_ne_zero
  refine (degree_le (g := g) (fun h0 => hf ?_) ?_).1
  · set i := f.denom.natDegree
    have hq : f.denom.coeff i ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 f.denom_ne_zero
    have h1 := congrArg (algebraMap k⟮f⟯ (RatFunc k)) (congrArg (fun p => p.coeff i) h0)
    simp only [g, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_mul, map_sub,
      map_mul, Polynomial.coeff_zero, map_zero, AdjoinSimple.algebraMap_gen] at h1
    have h2 : C (f.num.coeff i) = f * C (f.denom.coeff i) := sub_eq_zero.1 h1
    exact ⟨f.num.coeff i / f.denom.coeff i, by
      rw [map_div₀, h2, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hq)]⟩
  · simp only [g, map_sub, map_mul, Polynomial.aeval_map_algebraMap, Polynomial.aeval_C,
      AdjoinSimple.algebraMap_gen, RatFunc.aeval_X_left_eq_algebraMap]
    nth_rw 2 [← RatFunc.num_div_denom f]
    rw [div_mul_cancel₀ _ hQ, sub_self]

/-- Only finitely many automorphisms fix `f`: they are embeddings of `L` in `L` over `k(f)`. -/
theorem finitely_many {f : RatFunc k} (hf : ¬∃ c, f = C c) : Finite k⟮f⟯.fixingSubgroup := by
  have := finite_degree hf
  exact Finite.of_equiv _ (fixingSubgroupEquiv k⟮f⟯).symm.toEquiv

/-! ### Closed subgroups and closed fields -/

/-- An infinite subgroup fixes only the constants. -/
theorem infinite_fixes {H : Subgroup (Aut k)} (hH : Infinite H) : fixedField H = ⊥ := by
  refine bot_unique fun f hf => mem_constants.2 ?_
  by_contra hc
  have := finitely_many hc
  have hle : H ≤ k⟮f⟯.fixingSubgroup :=
    (le_fixedField_iff_le_fixingSubgroup _ _).1 (adjoin_simple_le_iff.2 hf)
  exact hH.not_finite (Finite.of_injective _ (Subgroup.inclusion_injective hle))

theorem infinite_closure {H : Subgroup (Aut k)} (hH : Infinite H) :
    (fixedField H).fixingSubgroup = ⊤ := by rw [infinite_fixes hH, fixingSubgroup_bot]

theorem infinite_aut [Infinite k] : Infinite (Aut k) := by
  choose s hs using fun a : k => exists_subst 1 a one_ne_zero
  refine Infinite.of_injective s fun a b h => ?_
  have := hs a
  rw [h, hs b] at this
  exact (RatFunc.C_injective (add_left_cancel this)).symm

theorem closed_group_iff [Infinite k] (H : Subgroup (Aut k)) :
    (fixedField H).fixingSubgroup = H ↔ Finite H ∨ H = ⊤ := by
  constructor
  · intro h
    rcases finite_or_infinite H with hf | hi
    · exact Or.inl hf
    · exact Or.inr (h.symm.trans (infinite_closure hi))
  · rintro (hf | rfl)
    · exact (finite_closed H).1
    · have := infinite_aut (k := k)
      exact infinite_closure (Infinite.of_injective _ Subgroup.topEquiv.symm.injective)

theorem fixed_top [Infinite k] : fixedField (⊤ : Subgroup (Aut k)) = ⊥ := by
  have := infinite_aut (k := k)
  exact infinite_fixes (Infinite.of_injective _ Subgroup.topEquiv.symm.injective)

theorem closed_field_iff [Infinite k] (F : IntermediateField k (RatFunc k)) :
    fixedField F.fixingSubgroup = F ↔ F = ⊥ ∨ ∃ H : Subgroup (Aut k), Finite H ∧ F = fixedField H := by
  constructor
  · intro h
    rcases finite_or_infinite F.fixingSubgroup with hf | hi
    · exact Or.inr ⟨_, hf, h.symm⟩
    · exact Or.inl (h.symm.trans (infinite_fixes hi))
  · rintro (rfl | ⟨H, hf, rfl⟩)
    · rw [fixingSubgroup_bot, fixed_top]
    · rw [(finite_closed H).1]

/-! ### Over the rational numbers

`ℚ(x)` is an algebra over `ℚ` in two ways that Lean does not see at once to be equal. The general
one, for a field of characteristic `0`, is switched off here. -/

attribute [-instance] DivisionRing.toRatAlgebra

/-- A solution of a quadratic equation in `ℚ(x)` gives, by putting a rational number for `x`, a
rational solution. -/
theorem rational_solution {b c : ℚ} {w : RatFunc ℚ} (h : w ^ 2 + C b * w + C c = 0) :
    ∃ r : ℚ, r ^ 2 + b * r + c = 0 := by
  set P := w.num
  set Q := w.denom
  have hQ : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q ≠ 0 :=
    RatFunc.algebraMap_ne_zero w.denom_ne_zero
  have hpoly : P ^ 2 + Polynomial.C b * P * Q + Polynomial.C c * Q ^ 2 = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [← RatFunc.num_div_denom w] at h
    change (algebraMap _ _ P / algebraMap _ _ Q) ^ 2 + C b * (algebraMap _ _ P / algebraMap _ _ Q)
      + C c = 0 at h
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_C, map_zero]
    field_simp at h
    linear_combination h
  obtain ⟨a, ha⟩ : ∃ a, Q.eval a ≠ 0 := by
    by_contra! hall
    exact w.denom_ne_zero (Polynomial.funext fun a => by rw [hall a, Polynomial.eval_zero])
  refine ⟨P.eval a / Q.eval a, ?_⟩
  have := congrArg (Polynomial.eval a) hpoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_zero] at this
  field_simp
  linear_combination this

theorem cube_root {w : RatFunc ℚ} (h : w ^ 3 = 1) : w = 1 := by
  by_contra hne
  have h2 : w ^ 2 + C 1 * w + C 1 = 0 := by
    rw [map_one]
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hne)
    linear_combination h
  obtain ⟨r, hr⟩ := rational_solution h2
  nlinarith [sq_nonneg (2 * r + 1)]

theorem X_ne_zero : (X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero

/-- The group of `ℚ(x³)` is trivial. -/
theorem cube_group : ℚ⟮(X : RatFunc ℚ) ^ 3⟯.fixingSubgroup = ⊥ := by
  refine bot_unique fun σ hσ => Subgroup.mem_bot.2 (aut_ext ?_)
  have h := mem_fixing.1 hσ
  rw [map_pow] at h
  have := cube_root (w := σ X / X) (by rw [div_pow, h, div_self (pow_ne_zero 3 X_ne_zero)])
  exact (div_eq_one_iff_eq X_ne_zero).1 this

theorem cube_ne_top : ℚ⟮(X : RatFunc ℚ) ^ 3⟯ ≠ ⊤ := by
  intro h
  have h1 := RatFunc.finrank_eq_max_natDegree ((X : RatFunc ℚ) ^ 3)
  rw [h, IntermediateField.finrank_top, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap] at h1
  simp at h1

/-- `x ↦ -x` has order `2`. -/
theorem order_neg {ν : Aut ℚ} (hν : ν X = -X) : Nat.card (Subgroup.zpowers ν) = 2 := by
  rw [Nat.card_zpowers]
  refine orderOf_eq_prime (aut_ext ?_) fun e => ?_
  · rw [pow_two, AlgEquiv.mul_apply, hν, map_neg, hν, neg_neg, AlgEquiv.one_apply]
  · rw [e, AlgEquiv.one_apply] at hν
    exact X_ne_zero (self_eq_neg.1 hν)

/-- `ℚ(x²)` is the fixed field of `x ↦ -x`. -/
theorem square_fixed {ν : Aut ℚ} (hν : ν X = -X) :
    ℚ⟮(X : RatFunc ℚ) ^ 2⟯ = fixedField (Subgroup.zpowers ν) := by
  let g : Polynomial ℚ⟮(X : RatFunc ℚ) ^ 2⟯ :=
    Polynomial.X ^ 2 - Polynomial.C (AdjoinSimple.gen ℚ ((X : RatFunc ℚ) ^ 2))
  have hc := order_neg hν
  have : Finite (Subgroup.zpowers ν) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  obtain ⟨h1, h2⟩ := degree_le (g := g) (Polynomial.X_pow_sub_C_ne_zero two_pos _) (by
    simp only [g, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      AdjoinSimple.algebraMap_gen, sub_self])
  rw [Polynomial.natDegree_X_pow_sub_C] at h2
  exact eq_fixedField (adjoin_le_fixed (by rw [map_pow, hν, neg_sq])) (h2.trans_eq hc.symm)

theorem shift_pow {τ : Aut k} (hτ : τ X = X + 1) (n : ℕ) : (τ ^ n) X = X + (n : RatFunc k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, hτ, map_natCast]; push_cast; ring

theorem shift_infinite {τ : Aut ℚ} (hτ : τ X = X + 1) : Infinite (Subgroup.zpowers τ) := by
  refine Infinite.of_injective (fun n : ℕ => (⟨τ ^ n, n, zpow_natCast τ n⟩ : Subgroup.zpowers τ))
    fun m n h => ?_
  have h : τ ^ m = τ ^ n := congrArg Subtype.val h
  have h := DFunLike.congr_fun h X
  simp only [shift_pow hτ] at h
  exact_mod_cast add_left_cancel h

/-- `fld.between.eg-one-variable`, for an infinite field `k`: the substitutions, the functions that
are not constant, the closed subgroups and the closed fields. -/
theorem one_variable (k : Type*) [Field k] [Infinite k] :
    ((∀ a : k, ∃ σ : Aut k, σ X = X + C a) ∧ Infinite (Aut k)) ∧
    (∀ f : RatFunc k, (¬∃ c, f = C c) →
      FiniteDimensional k⟮f⟯ (RatFunc k) ∧ Finite {σ : Aut k // σ f = f}) ∧
    (∀ H : Subgroup (Aut k), Infinite H →
      fixedField H = ⊥ ∧ (fixedField H).fixingSubgroup = ⊤) ∧
    (∀ H : Subgroup (Aut k), (fixedField H).fixingSubgroup = H ↔ Finite H ∨ H = ⊤) ∧
    fixedField (⊤ : Subgroup (Aut k)) = ⊥ ∧
    (∀ F : IntermediateField k (RatFunc k), fixedField F.fixingSubgroup = F ↔
      F = ⊥ ∨ ∃ H : Subgroup (Aut k), Finite H ∧ F = fixedField H) := by
  refine ⟨⟨fun a => ?_, infinite_aut⟩, fun f hf => ⟨finite_degree hf, ?_⟩,
    fun H hH => ⟨infinite_fixes hH, infinite_closure hH⟩, closed_group_iff, fixed_top,
    closed_field_iff⟩
  · simpa using exists_subst 1 a one_ne_zero
  · have := finitely_many hf
    exact Finite.of_injective (fun σ : {σ : Aut k // σ f = f} =>
      (⟨σ.1, mem_fixing.2 σ.2⟩ : k⟮f⟯.fixingSubgroup))
      fun σ τ h => Subtype.ext (congrArg (fun z : k⟮f⟯.fixingSubgroup => z.1) h)

/-- `fld.between.eg-one-variable`, all parts: the general part for every infinite field `k`, and the
examples over `ℚ`. The substitution `x ↦ x + 1` generates an infinite group and fixes only constants;
`ℚ(x²)` is the fixed field of `x ↦ -x` and closed; `ℚ(x³)` has the trivial group, its closure is
`ℚ(x)`, and it is not closed. -/
theorem eg_one_variable :
    (∀ (k : Type*) [Field k] [Infinite k],
      ((∀ a : k, ∃ σ : Aut k, σ X = X + C a) ∧ Infinite (Aut k)) ∧
      (∀ f : RatFunc k, (¬∃ c, f = C c) →
        FiniteDimensional k⟮f⟯ (RatFunc k) ∧ Finite {σ : Aut k // σ f = f}) ∧
      (∀ H : Subgroup (Aut k), Infinite H →
        fixedField H = ⊥ ∧ (fixedField H).fixingSubgroup = ⊤) ∧
      (∀ H : Subgroup (Aut k), (fixedField H).fixingSubgroup = H ↔ Finite H ∨ H = ⊤) ∧
      fixedField (⊤ : Subgroup (Aut k)) = ⊥ ∧
      (∀ F : IntermediateField k (RatFunc k), fixedField F.fixingSubgroup = F ↔
        F = ⊥ ∨ ∃ H : Subgroup (Aut k), Finite H ∧ F = fixedField H)) ∧
    (∃ τ : Aut ℚ, τ X = X + 1 ∧ Infinite (Subgroup.zpowers τ) ∧
      ∀ f : RatFunc ℚ, τ f = f → ∃ c, f = C c) ∧
    (∃ ν : Aut ℚ, ν X = -X ∧ ℚ⟮(X : RatFunc ℚ) ^ 2⟯ = fixedField (Subgroup.zpowers ν) ∧
      fixedField ℚ⟮(X : RatFunc ℚ) ^ 2⟯.fixingSubgroup = ℚ⟮(X : RatFunc ℚ) ^ 2⟯) ∧
    ((∀ w : RatFunc ℚ, w ^ 3 = 1 → w = 1) ∧ ℚ⟮(X : RatFunc ℚ) ^ 3⟯.fixingSubgroup = ⊥ ∧
      fixedField ℚ⟮(X : RatFunc ℚ) ^ 3⟯.fixingSubgroup = ⊤ ∧
      fixedField ℚ⟮(X : RatFunc ℚ) ^ 3⟯.fixingSubgroup ≠ ℚ⟮(X : RatFunc ℚ) ^ 3⟯) := by
  refine ⟨fun k _ _ => one_variable k, ?_, ?_, fun w => cube_root, cube_group, ?_, ?_⟩
  · obtain ⟨τ, hτ⟩ := exists_subst (1 : ℚ) 1 one_ne_zero
    have hτ : τ X = X + 1 := by simpa using hτ
    have hi := shift_infinite hτ
    refine ⟨τ, hτ, hi, fun f hf => mem_constants.1 ?_⟩
    rw [← infinite_fixes hi]
    exact adjoin_le_fixed hf (mem_adjoin_simple_self ℚ f)
  · obtain ⟨ν, hν⟩ := exists_subst (-1 : ℚ) 0 (by norm_num)
    have hν : ν X = -X := by simpa using hν
    refine ⟨ν, hν, square_fixed hν, ?_⟩
    have : Finite (Subgroup.zpowers ν) :=
      Nat.finite_of_card_ne_zero (by rw [order_neg hν]; norm_num)
    rw [square_fixed hν, (finite_closed _).1]
  · rw [cube_group, fixedField_bot]
  · rw [cube_group, fixedField_bot]
    exact cube_ne_top.symm

end Arche.Lessons.Next.N3Between.OneVariable

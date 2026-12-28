import Arche.Lessons.Next.N3Between.OneVariable
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

/-!
# Over and back: four closures

The closure of a group `H` of automorphisms of `k(x)` over `k` is `(fixedField H).fixingSubgroup`, and
the closure of a field `F` between `k` and `k(x)` is `fixedField F.fixingSubgroup`.
-/

namespace Arche.Lessons.Next.N3Between.Closures

open IntermediateField OneVariable
open RatFunc (X C)

attribute [-instance] DivisionRing.toRatAlgebra

/-! ### Step 1 -/

theorem double_pow {δ : Aut ℚ} (hδ : δ X = 2 * X) (n : ℕ) : (δ ^ n) X = 2 ^ n * X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, map_ofNat, hδ, pow_succ, mul_assoc]

/-- The substitutions `x ↦ 2ⁿ x` are all different. -/
theorem double_infinite {δ : Aut ℚ} (hδ : δ X = 2 * X) : Infinite (Subgroup.zpowers δ) := by
  refine Infinite.of_injective (fun n : ℕ => (⟨δ ^ n, n, zpow_natCast δ n⟩ : Subgroup.zpowers δ))
    fun m n h => ?_
  have h : δ ^ m = δ ^ n := congrArg Subtype.val h
  have h := DFunLike.congr_fun h X
  rw [double_pow hδ, double_pow hδ] at h
  have h := mul_right_cancel₀ X_ne_zero h
  have h : (2 : ℕ) ^ m = 2 ^ n := by exact_mod_cast h
  exact Nat.pow_right_injective le_rfl h

/-! ### Step 2 -/

theorem fourth_root {u : RatFunc ℚ} (h : u ^ 4 = 1) : u = 1 ∨ u = -1 := by
  by_contra hne
  have h1 : u ^ 2 ≠ 1 := fun e => hne (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [e, one_pow]))
  have h2 : u ^ 2 + C 0 * u + C 1 = 0 := by
    rw [map_zero, map_one, zero_mul, add_zero]
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 h1)
    linear_combination h
  obtain ⟨r, hr⟩ := rational_solution h2
  nlinarith [sq_nonneg r]

/-- The group of `ℚ(x⁴)` has the elements `x ↦ ± x`. -/
theorem fourth_group (σ : Aut ℚ) :
    σ ∈ ℚ⟮(X : RatFunc ℚ) ^ 4⟯.fixingSubgroup ↔ σ X = X ∨ σ X = -X := by
  rw [mem_fixing, map_pow]
  constructor
  · intro h
    have hu : σ X = σ X / X * X := (div_mul_cancel₀ _ X_ne_zero).symm
    rcases fourth_root (u := σ X / X) (by rw [div_pow, h, div_self (pow_ne_zero 4 X_ne_zero)])
      with h1 | h1
    · left; rw [hu, h1, one_mul]
    · right; rw [hu, h1, neg_one_mul]
  · rintro (h | h) <;> rw [h]
    ring

theorem fourth_group_eq {ν : Aut ℚ} (hν : ν X = -X) :
    ℚ⟮(X : RatFunc ℚ) ^ 4⟯.fixingSubgroup = Subgroup.zpowers ν := by
  apply le_antisymm
  · intro σ hσ
    rcases (fourth_group σ).1 hσ with h | h
    · rw [show σ = 1 from aut_ext h]
      exact one_mem _
    · rw [show σ = ν from aut_ext (h.trans hν.symm)]
      exact Subgroup.mem_zpowers ν
  · exact Subgroup.zpowers_le.2 ((fourth_group ν).2 (Or.inr hν))

theorem order_reflect {ρ : Aut ℚ} (hρ : ρ X = -1 - X) : Nat.card (Subgroup.zpowers ρ) = 2 := by
  rw [Nat.card_zpowers]
  refine orderOf_eq_prime (aut_ext ?_) fun e => ?_
  · rw [pow_two, AlgEquiv.mul_apply, hρ, map_sub, map_neg, map_one, hρ, AlgEquiv.one_apply]
    ring
  · -- otherwise `x = -1/2` would be a constant
    rw [e, AlgEquiv.one_apply] at hρ
    have h1 : (X : RatFunc ℚ) = C (-1 / 2) := by
      rw [map_div₀, map_neg, map_one, map_ofNat]
      linear_combination hρ / 2
    have h2 := congrArg RatFunc.num h1
    rw [RatFunc.num_X, RatFunc.num_C] at h2
    exact Polynomial.X_ne_C _ h2

/-- `ℚ(x² + x)` is the fixed field of `x ↦ -1 - x`, by the comparison of degrees. -/
theorem reflect_fixed {ρ : Aut ℚ} (hρ : ρ X = -1 - X) :
    ℚ⟮(X : RatFunc ℚ) ^ 2 + X⟯ = fixedField (Subgroup.zpowers ρ) := by
  let g : Polynomial ℚ⟮(X : RatFunc ℚ) ^ 2 + X⟯ :=
    Polynomial.X ^ 2 + (Polynomial.X - Polynomial.C (AdjoinSimple.gen ℚ ((X : RatFunc ℚ) ^ 2 + X)))
  have hc := order_reflect hρ
  have : Finite (Subgroup.zpowers ρ) := Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have hlt : (Polynomial.X - Polynomial.C (AdjoinSimple.gen ℚ ((X : RatFunc ℚ) ^ 2 + X))).degree
      < ((2 : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_X_sub_C]; norm_num
  have hd : g.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some (by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow])
  obtain ⟨h1, h2⟩ := degree_le (g := g) (by rintro h; simp [h] at hd) (by
    simp only [g, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      AdjoinSimple.algebraMap_gen]
    ring)
  rw [hd] at h2
  exact eq_fixedField (adjoin_le_fixed (by rw [map_add, map_pow, hρ]; ring)) (h2.trans_eq hc.symm)

/-! ### Step 3 -/

section Char
variable {p : ℕ} [Fact p.Prime]

/-- `x ↦ x + 1` generates a group with `p` elements. -/
theorem order_shift {τ : Aut (ZMod p)} (hτ : τ X = X + 1) : Nat.card (Subgroup.zpowers τ) = p := by
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  rw [Nat.card_zpowers]
  refine orderOf_eq_prime (aut_ext ?_) fun e => ?_
  · rw [shift_pow hτ, CharP.cast_eq_zero, add_zero, AlgEquiv.one_apply]
  · rw [e, AlgEquiv.one_apply] at hτ
    exact one_ne_zero (left_eq_add.1 hτ)

/-- `𝔽_p(x^p - x)` is the fixed field of `x ↦ x + 1`. -/
theorem shift_fixed {τ : Aut (ZMod p)} (hτ : τ X = X + 1) :
    (ZMod p)⟮(X : RatFunc (ZMod p)) ^ p - X⟯ = fixedField (Subgroup.zpowers τ) := by
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  have hp : p.Prime := Fact.out
  let q : Polynomial (ZMod p)⟮(X : RatFunc (ZMod p)) ^ p - X⟯ :=
    -(Polynomial.X + Polynomial.C (AdjoinSimple.gen (ZMod p) ((X : RatFunc (ZMod p)) ^ p - X)))
  have hc := order_shift hτ
  have : Finite (Subgroup.zpowers τ) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hp.ne_zero)
  have hlt : q.degree < (p : WithBot ℕ) := by
    rw [Polynomial.degree_neg, Polynomial.degree_X_add_C]
    exact_mod_cast hp.one_lt
  have hd : (Polynomial.X ^ p + q).natDegree = p := Polynomial.natDegree_eq_of_degree_eq_some (by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow])
  obtain ⟨h1, h2⟩ := degree_le (g := Polynomial.X ^ p + q)
    (by rintro h; rw [h, Polynomial.natDegree_zero] at hd; exact hp.ne_zero hd.symm) (by
    simp only [q, map_neg, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      AdjoinSimple.algebraMap_gen]
    ring)
  rw [hd] at h2
  refine eq_fixedField (adjoin_le_fixed ?_) (h2.trans_eq hc.symm)
  rw [map_sub, map_pow, hτ, add_pow_char, one_pow]
  ring

theorem fixed_iff {k : Type*} [Field k] {τ : Aut k} {f : RatFunc k} :
    f ∈ fixedField (Subgroup.zpowers τ) ↔ τ f = f := by
  constructor
  · exact fun h => h ⟨τ, Subgroup.mem_zpowers τ⟩
  · exact fun h => adjoin_le_fixed h (mem_adjoin_simple_self k f)

end Char

/-- `x.fld.between.closures.solution`. (a) The closure of the group generated by `x ↦ 2x` is the group
of all automorphisms of `ℚ(x)` over `ℚ`. (b) The closure of `ℚ(x⁴)` is `ℚ(x²)`, and `ℚ(x² + x)` is
closed. (c) For a prime number `p` the elements of `𝔽_p(x)` that `x ↦ x + 1` fixes are those of
`𝔽_p(x^p - x)`. -/
theorem closures :
    (∃ δ : Aut ℚ, δ X = 2 * X ∧ (fixedField (Subgroup.zpowers δ)).fixingSubgroup = ⊤) ∧
    (fixedField ℚ⟮(X : RatFunc ℚ) ^ 4⟯.fixingSubgroup = ℚ⟮(X : RatFunc ℚ) ^ 2⟯ ∧
      fixedField ℚ⟮(X : RatFunc ℚ) ^ 2 + X⟯.fixingSubgroup = ℚ⟮(X : RatFunc ℚ) ^ 2 + X⟯) ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ τ : Aut (ZMod p), τ X = X + 1 ∧
      ∀ f : RatFunc (ZMod p), τ f = f ↔ f ∈ (ZMod p)⟮(X : RatFunc (ZMod p)) ^ p - X⟯ := by
  refine ⟨?_, ⟨?_, ?_⟩, fun p _ => ?_⟩
  · obtain ⟨δ, hδ⟩ := exists_subst (2 : ℚ) 0 two_ne_zero
    have hδ : δ X = 2 * X := by simpa using hδ
    exact ⟨δ, hδ, infinite_closure (double_infinite hδ)⟩
  · obtain ⟨ν, hν⟩ := exists_subst (-1 : ℚ) 0 (by norm_num)
    have hν : ν X = -X := by simpa using hν
    rw [fourth_group_eq hν, square_fixed hν]
  · obtain ⟨ρ, hρ⟩ := exists_subst (-1 : ℚ) (-1) (by norm_num)
    have hρ : ρ X = -1 - X := by
      rw [hρ, map_neg, map_one]; ring
    have : Finite (Subgroup.zpowers ρ) :=
      Nat.finite_of_card_ne_zero (by rw [order_reflect hρ]; norm_num)
    rw [reflect_fixed hρ, (finite_closed _).1]
  · obtain ⟨τ, hτ⟩ := exists_subst (1 : ZMod p) 1 one_ne_zero
    have hτ : τ X = X + 1 := by simpa using hτ
    exact ⟨τ, hτ, fun f => by rw [shift_fixed hτ, fixed_iff]⟩

end Arche.Lessons.Next.N3Between.Closures

import Arche.Lessons.Invariants.Alternating
import Arche.Lessons.Next.N2Renaming.Values
import Arche.Lessons.Permutations.SubgroupOrdersOfSn
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic

/-!
# Formulas in five unknowns

Certificate for `x.grp.renaming.five-unknowns.solution`. The unknown with number `i : Fin 5` is
`x_{i+1}` of the prose. Part (d) takes half the difference of the two values and divides it by the
ten differences `x_i - x_j`; the older theorem on alternating polynomials in
`Arche.Lessons.Invariants.Alternating` is not used, only its criterion for divisibility by
`x_i - x_j`.
-/

open MvPolynomial Equiv

namespace Arche.Lessons.Next.N2Renaming.FiveUnknowns

open Values

/-- Polynomials in five unknowns with rational coefficients. -/
abbrev P := MvPolynomial (Fin 5) ℚ

/-- `p = x_1x_2 + x_2x_3 + x_3x_4 + x_4x_5 + x_5x_1`. -/
noncomputable def p : P := X 0 * X 1 + X 1 * X 2 + X 2 * X 3 + X 3 * X 4 + X 4 * X 0

/-- The sum of all products `x_ix_j` with `i < j`. -/
noncomputable def s : P := ∑ q : Fin 5 × Fin 5 with q.1 < q.2, X q.1 * X q.2

/-- The product of all `x_i - x_j` with `i < j`. -/
noncomputable def Δ : P := ∏ q : Fin 5 × Fin 5 with q.1 < q.2, (X q.1 - X q.2)

/-! ### Step 1 -/

/-- The five pairs of neighbours. -/
def ring5 : Finset (Finset (Fin 5)) := {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}}

/-- The other five pairs. -/
def star5 : Finset (Finset (Fin 5)) := {{0, 2}, {2, 4}, {4, 1}, {1, 3}, {3, 0}}

theorem p_eq : p = pol ℚ ring5 := by
  rw [pol, ring5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), p]
  ring

theorem s_eq : s = pol ℚ (ring5 ∪ star5) := by
  have e : ring5 ∪ star5 =
      (Finset.univ.filter fun q : Fin 5 × Fin 5 => q.1 < q.2).image fun q => {q.1, q.2} := by
    decide +kernel
  have inj : Set.InjOn (fun q : Fin 5 × Fin 5 => ({q.1, q.2} : Finset (Fin 5)))
      (Finset.univ.filter fun q : Fin 5 × Fin 5 => q.1 < q.2 : Finset _) := by
    have : ∀ q r : Fin 5 × Fin 5, q.1 < q.2 → r.1 < r.2 →
        ({q.1, q.2} : Finset (Fin 5)) = {r.1, r.2} → q = r := by decide +kernel
    intro q hq r hr h
    exact this q r (by simpa using hq) (by simpa using hr) h
  rw [e, pol, Finset.sum_image inj, s]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.prod_pair (Finset.mem_filter.1 hq).2.ne]

/-- `s - p = x_1x_3 + x_3x_5 + x_5x_2 + x_2x_4 + x_4x_1`. -/
theorem s_sub_p : s - p = pol ℚ star5 := by
  rw [s_eq, p_eq, pol, pol, pol, Finset.sum_union (by decide), add_sub_cancel_left]

theorem star_eq : pol ℚ star5 = X 0 * X 2 + X 2 * X 4 + X 4 * X 1 + X 1 * X 3 + X 3 * X 0 := by
  rw [pol, star5, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  ring

/-- Leave out the unknown `i` and divide the other four, `i+1, …, i+4`, into two pairs: the partner
of `i+1` can be chosen in three ways. -/
def division : Fin 5 × Fin 3 → Finset (Finset (Fin 5))
  | (i, 0) => {{i + 1, i + 2}, {i + 3, i + 4}}
  | (i, 1) => {{i + 1, i + 3}, {i + 2, i + 4}}
  | (i, 2) => {{i + 1, i + 4}, {i + 2, i + 3}}

/-- Step 1: a value of `x_1x_2 + x_3x_4` is given by the missing unknown and a division. -/
theorem fifteen : (values (X 0 * X 1 + X 2 * X 3 : P)).ncard = 15 := by
  have e : (X 0 * X 1 + X 2 * X 3 : P) = pol ℚ {{0, 1}, {2, 3}} := by
    rw [pol, Finset.sum_pair (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide)]
  have all : (Finset.univ.image fun σ : Perm (Fin 5) => move σ {{0, 1}, {2, 3}}) =
      Finset.univ.image division := by decide +kernel
  have inj : Function.Injective division := by decide +kernel
  rw [e, ncard_values_pol, all, Finset.card_image_of_injective _ inj]
  rfl

/-- The number of values is `120` divided by the number of permutations that leave `f` alone. -/
theorem values_mul (f : P) (T : Finset (Perm (Fin 5))) (h : ∀ σ, σ ∈ T ↔ rename σ f = f) :
    (values f).ncard * T.card = 120 := by
  have c : Nat.card (group f) = T.card := by
    have : (group f : Set (Perm (Fin 5))) = T := by
      ext σ
      exact (h σ).symm
    rw [← Set.ncard_coe_finset, ← this]
    exact Nat.card_coe_set_eq _
  rw [card_values, ← c, Subgroup.index_mul_card, Nat.card_perm, Nat.card_fin]
  rfl

theorem rename_p (σ : Perm (Fin 5)) : rename σ p = p ↔ move σ ring5 = ring5 := by
  rw [p_eq, rename_pol, pol_injective.eq_iff]

theorem rename_p_star (σ : Perm (Fin 5)) : rename σ p = s - p ↔ move σ ring5 = star5 := by
  rw [s_sub_p, p_eq, rename_pol, pol_injective.eq_iff]

/-- Turning and reflecting: ten orders have the same neighbours. -/
theorem ten : (Finset.univ.filter fun σ : Perm (Fin 5) => move σ ring5 = ring5).card = 10 := by
  decide +kernel

theorem twelve : (values p).ncard = 12 := by
  have := values_mul p (Finset.univ.filter fun σ => move σ ring5 = ring5)
    (fun σ => by simp [rename_p])
  rw [ten] at this
  omega

/-! ### Step 2 -/

theorem rename_s (σ : Perm (Fin 5)) : rename σ s = s := by
  have : ∀ σ : Perm (Fin 5), move σ (ring5 ∪ star5) = ring5 ∪ star5 := by decide +kernel
  rw [s_eq, rename_pol, this]

theorem difference (σ : Perm (Fin 5)) :
    p * (s - p) - rename σ (p * (s - p)) = (p - rename σ p) * (s - p - rename σ p) := by
  rw [map_mul, map_sub, rename_s]
  ring

theorem fixes_iff (σ : Perm (Fin 5)) :
    rename σ (p * (s - p)) = p * (s - p) ↔ rename σ p = p ∨ rename σ p = s - p := by
  rw [eq_comm, ← sub_eq_zero, difference, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm,
    eq_comm (a := s - p)]

/-- Ten others carry `p` to `s - p`. -/
theorem ten_others :
    (Finset.univ.filter fun σ : Perm (Fin 5) => move σ ring5 = star5).card = 10 := by
  decide +kernel

theorem six : (values (p * (s - p))).ncard = 6 := by
  have := values_mul (p * (s - p))
    ((Finset.univ.filter fun σ => move σ ring5 = ring5) ∪
      (Finset.univ.filter fun σ => move σ ring5 = star5))
    (fun σ => by rw [fixes_iff, rename_p, rename_p_star]; simp)
  rw [Finset.card_union_of_disjoint, ten, ten_others] at this
  · omega
  · refine Finset.disjoint_filter.2 fun σ _ a b => ?_
    exact absurd (a.symm.trans b) (by decide)

/-! ### Step 3 -/

/-- A polynomial with more than one and less than five values is left alone by `A_5` exactly. -/
theorem group_eq (f : P) (h1 : (values f).ncard ≠ 1) (h5 : (values f).ncard < 5) :
    group f = alternatingGroup (Fin 5) := by
  rw [card_values] at h1 h5
  exact Permutations.SubgroupOrdersOfSn.smallIndexInSn le_rfl _
    (mt Subgroup.index_eq_one.2 h1) h5

theorem not_three_four (f : P) : (values f).ncard ≠ 3 ∧ (values f).ncard ≠ 4 := by
  have key (h1 : (values f).ncard ≠ 1) (h5 : (values f).ncard < 5) : (values f).ncard = 2 := by
    rw [card_values, group_eq f h1 h5, alternatingGroup.index_eq_two]
  constructor <;> intro h <;> have := key (by omega) (by omega) <;> omega

/-! ### Step 4 -/

theorem one_value {f : P} : (values f).ncard = 1 ↔ ∀ σ : Perm (Fin 5), rename σ f = f := by
  rw [card_values, Subgroup.index_eq_one, Subgroup.eq_top_iff']
  rfl

/-- The ten differences are irreducible. -/
theorem irreducible_sub {i j : Fin 5} (h : i ≠ j) : Irreducible (X i - X j : P) := by
  have c : (X i - X j : P).coeff (Finsupp.single i 1) = 1 := by
    rw [AddMonoidAlgebra.coeff_sub_apply, X, X, coeff_monomial, coeff_monomial, ite_eq_left rfl, ite_eq_right, sub_zero]
    intro e
    exact h (Finsupp.single_left_injective one_ne_zero e)
  apply irreducible_of_totalDegree_eq_one
  · apply le_antisymm
    · refine (totalDegree_sub _ _).trans ?_
      simp
    · have := le_totalDegree (p := (X i - X j : P)) (s := Finsupp.single i 1)
        (mem_support_iff.2 (by rw [c]; exact one_ne_zero))
      simpa using this
  · intro x hx
    have := hx (Finsupp.single i 1)
    rw [c] at this
    exact isUnit_of_dvd_one this

/-- None of the ten differences is a multiple of another one. -/
theorem not_dvd {q r : Fin 5 × Fin 5} (hq : q.1 < q.2) (hr : r.1 < r.2) (ne : q ≠ r) :
    ¬ (X q.1 - X q.2 : P) ∣ X r.1 - X r.2 := by
  rw [Invariants.Alternating.diagonal, map_sub, rename_X, rename_X, sub_eq_zero,
    (X_injective (R := ℚ)).eq_iff]
  unfold Invariants.Alternating.collapse
  intro e
  apply ne
  split_ifs at e <;> ext <;> omega

/-- By unique factorisation the product of the ten differences divides `d`, if each of them does. -/
theorem prod_dvd {d : P} (h : ∀ i j : Fin 5, i < j → (X i - X j : P) ∣ d) : Δ ∣ d := by
  refine Finset.prod_dvd_of_isRelPrime ?_ fun q hq => h _ _ (Finset.mem_filter.1 hq).2
  intro q hq r hr ne
  have hq' := (Finset.mem_filter.1 hq).2
  have hr' := (Finset.mem_filter.1 hr).2
  exact (irreducible_sub hq'.ne).isRelPrime_iff_not_dvd.2 (not_dvd hq' hr' ne)

/-- `(1 2)` changes the sign of `x_1 - x_2`, exchanges `x_1 - x_j` and `x_2 - x_j`, and leaves the
other factors alone. -/
theorem swap_Δ : rename (swap (0 : Fin 5) 1) Δ = -Δ := by
  have e : (Finset.univ.filter fun q : Fin 5 × Fin 5 => q.1 < q.2) =
      {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
    decide +kernel
  have form : Δ = (X 0 - X 1) * ((X 0 - X 2) * (X 0 - X 3) * (X 0 - X 4)) *
      ((X 1 - X 2) * (X 1 - X 3) * (X 1 - X 4)) * ((X 2 - X 3) * (X 2 - X 4) * (X 3 - X 4)) := by
    rw [Δ, e]
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    simp only [mul_assoc]
  have s0 : swap (0 : Fin 5) 1 0 = 1 := by decide
  have s1 : swap (0 : Fin 5) 1 1 = 0 := by decide
  have s2 : swap (0 : Fin 5) 1 2 = 2 := by decide
  have s3 : swap (0 : Fin 5) 1 3 = 3 := by decide
  have s4 : swap (0 : Fin 5) 1 4 = 4 := by decide
  rw [form]
  simp only [map_mul, map_sub, rename_X, s0, s1, s2, s3, s4]
  generalize (X 0 - X 2 : P) * (X 0 - X 3) * (X 0 - X 4) = a
  generalize (X 1 - X 2 : P) * (X 1 - X 3) * (X 1 - X 4) = b
  generalize (X 2 - X 3 : P) * (X 2 - X 4) * (X 3 - X 4) = c
  ring

/-- `Δ²` is the product of all `x_i - x_j` with `i ≠ j`, up to the sign `(-1)^10`. -/
theorem sq_Δ : Δ * Δ = ∏ q : Fin 5 × Fin 5 with q.1 ≠ q.2, (X q.1 - X q.2 : P) := by
  have flip : ∏ q : Fin 5 × Fin 5 with q.2 < q.1, (X q.1 - X q.2 : P) = Δ := by
    have a : ∏ q : Fin 5 × Fin 5 with q.2 < q.1, (X q.1 - X q.2 : P) =
        ∏ q : Fin 5 × Fin 5 with q.1 < q.2, -(X q.1 - X q.2 : P) := by
      refine Finset.prod_bij (fun q _ => q.swap) ?_ ?_ ?_ ?_
      · intro q hq; simpa using hq
      · intro q _ r _ h; exact Prod.swap_injective h
      · intro q hq; exact ⟨q.swap, by simpa using hq, by simp⟩
      · intro q _; simp
    have ten : (Finset.univ.filter fun q : Fin 5 × Fin 5 => q.1 < q.2).card = 10 := by
      decide +kernel
    rw [a, Finset.prod_neg, ten, Δ]
    norm_num
  have split : (Finset.univ.filter fun q : Fin 5 × Fin 5 => q.1 ≠ q.2) =
      (Finset.univ.filter fun q : Fin 5 × Fin 5 => q.1 < q.2) ∪
        (Finset.univ.filter fun q : Fin 5 × Fin 5 => q.2 < q.1) := by
    decide +kernel
  rw [split, Finset.prod_union (by
    refine Finset.disjoint_filter.2 fun q _ a b => ?_
    exact lt_asymm a b), flip, Δ]

/-- Every `σ` sends `Δ` to `Δ` or to `-Δ`. -/
theorem rename_Δ (σ : Perm (Fin 5)) : rename σ Δ = Δ ∨ rename σ Δ = -Δ := by
  rw [← mul_self_eq_mul_self_iff, ← map_mul, sq_Δ, map_prod]
  refine Finset.prod_bij (fun q _ => (σ q.1, σ q.2)) ?_ ?_ ?_ ?_
  · intro q hq
    simpa using hq
  · intro q _ r _ h
    exact Prod.ext (σ.injective (Prod.mk.inj h).1) (σ.injective (Prod.mk.inj h).2)
  · intro q hq
    exact ⟨(σ⁻¹ q.1, σ⁻¹ q.2), by simpa using hq, by simp⟩
  · intro q _
    simp

/-- All transpositions are conjugate to `(1 2)`, so each of them sends `Δ` to `-Δ`. -/
theorem transposition_Δ {i j : Fin 5} (h : i ≠ j) : rename (swap i j) Δ = -Δ := by
  obtain ⟨ρ, hρ⟩ := isConj_iff.1 (Perm.isConj_swap (show (0 : Fin 5) ≠ 1 by decide) h)
  have back : rename ρ (rename (ρ⁻¹ : Perm (Fin 5)) Δ) = Δ := by
    rw [rename_mul, mul_inv_cancel]
    exact rename_id_apply Δ
  rw [← hρ, ← rename_mul, ← rename_mul]
  rcases rename_Δ ρ⁻¹ with e | e <;> rw [e] at back ⊢
  · rw [swap_Δ, map_neg, back]
  · rw [map_neg, swap_Δ, map_neg, back]

/-- Step 4: half the difference of the two values. -/
theorem two_values (f : P) (h : (values f).ncard = 2) :
    ∃ g u : P, u ≠ 0 ∧ (values g).ncard = 1 ∧ (values u).ncard = 1 ∧ f = g + u * Δ := by
  have gr := group_eq f (by omega) (by omega)
  have fix (σ : Perm (Fin 5)) : rename σ f = f ↔ Perm.sign σ = 1 := by
    rw [← mem_group, gr, Perm.mem_alternatingGroup]
  let τ : Perm (Fin 5) := swap 0 1
  have sτ : Perm.sign τ = -1 := Perm.sign_swap (by decide)
  -- the other value
  let f' : P := rename τ f
  have ne : f ≠ f' := fun e => absurd ((fix τ).1 e.symm) (by rw [sτ]; decide)
  have odd (σ : Perm (Fin 5)) (hσ : Perm.sign σ = -1) : rename σ f = f' ∧ rename σ f' = f := by
    constructor
    · have e : rename (τ⁻¹ * σ : Perm (Fin 5)) f = f :=
        (fix _).2 (by rw [map_mul, Perm.sign_inv, sτ, hσ]; rfl)
      calc rename σ f = rename τ (rename (τ⁻¹ * σ : Perm (Fin 5)) f) := by
            rw [rename_mul, mul_inv_cancel_left]
        _ = f' := by rw [e]
    · rw [rename_mul]
      exact (fix _).2 (by rw [map_mul, sτ, hσ]; rfl)
  have even (σ : Perm (Fin 5)) (hσ : Perm.sign σ = 1) : rename σ f' = f' := by
    rw [rename_mul]
    exact (odd _ (by rw [map_mul, sτ, hσ]; rfl)).1
  let half : P := C (1 / 2)
  have two : half * 2 = 1 := by
    rw [← map_ofNat (C : ℚ →+* P) 2, ← map_mul]
    norm_num
  have hC (σ : Perm (Fin 5)) : rename σ half = half := rename_C _ _
  let g : P := half * (f + f')
  let d : P := half * (f - f')
  have fgd : f = g + d := by linear_combination -f * two
  have hg : (values g).ncard = 1 := one_value.2 fun σ => by
    rcases Int.units_eq_one_or (Perm.sign σ) with e | e
    · simp only [g, map_mul, map_add, hC, (fix σ).2 e, even σ e]
    · simp only [g, map_mul, map_add, hC, (odd σ e).1, (odd σ e).2, add_comm]
  have hd (σ : Perm (Fin 5)) (e : Perm.sign σ = -1) : rename σ d = -d := by
    simp only [d, map_mul, map_sub, hC, (odd σ e).1, (odd σ e).2]
    ring
  have d0 : d ≠ 0 := fun e => ne (by linear_combination (-(f - f')) * two + 2 * e)
  -- write `x_i` for `x_j` in `d = -(i j)d`
  have dvd (i j : Fin 5) (lt : i < j) : (X i - X j : P) ∣ d := by
    rw [Invariants.Alternating.diagonal]
    have e := congrArg (rename (Invariants.Alternating.collapse i j))
      (hd (swap i j) (Perm.sign_swap lt.ne))
    have same : Invariants.Alternating.collapse i j ∘ swap i j =
        Invariants.Alternating.collapse i j := by
      funext k
      simp only [Function.comp, Invariants.Alternating.collapse, swap_apply_def]
      split_ifs <;> simp_all
    rw [rename_rename, same, map_neg] at e
    exact self_eq_neg.1 e
  obtain ⟨u, hu⟩ := prod_dvd dvd
  have Δ0 : Δ ≠ 0 := fun e => d0 (by rw [hu, e, zero_mul])
  refine ⟨g, u, fun e => d0 (by rw [hu, e, mul_zero]), hg, one_value.2 ?_, ?_⟩
  · -- the transpositions leave `u` alone, and they generate `S_5`
    have sw (i j : Fin 5) (ij : i ≠ j) : rename (swap i j) u = u := by
      have e := hd (swap i j) (Perm.sign_swap ij)
      rw [hu, map_mul, transposition_Δ ij, neg_mul, neg_inj] at e
      exact mul_left_cancel₀ Δ0 e
    intro σ
    induction σ using Perm.swap_induction_on with
    | one => exact rename_id_apply u
    | swap_mul σ i j ij ih => rw [← rename_mul, ih, sw i j ij]
  · rw [mul_comm, ← hu]
    exact fgd

/-- `x.grp.renaming.five-unknowns.solution`, parts (a) to (d). -/
theorem solution :
    ((values (X 0 * X 1 + X 2 * X 3 : P)).ncard = 15 ∧
      (values (X 0 * X 1 + X 1 * X 2 + X 2 * X 3 + X 3 * X 4 + X 4 * X 0 : P)).ncard = 12) ∧
    (values (p * (s - p))).ncard = 6 ∧
    (∀ f : P, (values f).ncard ≠ 3 ∧ (values f).ncard ≠ 4) ∧
    ∀ f : P, (values f).ncard = 2 → ∃ g h : P, h ≠ 0 ∧ (values g).ncard = 1 ∧
      (values h).ncard = 1 ∧
      f = g + h * ∏ q : Fin 5 × Fin 5 with q.1 < q.2, (X q.1 - X q.2) :=
  ⟨⟨fifteen, twelve⟩, six, not_three_four, two_values⟩

end Arche.Lessons.Next.N2Renaming.FiveUnknowns

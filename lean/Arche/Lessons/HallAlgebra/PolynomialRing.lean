import Arche.Lessons.HallAlgebra.Algebra
import Arche.Lessons.HallAlgebra.Types
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The Hall algebra is a polynomial ring

Steps 1 and 2 of the proof on Hall polynomials.
-/

namespace Arche.Lessons.HallAlgebra.PolynomialRing

open Shared Arche.Lessons.HallAlgebra.Algebra Types TauCeti TauCeti.FinAbPGroupClass

variable {p : ℕ} [hp : Fact p.Prime]

/-- `e_r = u_{(1ʳ)}`. -/
noncomputable def e (p r : ℕ) : H p := u p (elem r)

theorem e_zero : e p 0 = 1 := by rw [e, elem_zero, one_eq]

/-- `e_{κ'} = e_{κ'₁} e_{κ'₂} ⋯`. -/
noncomputable def E (p : ℕ) [Fact p.Prime] (κ : Par) : H p :=
  (List.ofFn fun i : Fin κ.1 => u p (elem (c κ i))).prod

/-- `E κ` is the product of the `e_r` over the parts `r` of the conjugate partition. -/
theorem E_eq (κ : Par) : E p κ = ((conj κ).2.parts.map (e p)).prod := by
  rw [prod_conj κ (e p) e_zero, E, List.prod_ofFn]
  exact (Finset.prod_range fun i => e p (c κ i)).symm

section Step1
variable {M : Type} [AddCommGroup M] [Finite M] (hM : IsAddPGroup p M) (κ : Par)
include hM

/-- In a chain with elementary abelian quotients of the orders `p ^ κ'_i` the subgroup `N_i` is
killed by `pⁱ` and has the order `p ^ (κ'₁ + ⋯ + κ'_i)`. -/
theorem chain_le {N : Fin (κ.1 + 1) → AddSubgroup M} (hN : IsChain p (fun i => elem (c κ i)) N)
    (i : ℕ) (hi : i < κ.1 + 1) :
    N ⟨i, hi⟩ ≤ tor p M i ∧ Nat.card (N ⟨i, hi⟩) = p ^ S κ i := by
  induction i with
  | zero =>
    rw [show N ⟨0, hi⟩ = ⊥ from hN.zero, S_zero]
    exact ⟨bot_le, by simp⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    let j : Fin κ.1 := ⟨i, by omega⟩
    have h3 := (ty_eq_elem_iff (pquot (psub hM (N j.succ)) _) _).1 (hN.type j)
    constructor
    · intro x hx
      have h4 := h3.1 ((⟨x, hx⟩ : N j.succ) : _ ⧸ _)
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h4
      have h5 : p ^ i • p • x = 0 := h1 h4
      rw [mem_tor, pow_succ, mul_smul, h5]
    · have h4 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
        ((N j.castSucc).addSubgroupOf (N j.succ))
      rw [h3.2, Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (hN.le j)).toEquiv] at h4
      change Nat.card (N j.succ) = _
      rw [h4, show Nat.card (N j.castSucc) = p ^ S κ i from h2, S_succ, ← pow_add, add_comm]

/-- If there is a chain, then `|M| = p ^ |κ|`, and `κ' ⊴ μ'` for the type `μ` of `M`. -/
theorem chain_dominated {N : Fin (κ.1 + 1) → AddSubgroup M}
    (hN : IsChain p (fun i => elem (c κ i)) N) :
    (ty p M).1 = κ.1 ∧ ∀ i, S κ i ≤ S (ty p M) i := by
  have h1 : (ty p M).1 = κ.1 := by
    have h := (chain_le hM κ hN κ.1 (Nat.lt_succ_self _)).2
    rw [show N ⟨κ.1, _⟩ = ⊤ from hN.last, AddSubgroup.card_top, card_eq hM, S_top κ le_rfl] at h
    exact Nat.pow_right_injective hp.out.two_le h
  refine ⟨h1, fun i => ?_⟩
  rcases lt_or_ge i (κ.1 + 1) with hi | hi
  · obtain ⟨h2, h3⟩ := chain_le hM κ hN i hi
    have h4 := AddSubgroup.card_le_of_le h2
    rw [h3, card_tor hM] at h4
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 h4
  · rw [S_top κ (by omega), S_top _ (by omega), h1]

/-- For `μ = κ` the orders are equal, so `N_i = M[pⁱ]`, and this is a chain of the required kind. -/
theorem chain_unique (hκ : ty p M = κ) :
    Nat.card {N : Fin (κ.1 + 1) → AddSubgroup M // IsChain p (fun i => elem (c κ i)) N} = 1 := by
  have hct (i : ℕ) : Nat.card (tor p M i) = p ^ S κ i := by rw [card_tor hM, hκ]
  have hle (i : ℕ) : tor p M i ≤ tor p M (i + 1) := fun x hx => by
    rw [mem_tor] at hx ⊢
    rw [pow_succ', mul_smul, hx, smul_zero]
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun N N' => ?_⟩, ⟨⟨fun i => tor p M i, ?_, ?_, fun i => hle i, fun i => ?_⟩⟩⟩
  · have key (N : {N : Fin (κ.1 + 1) → AddSubgroup M // IsChain p (fun i => elem (c κ i)) N})
        (i : Fin (κ.1 + 1)) : N.1 i = tor p M i := by
      obtain ⟨h1, h2⟩ := chain_le hM κ N.2 i i.2
      exact AddSubgroup.eq_of_le_of_card_ge h1 (by rw [hct]; exact h2.ge)
    exact Subtype.ext (funext fun i => (key N i).trans (key N' i).symm)
  · ext x
    rw [mem_tor, Fin.val_zero, pow_zero, one_smul, AddSubgroup.mem_bot]
  · refine AddSubgroup.eq_top_of_card_eq _ ?_
    rw [hct, Fin.val_last, S_top κ le_rfl, card_eq hM, hκ]
  · refine (ty_eq_elem_iff (pquot (psub hM _) _) _).2 ⟨fun x => ?_, ?_⟩
    · induction x using QuotientAddGroup.induction_on with | H x => ?_
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      have h : p ^ ((i : ℕ) + 1) • (x : M) = 0 := x.2
      change p ^ (i : ℕ) • p • (x : M) = 0
      rw [← mul_smul, ← pow_succ, h]
    · have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
        ((tor p M (i : ℕ)).addSubgroupOf (tor p M ((i : ℕ) + 1)))
      rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (hle i)).toEquiv, hct, hct, S_succ,
        add_comm, pow_add] at h
      exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) h).symm

end Step1

/-- Step 1. `e_{κ'} = u_κ + ∑ a_{κμ} u_μ`, where only partitions `μ ≠ κ` of `|κ|` with `κ' ⊴ μ'`
occur. -/
theorem leading_term (κ : Par) : coeff p κ (E p κ) = 1 ∧
    ∀ μ, coeff p μ (E p κ) ≠ 0 → μ.1 = κ.1 ∧ ∀ i, S κ i ≤ S μ i := by
  constructor
  · have h := coeff_prod (fun i : Fin κ.1 => elem (c κ i)) (pgroup_toGroup (p := p) κ)
    rw [ty_toGroup, chain_unique (pgroup_toGroup κ) κ (ty_toGroup κ)] at h
    exact h
  · intro μ hμ
    have h := coeff_prod (fun i : Fin κ.1 => elem (c κ i)) (pgroup_toGroup (p := p) μ)
    rw [ty_toGroup] at h
    rw [E, h] at hμ
    obtain ⟨N⟩ := (Nat.card_ne_zero.1 (Nat.cast_ne_zero.1 hμ)).1
    have h2 := chain_dominated (pgroup_toGroup (p := p) μ) κ N.2
    rwa [ty_toGroup] at h2

/-- A weight that lists the partitions of `n` in an order that extends `κ' ⊴ μ'`. -/
def w (κ : Par) : ℕ := ∑ i ∈ Finset.range (κ.1 + 1), (κ.1 - S κ i)

theorem w_lt {κ μ : Par} (h : μ.1 = κ.1) (hS : ∀ i, S κ i ≤ S μ i) (hne : μ ≠ κ) : w μ < w κ := by
  unfold w
  rw [h]
  obtain ⟨i, hi⟩ : ∃ i, S κ i < S μ i := by
    by_contra! h1
    exact hne (S_inj fun i => le_antisymm (h1 i) (hS i))
  refine Finset.sum_lt_sum (fun i _ => Nat.sub_le_sub_left (hS i) _) ⟨i, ?_, ?_⟩
  · rw [Finset.mem_range]
    by_contra h2
    rw [S_top κ (by omega), S_top μ (by omega)] at hi
    omega
  · have := S_le μ i
    omega

/-- The matrix that expresses the `e_{κ'}` by the `u_μ` is triangular with ones on the diagonal. -/
theorem triangular (κ μ : Par) (h : coeff p μ (E p κ) ≠ 0) : μ = κ ∨ w μ < w κ := by
  obtain ⟨h1, h2⟩ := (leading_term κ).2 μ h
  exact or_iff_not_imp_left.2 (w_lt h1 h2)

/-- An element of `H(p)` is the sum of its coefficients times the basis elements. -/
theorem sum_coeff (x : H p) (s : Finset Par) (hs : ∀ κ, coeff p κ x ≠ 0 → κ ∈ s) :
    x = ∑ κ ∈ s, coeff p κ x • u p κ := by
  classical
  refine H_ext fun μ => ?_
  rw [map_sum]
  simp_rw [map_zsmul, coeff_u]
  rw [Finset.sum_eq_single μ]
  · simp
  · intro κ _ h; rw [ite_eq_right (Ne.symm h), smul_zero]
  · intro h; by_contra h1; exact h (hs μ (by simpa [eq_comm] using h1))

/-- The finite set of the partitions of `n`. -/
noncomputable def parts (n : ℕ) : Finset Par := (Finset.univ : Finset (Nat.Partition n)).map
  ⟨fun κ => ⟨n, κ⟩, fun _ _ h => by simpa using h⟩

theorem mem_parts {n : ℕ} {κ : Par} : κ ∈ parts n ↔ κ.1 = n := by
  constructor
  · intro h
    obtain ⟨κ, -, rfl⟩ := Finset.mem_map.1 h
    rfl
  · rintro rfl
    exact Finset.mem_map.2 ⟨κ.2, Finset.mem_univ _, rfl⟩

theorem E_expand (κ : Par) : E p κ = ∑ μ ∈ parts κ.1, coeff p μ (E p κ) • u p μ :=
  sum_coeff _ _ fun μ h => mem_parts.2 ((leading_term κ).2 μ h).1

/-- Step 2: the `e_{κ'}` generate the group `H(p)`. -/
theorem u_mem_span (κ : Par) : u p κ ∈ Submodule.span ℤ (Set.range (E p)) := by
  classical
  induction hn : w κ using Nat.strong_induction_on generalizing κ with
  | _ n ih =>
  subst hn
  have h := E_expand (p := p) κ
  rw [← Finset.add_sum_erase _ _ (mem_parts.2 rfl), (leading_term κ).1, one_smul] at h
  rw [eq_sub_of_add_eq h.symm]
  refine sub_mem (Submodule.subset_span ⟨κ, rfl⟩) (sum_mem fun μ hμ => ?_)
  by_cases h0 : coeff p μ (E p κ) = 0
  · rw [h0, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _
      (ih _ ((triangular κ μ h0).resolve_left (Finset.ne_of_mem_erase hμ)) μ rfl)

theorem span_top (x : H p) : x ∈ Submodule.span ℤ (Set.range (E p)) := by
  have h : ∃ s : Finset Par, ∀ κ, coeff p κ x ≠ 0 → κ ∈ s :=
    ⟨Finsupp.support x, fun κ h => Finsupp.mem_support_iff.2 h⟩
  obtain ⟨s, hs⟩ := h
  rw [sum_coeff x s hs]
  exact sum_mem fun κ _ => Submodule.smul_mem _ _ (u_mem_span κ)

/-- Step 2: the `e_{κ'}` are linearly independent. -/
theorem independent : LinearIndependent ℤ (E p) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  by_contra! h
  obtain ⟨κ₀, hκ₀, hne₀⟩ := h
  obtain ⟨κ, hκ, hmax⟩ := Finset.exists_max_image (s.filter fun κ => g κ ≠ 0) w
    ⟨κ₀, Finset.mem_filter.2 ⟨hκ₀, hne₀⟩⟩
  obtain ⟨hκs, hκ0⟩ := Finset.mem_filter.1 hκ
  have h1 := congrArg (coeff p κ) hg
  rw [map_sum, map_zero, Finset.sum_eq_single κ] at h1
  · rw [map_zsmul, (leading_term κ).1, smul_eq_mul, mul_one] at h1
    exact hκ0 h1
  · intro μ hμ hne
    rw [map_zsmul]
    by_cases hg0 : g μ = 0
    · rw [hg0, zero_smul]
    by_cases h0 : coeff p κ (E p μ) = 0
    · rw [h0, smul_zero]
    · exact absurd ((triangular μ κ h0).resolve_left hne.symm)
        (not_lt.2 (hmax μ (Finset.mem_filter.2 ⟨hμ, hg0⟩)))
  · exact fun h => absurd hκs h

/-- The partition with the part `i + 1` occurring `d i` times. -/
def ofExponents (d : ℕ →₀ ℕ) : Par :=
  ⟨_, ⟨(Finsupp.toMultiset d).map (· + 1), fun h => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h; omega, rfl⟩⟩

theorem ofExponents_bijective : Function.Bijective ofExponents := by
  constructor
  · intro d d' h
    have h1 : (Finsupp.toMultiset d).map (· + 1) = (Finsupp.toMultiset d').map (· + 1) :=
      congrArg (fun κ : Par => κ.2.parts) h
    have h2 := congrArg Multiset.toFinsupp (Multiset.map_injective (add_left_injective 1) h1)
    rwa [Finsupp.toMultiset_toFinsupp, Finsupp.toMultiset_toFinsupp] at h2
  · intro κ
    refine ⟨Multiset.toFinsupp (κ.2.parts.map (· - 1)), sigmaPartition_ext ?_⟩
    change (Finsupp.toMultiset _).map (· + 1) = _
    rw [Multiset.toFinsupp_toMultiset, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id κ.2.parts]
    exact Multiset.map_congr rfl fun a ha => Nat.sub_add_cancel (κ.2.parts_pos ha)

/-- The monomials in `e₁, e₂, …` are the `e_κ`, each written once. -/
theorem monomial_eq (d : ℕ →₀ ℕ) :
    MvPolynomial.aeval (fun i => e p (i + 1)) (MvPolynomial.monomial d (1 : ℤ)) =
      E p (conj (ofExponents d)) := by
  rw [E_eq, conj_conj, MvPolynomial.aeval_monomial, map_one, one_mul]
  change _ = (((Finsupp.toMultiset d).map (· + 1)).map (e p)).prod
  rw [Multiset.map_map, Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
  rw [Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])]
  rfl

/-- Step 2, which is part (a). The homomorphism `ℤ[X₁, X₂, …] → H(p)` with `X_r ↦ e_r` is
bijective. -/
theorem polynomial_ring :
    Function.Bijective (MvPolynomial.aeval (R := ℤ) fun i : ℕ => e p (i + 1)) := by
  classical
  let Φ := MvPolynomial.aeval (R := ℤ) fun i : ℕ => e p (i + 1)
  have hinj : Function.Injective fun d : ℕ →₀ ℕ => conj (ofExponents d) := fun d d' h =>
    ofExponents_bijective.1 (by
      have := congrArg conj h
      simpa only [conj_conj] using this)
  constructor
  · refine (injective_iff_map_eq_zero Φ).2 fun f hf => ?_
    have h1 : ∑ d ∈ f.support, f.coeff d • E p (conj (ofExponents d)) = 0 := by
      rw [← hf]
      conv_rhs => rw [f.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← monomial_eq, ← map_zsmul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have h2 := linearIndependent_iff'.1 ((independent (p := p)).comp _ hinj) f.support _ h1
    ext d
    by_cases hd : d ∈ f.support
    · exact h2 d hd
    · simpa using hd
  · intro x
    have h : Submodule.span ℤ (Set.range (E p)) ≤ LinearMap.range Φ.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨κ, rfl⟩
      obtain ⟨d, hd⟩ := ofExponents_bijective.2 (conj κ)
      exact ⟨MvPolynomial.monomial d 1, by
        change Φ _ = _
        rw [monomial_eq, hd, conj_conj]⟩
    exact h (span_top x)

end Arche.Lessons.HallAlgebra.PolynomialRing

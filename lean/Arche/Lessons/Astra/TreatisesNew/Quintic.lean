import Mathlib

/-! Permutations and radical obstructions for *Five roots*. -/

namespace Arche.Lessons.Astra.TreatisesNew.Quintic

open Equiv Equiv.Perm
open scoped commutatorElement

/-- Each three-cycle results from dances on two triples that meet in one point. -/
theorem threeCycle (g : Perm (Fin 5)) (hg : g.IsThreeCycle) :
    ∃ a b : Perm (Fin 5), a.IsThreeCycle ∧ b.IsThreeCycle ∧ ⁅a, b⁆ = g := by
  let a : Perm (Fin 5) := swap 1 4 * swap 1 2
  let b : Perm (Fin 5) := swap 0 1 * swap 0 3
  have ha : a.IsThreeCycle := isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hb : b.IsThreeCycle := isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have he : ⁅a,b⁆ = swap 0 2 * swap 0 1 := by
    ext i
    fin_cases i <;> decide
  have hc : (⁅a,b⁆).IsThreeCycle := by
    rw [he]
    exact isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  obtain ⟨p, rfl⟩ := isConj_iff.mp (isConj_of_cycleType_eq (hc.cycleType.trans hg.cycleType.symm))
  refine ⟨p*a*p⁻¹, p*b*p⁻¹, ?_, ?_, ?_⟩
  · rw [IsThreeCycle, cycleType_conj, ha.cycleType]
  · rw [IsThreeCycle, cycleType_conj, hb.cycleType]
  · simp only [commutatorElement_def]
    group

/-- The three successive derived subgroups of S₄ inside S₄ itself. -/
theorem four :
    Subgroup.derivedSeries (Perm (Fin 4)) 1 = alternatingGroup (Fin 4) ∧
    Subgroup.derivedSeries (Perm (Fin 4)) 2 =
      (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype ∧
    Subgroup.derivedSeries (Perm (Fin 4)) 3 = ⊥ := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have h : commutator (Perm (Fin 4)) = alternatingGroup (Fin 4) := by
    apply le_antisymm alternatingGroup.commutator_perm_le
    rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le, commutator_eq_closure]
    intro g hg
    apply Subgroup.subset_closure
    apply mem_commutatorSet_of_isConj_sq
    apply isConj_of_cycleType_eq
    rw [sq, IsThreeCycle.cycleType hg, IsThreeCycle.cycleType (IsThreeCycle.isThreeCycle_sq hg)]
  have h2 : Subgroup.derivedSeries (Perm (Fin 4)) 2 =
      (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype := by
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one, h,
      ← Subgroup.map_subtype_commutator, alternatingGroup.kleinFour_eq_commutator h4]
  refine ⟨h, h2, ?_⟩
  have := alternatingGroup.kleinFour_isKleinFour h4
  have : IsMulCommutative (alternatingGroup.kleinFour (Fin 4)) := IsKleinFour.isMulCommutative
  rw [Subgroup.derivedSeries_succ, h2, ← Subgroup.map_commutator,
    ← Subgroup.map_subtype_commutator, commutator_eq_bot, Subgroup.map_bot, Subgroup.map_bot]

/-- A fixed-point-free fifth power excludes a 5-cycle, leaving lengths 2 and 3. -/
private theorem swap_cube {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α)
    (h : Fintype.card α = 5) (hf : ∀ a, (σ^5) a ≠ a) : (σ^3).IsSwap := by
  have hs : σ.supportFinset.card = 5 := by
    have hu : σ.supportFinset = Finset.univ := by
      ext a
      simp only [mem_supportFinset_iff, Finset.mem_univ, iff_true]
      exact fun he => hf a (pow_apply_eq_self_of_apply_eq_self he 5)
    rw [hu, Finset.card_univ, h]
  have hne : σ.cycleType ≠ 0 := by
    intro hz
    have := σ.sum_cycleType
    simp [hs, hz] at this
  obtain ⟨n, hn⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨c, t, rfl, hd, hc, hcn⟩ := mem_cycleType_iff.mp hn
  rw [hd.card_supportFinset_mul, hcn] at hs
  have h2 := hc.two_le_card_supportFinset
  by_cases ht : t = 1
  · subst t
    simp only [mul_one] at hf
    have ho : orderOf c = 5 := by simpa [hc.orderOf, hcn] using hs
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    exact (hf a (by rw [← ho, pow_orderOf_eq_one, one_apply])).elim
  have ht2 := two_le_card_supportFinset_of_ne_one ht
  rw [hd.commute.mul_pow]
  rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
  · have hs' := card_supportFinset_eq_two.mp hcn
    have ht' := card_supportFinset_eq_three_iff.mp (by omega : t.supportFinset.card = 3)
    have he : t^3 = 1 := by rw [← ht'.orderOf, pow_orderOf_eq_one]
    have he' : c^2 = 1 := by rw [← hs'.orderOf, pow_orderOf_eq_one]
    rw [he, mul_one, pow_succ, he', one_mul]
    exact hs'
  · have hs' := card_supportFinset_eq_three_iff.mp hcn
    have ht' := card_supportFinset_eq_two.mp (by omega : t.supportFinset.card = 2)
    have he : c^3 = 1 := by rw [← hs'.orderOf, pow_orderOf_eq_one]
    have he' : t^2 = 1 := by rw [← ht'.orderOf, pow_orderOf_eq_one]
    rw [he, one_mul, pow_succ, he', one_mul]
    exact ht'

private theorem mod_two {k : Type*} [CommRing k] [IsDomain k] (h2 : (2 : k) = 0)
    (x : k) (hx : x^5 - x - 1 = 0) : x^32 ≠ x := by
  intro he
  have h5 : x^5 = x+1 := by linear_combination hx
  have hz : x^3 = 0 := by
    have h : x^2 * (x+1)^6 = x := by rw [← h5]; convert he using 1; ring
    linear_combination h - (x^3+x)*hx -
      (3*x^7 + 7*x^6 + 10*x^5 + 8*x^4 + 3*x^3 + x^2)*h2
  rw [eq_zero_of_pow_eq_zero hz] at hx
  simp at hx

open Polynomial Polynomial.Gal NumberField

private theorem frob {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ σ : Gal(L/ℚ), ∀ x : L, x^5 - x - 1 = 0 → (σ^5) x ≠ x := by
  have hp : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two).isMaximal
      (by simp)
  obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L)
    (Ideal.span {(2 : ℤ)}) (fun x => by simp +contextual)
  have h2 : (2 : 𝓞 L) ∈ Q := by
    have h : (2 : ℤ) ∈ Q.under ℤ := by rw [e]; exact Ideal.subset_span (by simp)
    rw [Ideal.mem_under] at h
    norm_num at h
    exact h
  have hfin := Ideal.finiteQuotientOfFreeOfNeBot Q (by
    intro he
    rw [he, Ideal.mem_bot] at h2
    exact two_ne_zero h2)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) Q
  have hc : Nat.card (ℤ ⧸ Q.under ℤ) = 2 := by
    rw [e, Nat.card_congr (Int.quotientSpanEquivZMod 2).toEquiv]
    change Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card, ZMod.card]
  let r := Ideal.Quotient.mk Q
  have hr (y : 𝓞 L) : r (σ • y) = (r y)^2 := by
    have h := hσ.mk_apply y
    rw [hc] at h
    exact h
  refine ⟨σ, fun x hx hfix => ?_⟩
  let y : 𝓞 L := ⟨x, ⟨X^5-X-1, by monicity!, by simpa using hx⟩⟩
  have hy : y^5 - y - 1 = 0 := by
    apply Subtype.ext
    exact hx
  have hfix' : σ^5 • y = y := Subtype.ext hfix
  have h2' : (2 : 𝓞 L ⧸ Q) = 0 := by
    rw [← map_ofNat r 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h2
  apply mod_two h2' (r y) (by simpa using congrArg r hy)
  have h := congrArg r hfix'
  simp only [show (5:ℕ) = 1+1+1+1+1 from rfl, pow_succ σ, pow_zero, one_mul, mul_smul, hr, ← pow_mul] at h
  exact h

/-- Arithmetic Frobenius at 2 supplies a transposition by cubing.
Selmer irreducibility then forces S₅. -/
theorem selmer :
    let f := (X^5-X-1 : ℚ[X])
    Nonempty (f.Gal ≃* Perm (Fin 5)) ∧
    ∀ (E : Type*) [Field E] [Algebra ℚ E] (x : E), x^5-x-1 = 0 → x ∉ solvableByRad ℚ E := by
  classical
  intro f
  have hi : Irreducible f := X_pow_sub_X_sub_one_irreducible_rat (by decide)
  have hd : f.natDegree = 5 := by unfold f; compute_degree!
  let L := f.SplittingField
  have : NumberField L := NumberField.of_module_finite ℚ L
  have : Fact (f.map (algebraMap ℚ L)).Splits := ⟨SplittingField.splits f⟩
  have hcard : Fintype.card (f.rootSet L) = 5 :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  let ρ := galActionHom f L
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field hi.separable
  obtain ⟨σ, hσ⟩ := frob (L := L)
  let τ := restrict f L σ
  have hswap : (ρ τ ^ 3).IsSwap := by
    apply swap_cube _ hcard
    intro a ha
    rw [← map_pow, show τ = restrict f L σ from rfl, ← map_pow] at ha
    apply hσ a (by simpa [f] using (mem_rootSet.mp a.property).2)
    exact (galActionHom_restrict f L (σ^5) a).symm.trans (congrArg Subtype.val ha)
  have inj := galActionHom_injective f L
  have full : ρ.range = ⊤ := by
    refine subgroup_eq_top_of_swap_mem (by rw [hcard]; decide) ?_ ⟨τ^3, map_pow ρ τ 3⟩ hswap
    rw [hcard, show ρ = galActionHom f L from rfl, Fintype.card_eq_nat_card,
      Nat.card_congr (MonoidHom.ofInjective inj).toEquiv.symm]
    simpa [hd] using prime_degree_dvd_card hi (by rw [hd]; decide)
  let e := (MulEquiv.ofBijective ρ ⟨inj, MonoidHom.range_eq_top.mp full⟩).trans
    (Equiv.permCongrHom (Fintype.equivFinOfCardEq hcard))
  refine ⟨⟨e⟩, fun E _ _ x hx h => Equiv.Perm.not_isSolvable_fin_5 ?_⟩
  have := isSolvable_gal_of_irreducible h hi (by simpa [f] using hx)
  exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

/-- Permutations of a transcendence basis extend over the algebraic closure. -/
private theorem extend_basis {F ι : Type} [Field F] [Algebra F ℂ] (v : ι → ℂ)
    (hv : IsTranscendenceBasis F v) (π : Perm ι) :
    ∃ σ : ℂ ≃+* ℂ, (∀ a : F, σ (algebraMap F ℂ a) = algebraMap F ℂ a) ∧
      ∀ i, σ (v i) = v (π i) := by
  let A := Algebra.adjoin F (Set.range v)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let b := hv.1.aevalEquiv
  let e : A ≃ₐ[F] A := (b.symm.trans (MvPolynomial.renameEquiv F π)).trans b
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ e.toRingEquiv
  have he (a : A) : σ (algebraMap A ℂ a) = algebraMap A ℂ (e a) :=
    IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e.toRingEquiv a
  refine ⟨σ, fun a => ?_, fun i => ?_⟩
  · rw [IsScalarTower.algebraMap_apply F A ℂ a, he, e.commutes]
  · have hb (j) : algebraMap A ℂ (b (MvPolynomial.X j)) = v j := by
      exact (hv.1.algebraMap_aevalEquiv (MvPolynomial.X j)).trans (MvPolynomial.aeval_X _ _)
    rw [← hb i, he]
    simp only [e, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hb]

open Cardinal in
private theorem choose_five (S : Set ℂ) (hS : S.Countable) :
    ∃ x : Fin 5 → ℂ, Function.Injective x ∧ ∀ π : Perm (Fin 5),
      ∃ σ : ℂ ≃+* ℂ, (∀ s ∈ S, σ s = s) ∧ ∀ i, σ (x i) = x (π i) := by
  classical
  let F := IntermediateField.adjoin ℚ S
  have hf : #F ≤ ℵ₀ := (IntermediateField.cardinalMk_adjoin_le ℚ S).trans
    (sup_le (sup_le mk_le_aleph0 (le_aleph0_iff_set_countable.mpr hS)) le_rfl)
  obtain ⟨T, ht⟩ := exists_isTranscendenceBasis F ℂ
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have ht' : #ℂ = #T := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht hf aleph0_lt_mk
  have : Infinite T := by
    constructor
    intro h
    have htlt := mk_lt_aleph0 T
    rw [← ht'] at htlt
    exact (not_lt_of_ge (aleph0_lt_mk (α := ℂ)).le) htlt
  let j : Fin 5 ↪ T := (Fin.valEmbedding (n := 5)).trans (Infinite.natEmbedding T)
  refine ⟨fun i => (j i).val, Subtype.val_injective.comp j.injective, fun π => ?_⟩
  obtain ⟨σ, hσ, he⟩ := extend_basis _ ht (π.viaEmbedding j)
  refine ⟨σ, fun s hs => hσ ⟨s, IntermediateField.subset_adjoin ℚ S hs⟩, fun i => ?_⟩
  simpa only [viaEmbedding_apply] using he (j i)

private theorem unsolvable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] (x : Fin 5 → ℂ)
    (hx : Function.Injective x) (q : K[X]) (hdeg : q.natDegree = 5)
    (hπ : ∀ π : Perm (Fin 5), ∃ σ : Gal(ℂ/K), ∀ i, σ (x i) = x (π i))
    (i : Fin 5) (hi : aeval (x i) q = 0) : x i ∉ solvableByRad K ℂ := by
  classical
  intro h
  let m := minpoly K (x i)
  have hmin : Irreducible m := minpoly.irreducible (isIntegral_of_mem_solvableByRad h)
  have hd : m.natDegree ≤ 5 := by
    rw [← hdeg]
    exact natDegree_le_of_dvd (minpoly.dvd K (x i) hi) (fun he => by simp [he] at hdeg)
  have hroot (j) : x j ∈ m.rootSet ℂ := by
    obtain ⟨σ, hσ⟩ := hπ (swap i j)
    have he : σ (x i) = x j := by simpa using hσ i
    refine mem_rootSet.mpr ⟨hmin.ne_zero, ?_⟩
    rw [← he, aeval_algHom_apply, show aeval (x i) m = 0 from minpoly.aeval _ _, map_zero]
  let r : Fin 5 → m.rootSet ℂ := fun j => ⟨x j, hroot j⟩
  have hr : Function.Injective r := fun j k hjk => hx (congrArg Subtype.val hjk)
  have hcard : Fintype.card (Fin 5) = Fintype.card (m.rootSet ℂ) := by
    refine le_antisymm (Fintype.card_le_of_injective r hr) ?_
    rw [card_rootSet_eq_natDegree hmin.separable (IsAlgClosed.splits _), Fintype.card_fin]
    exact hd
  let e := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hr, hcard⟩)
  have : Fact (m.map (algebraMap K ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
  let ρ := galActionHom m ℂ
  have hsurj : Function.Surjective ρ := by
    intro τ
    obtain ⟨σ, hσ⟩ := hπ ((e.trans τ).trans e.symm)
    refine ⟨restrict m ℂ σ, ?_⟩
    apply Equiv.ext
    intro a
    obtain ⟨j, rfl⟩ := e.surjective a
    apply Subtype.ext
    rw [show ρ = galActionHom m ℂ from rfl, galActionHom_restrict]
    change σ (x j) = _
    rw [hσ]
    change (e (e.symm (τ (e j)))).val = _
    rw [e.apply_symm_apply]
  have := isSolvable_gal_minpoly h
  exact not_isSolvable_fin_5
    (Group.isSolvable_of_surjective (f := (Equiv.permCongrHom e.symm).toMonoidHom.comp ρ)
      ((Equiv.permCongrHom e.symm).surjective.comp hsurj))

/-- Even allowing any countably many fixed complex constants, some monic quintic
has no root obtainable by arithmetic and arbitrary nested radicals from those
constants and its coefficients. -/
theorem noFormula (S : Set ℂ) (hS : S.Countable) :
    ∃ f : ℂ[X], f.Monic ∧ f.natDegree = 5 ∧
      ∀ z, f.eval z = 0 →
        z ∉ solvableByRad (IntermediateField.adjoin ℚ (S ∪ Set.range f.coeff)) ℂ := by
  classical
  obtain ⟨x, hx, hp⟩ := choose_five S hS
  let f : ℂ[X] := ∏ i, (X-C (x i))
  have hd : f.natDegree = 5 := by simp [f, natDegree_finsetProd_X_sub_C_eq_card]
  let K := IntermediateField.adjoin ℚ (S ∪ Set.range f.coeff)
  have hf : f ∈ lifts (algebraMap K ℂ) := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, IntermediateField.subset_adjoin _ _ (Or.inr ⟨n, rfl⟩)⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts _).mp hf
  have hdeg : q.natDegree = 5 := by rw [← hq, natDegree_map] at hd; exact hd
  have hπ (π : Perm (Fin 5)) : ∃ σ : Gal(ℂ/K), ∀ i, σ (x i) = x (π i) := by
    obtain ⟨σ, hs, he⟩ := hp π
    have hmap : f.map σ.toRingHom = f := by
      simp only [f, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, RingEquiv.coe_toRingHom, he]
      exact Equiv.prod_comp π (fun i => X-C (x i))
    have hfix (a : ℂ) (ha : a ∈ K) : σ a = a := by
      induction ha using IntermediateField.adjoin_induction with
      | mem a ha =>
        rcases ha with ha | ⟨n, rfl⟩
        · exact hs a ha
        · rw [← show (f.map σ.toRingHom).coeff n = σ (f.coeff n) from coeff_map _ _, hmap]
      | algebraMap a => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb]
      | inv a _ ha => rw [map_inv₀, ha]
      | mul a b _ _ ha hb => rw [map_mul, ha, hb]
    have hsmul (a : K) (b : ℂ) : σ (a • b) = a • σ b := by
      change σ (a.val * b) = a.val * σ b
      rw [map_mul, hfix _ a.property]
    exact ⟨{ σ with map_smul' := hsmul }, he⟩
  refine ⟨f, monic_prod_X_sub_C _ _, hd, fun z hz => ?_⟩
  have hz' := hz
  simp only [f, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero] at hz'
  obtain ⟨i, _, rfl⟩ := hz'
  exact unsolvable x hx q hdeg hπ i (by rw [← eval_map_algebraMap, hq]; exact hz)

end Arche.Lessons.Astra.TreatisesNew.Quintic

import Arche.Lessons.Next.N3Equation.SharedD

/-! An irreducible polynomial whose group has no cycle of full length factors modulo every prime. -/

noncomputable section
namespace Arche.Lessons.Next.N3Equation.EverywhereReducible

open Polynomial Places PrimeShows SharedD

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Type*} [Field L] [Algebra ℚ L] {f : ℤ[X]}
  {α : ι → L}

/-- `σ` moves all roots in one cycle. -/
def IsFullCycle (α : ι → L) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∃ π : Equiv.Perm ι, (∀ i, σ (α i) = α (π i)) ∧ π.IsCycle ∧ π.supportFinset = Finset.univ

/-- `f` modulo `p` is a product of two polynomials that are not constant. -/
def FactorsMod (f : ℤ[X]) (p : ℕ) : Prop :=
  ∃ a b : (ZMod p)[X], 0 < a.natDegree ∧ 0 < b.natDegree ∧
    f.map (Int.castRingHom (ZMod p)) = a * b

omit [DecidableEq ι] in
lemma card_roots (h : IsRootList f α) : Fintype.card ι = f.natDegree := by
  rw [← h.monic.natDegree_map (Int.castRingHom L), h.prod,
    natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

/-! ### Step 1 -/

/-- If `f` modulo `p` is irreducible, the group contains a cycle of full length. -/
lemma full_cycle (h : IsRootList f α) (h2 : 2 ≤ f.natDegree) {p : ℕ} [Fact p.Prime]
    (irr : Irreducible (f.map (Int.castRingHom (ZMod p)))) : ∃ σ, IsFullCycle α σ := by
  obtain ⟨σ, π, hπ, -, ct⟩ := exists_auto_of_factors h p {f.map (Int.castRingHom (ZMod p))}
    (by simpa using ⟨h.monic.map _, irr⟩) (Multiset.nodup_singleton _) (Multiset.prod_singleton _)
  rw [Multiset.map_singleton, h.monic.natDegree_map, Multiset.filter_singleton, ite_eq_left h2] at ct
  have cyc : π.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by rw [ct]; rfl)
  refine ⟨σ, π, hπ, cyc, Finset.eq_univ_of_card _ ?_⟩
  rw [cyc.cycleType, Multiset.singleton_inj] at ct
  rw [ct, card_roots h]

lemma factors_of_no_cycle (h : IsRootList f α) (h2 : 2 ≤ f.natDegree)
    (no : ∀ σ, ¬ IsFullCycle α σ) (p : ℕ) [Fact p.Prime] : FactorsMod f p := by
  have mon : (f.map (Int.castRingHom (ZMod p))).Monic := h.monic.map _
  by_contra hf
  obtain ⟨σ, hσ⟩ := full_cycle h h2 (p := p) (by
    refine (mon.irreducible_iff_natDegree).mpr ⟨fun e => ?_, fun a b _ _ e => ?_⟩
    · have := h.monic.natDegree_map (Int.castRingHom (ZMod p))
      rw [e, natDegree_one] at this; omega
    · by_contra hab
      push Not at hab
      exact hf ⟨a, b, Nat.pos_of_ne_zero hab.1, Nat.pos_of_ne_zero hab.2, e.symm⟩)
  exact no σ hσ

/-! ### Step 2 -/

omit [DecidableEq ι] in
lemma permHom_eq (h : IsRootList f α) {σ : L ≃ₐ[ℚ] L} {π : Equiv.Perm ι}
    (hπ : ∀ i, σ (α i) = α (π i)) : permHom h σ = π :=
  Equiv.ext fun i => h.injective ((h.perm_spec σ i).symm.trans (hπ i))

/-- A cycle of length `4` has order `4`, so a group with `4` elements that contains it is cyclic. -/
lemma no_cycle_four (h : IsRootList f α) (h4 : f.natDegree = 4)
    (card : Nat.card (L ≃ₐ[ℚ] L) = 4) (nc : ¬ IsCyclic (L ≃ₐ[ℚ] L)) (σ : L ≃ₐ[ℚ] L) :
    ¬ IsFullCycle α σ := by
  rintro ⟨π, hπ, cyc, su⟩
  obtain ⟨_, _⟩ := h.isGalois
  refine nc (isCyclic_of_orderOf_eq_card σ ?_)
  rw [card, ← orderOf_injective _ (permHom_injective h), permHom_eq h hπ, cyc.orderOf, su,
    Finset.card_univ, card_roots h, h4]

/-- A subgroup of `S₄` with `12` elements is `A₄`: it has index `2`, so it contains all squares,
among them the cycles of length `3`, and these generate `A₄`. -/
lemma eq_alternating (hc : Fintype.card ι = 4) (H : Subgroup (Equiv.Perm ι))
    (hH : Nat.card H = 12) : H = alternatingGroup ι := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have cS : Nat.card (Equiv.Perm ι) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, hc]; rfl
  have idx : H.index = 2 := by
    have := H.card_mul_index
    rw [hH, cS] at this; omega
  have le : alternatingGroup ι ≤ H := by
    rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
    intro c hc3
    have h3 : c ^ 3 = 1 := by
      rw [← Equiv.Perm.IsThreeCycle.orderOf hc3]; exact pow_orderOf_eq_one c
    have : c = (c ^ 2) ^ 2 := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, h3, one_mul]
    rw [this]
    exact Subgroup.sq_mem_of_index_two idx _
  have cA : Nat.card (alternatingGroup ι) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, hc]; rfl
  exact (Subgroup.eq_of_le_of_card_ge le (by rw [hH, cA])).symm

/-- A cycle of length `4` is odd, so a group with `12` elements does not contain it. -/
lemma no_cycle_twelve (h : IsRootList f α) (h4 : f.natDegree = 4)
    (card : Nat.card (L ≃ₐ[ℚ] L) = 12) (σ : L ≃ₐ[ℚ] L) : ¬ IsFullCycle α σ := by
  rintro ⟨π, hπ, cyc, su⟩
  have hc : Fintype.card ι = 4 := (card_roots h).trans h4
  have hr : Nat.card (permHom h).range = 12 := by
    rw [← card]
    exact (Nat.card_congr (MonoidHom.ofInjective (permHom_injective h)).toEquiv).symm
  have mem : π ∈ (permHom h).range := ⟨σ, permHom_eq h hπ⟩
  rw [eq_alternating hc _ hr, Equiv.Perm.mem_alternatingGroup, cyc.sign, su, Finset.card_univ,
    hc] at mem
  exact absurd mem (by decide)

/-- The complex roots of an irreducible polynomial are different, so the setting exists. -/
lemma exists_setting (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom ℚ))) {n : ℕ}
    (hn : f.natDegree = n) :
    ∃ β : Fin n → ℂ, IsRootList f (inField β) := by
  obtain ⟨β, inj, hβ⟩ := exists_complex_roots mon irr.separable hn
  exact ⟨β, isRootList_complex inj hβ⟩

/-- `fld.equation.everywhere-reducible.proof`. The first part gives the different complex roots
`β` of `f`. The others hold for every field `L` that the different roots `α` of `f` generate. -/
theorem everywhere_reducible :
    (∀ f : ℤ[X], f.Monic → Irreducible (f.map (Int.castRingHom ℚ)) →
      ∃ β : Fin f.natDegree → ℂ, IsRootList f (inField β)) ∧
    (∀ (f : ℤ[X]) (α : ι → L), IsRootList f α → 2 ≤ f.natDegree →
      Irreducible (f.map (Int.castRingHom ℚ)) →
      (∀ σ : L ≃ₐ[ℚ] L, ¬ IsFullCycle α σ) → ∀ p : ℕ, p.Prime → FactorsMod f p) ∧
    -- the quartics
    (∀ (f : ℤ[X]) (α : ι → L), IsRootList f α → f.natDegree = 4 →
      Irreducible (f.map (Int.castRingHom ℚ)) →
      (Nat.card (L ≃ₐ[ℚ] L) = 12 ∨ Nat.card (L ≃ₐ[ℚ] L) = 4 ∧ ¬ IsCyclic (L ≃ₐ[ℚ] L)) →
      (∀ σ : L ≃ₐ[ℚ] L, ¬ IsFullCycle α σ) ∧ ∀ p : ℕ, p.Prime → FactorsMod f p) ∧
    -- the two examples
    (∀ p : ℕ, p.Prime → FactorsMod (X ^ 4 + 1) p ∧ FactorsMod (X ^ 4 + 8 * X + 12) p) := by
  refine ⟨fun f mon irr => exists_setting mon irr rfl, fun f α h h2 _ no p hp => ?_,
    fun f α h h4 _ hG => ?_, fun p hp => ?_⟩
  · have := Fact.mk hp
    exact factors_of_no_cycle h h2 no p
  · have no : ∀ σ : L ≃ₐ[ℚ] L, ¬ IsFullCycle α σ := by
      rcases hG with c | ⟨c, nc⟩
      · exact no_cycle_twelve h h4 c
      · exact no_cycle_four h h4 c nc
    refine ⟨no, fun p hp => ?_⟩
    have := Fact.mk hp
    exact factors_of_no_cycle h (by omega) no p
  · have := Fact.mk hp
    constructor
    · obtain ⟨β, h⟩ := exists_setting (quartic_monic 0 1) irreducible_one (quartic_natDegree 0 1)
      obtain ⟨c, nc⟩ := group_one h 0
      have := factors_of_no_cycle h (by rw [quartic_natDegree]; norm_num)
        (no_cycle_four h (quartic_natDegree 0 1) c nc) p
      simpa [quartic] using this
    · obtain ⟨β, h⟩ := exists_setting (quartic_monic 8 12) irreducible_twelve
        (quartic_natDegree 8 12)
      have := factors_of_no_cycle h (by rw [quartic_natDegree]; norm_num)
        (no_cycle_twelve h (quartic_natDegree 8 12) (group_twelve h)) p
      simpa [quartic] using this

end Arche.Lessons.Next.N3Equation.EverywhereReducible

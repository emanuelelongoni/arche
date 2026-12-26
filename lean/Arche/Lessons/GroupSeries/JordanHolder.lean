import Arche.Lessons.GroupSeries.UnrefinableSeries
import Arche.Lessons.GroupSeries.SchreierRefinement
import Arche.Lessons.GroupSeries.OperatorJordanHolder

/-!
The Jordan–Hölder theorem for arbitrary groups with a composition series, with four proofs: by
equivalent refinements, by the diamond of two maximal normal subgroups with induction on the length
or (for finite groups) on the order, and by cutting one series by the first term of the other.
-/

namespace Arche.Lessons.GroupSeries.JordanHolder

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.UnrefinableSeries

universe u

section Claim

variable {G G' : Type u} [Group G] [Group G']

/-- The number of indices `i` for which the factor `Gᵢ / Gᵢ₊₁` of `S` is isomorphic to `Q`. -/
noncomputable def multiplicity (S : Series G) (Q : Type u) [Group Q] : ℕ :=
  Nat.card {i : Fin S.length //
    FactorHas (fun R _ => Nonempty (R ≃* Q)) (S.term i.castSucc) (S.term i.succ)}

/-- grp.series.jordan-holder: the claim of the theorem for two composition series of `G`, with the
way of counting the factors. -/
structure Claim (S T : Series G) : Prop where
  /-- The two lengths agree. -/
  length_eq : S.length = T.length
  /-- A bijection of the indices matches isomorphic factors. -/
  equivalent : S.Equivalent T
  /-- No term is repeated, so that every factor is non-trivial. -/
  strict : S.Strict ∧ T.Strict
  /-- Each group occurs equally often among the factors of both series. -/
  multiplicity_eq : ∀ (Q : Type u) [Group Q], multiplicity S Q = multiplicity T Q

theorem multiplicity_of_equivalent {S : Series G} {T : Series G'} (h : S.Equivalent T)
    (Q : Type u) [Group Q] : multiplicity S Q = multiplicity T Q := by
  obtain ⟨σ, h⟩ := h
  refine Nat.card_congr (σ.subtypeEquiv fun i => ?_)
  have hP : ∀ (A B : Type u) [Group A] [Group B], Nonempty (A ≃* B) → Nonempty (A ≃* Q) →
      Nonempty (B ≃* Q) := fun A B _ _ ⟨e⟩ ⟨f⟩ => ⟨e.symm.trans f⟩
  exact ⟨factorHas_of_iso hP (h i), factorHas_of_iso hP (factorIso_symm (h i))⟩

theorem claim_of_equivalent {S T : Series G} (hS : S.IsComposition) (hT : T.IsComposition)
    (h : S.Equivalent T) : Claim S T :=
  ⟨length_eq_of_equivalent h, h, ⟨strict_of_isComposition hS, strict_of_isComposition hT⟩,
    fun Q _ => multiplicity_of_equivalent h Q⟩

/-- Two maps from finite sets with fibres of the same sizes differ by a bijection. -/
theorem exists_equiv_of_fibres {α β γ : Type*} [Finite α] [Finite β] (f : α → γ) (g : β → γ)
    (h : ∀ c, Nat.card {a // f a = c} = Nat.card {b // g b = c}) : ∃ σ : α ≃ β, ∀ a, g (σ a) = f a := by
  let e : ∀ c, {a // f a = c} ≃ {b // g b = c} := fun c => (Finite.card_eq.1 (h c)).some
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)), fun a => ?_⟩
  exact (e (f a) ⟨a, rfl⟩).2

/-- Groups, up to isomorphism. -/
def isoSetoid : Setoid (Σ Q : Type u, Group Q) where
  r A B := letI := A.2; letI := B.2; Nonempty (A.1 ≃* B.1)
  iseqv := ⟨fun A => letI := A.2; ⟨MulEquiv.refl _⟩,
    fun {A B} ⟨e⟩ => letI := A.2; letI := B.2; ⟨e.symm⟩,
    fun {A B C} ⟨e⟩ ⟨f⟩ => letI := A.2; letI := B.2; letI := C.2; ⟨e.trans f⟩⟩

/-- grp.series.jordan-holder, how the factors are counted: if each simple group occurs equally often
among the factors of two composition series, then the series are equivalent. The series may belong to
two groups. -/
theorem equivalent_of_multiplicity {S : Series G} {T : Series G'} (hS : S.IsComposition)
    (hT : T.IsComposition)
    (h : ∀ (Q : Type u) [Group Q], IsSimpleGroup Q → multiplicity S Q = multiplicity T Q) :
    S.Equivalent T := by
  have nS := isSubnormal_of_factorsHave hS
  have nT := isSubnormal_of_factorsHave hT
  let f : Fin S.length → Quotient isoSetoid.{u} := fun i =>
    haveI := nS i; Quotient.mk _ ⟨Factor (S.term i.castSucc) (S.term i.succ), inferInstance⟩
  let g : Fin T.length → Quotient isoSetoid.{u} := fun i =>
    haveI := nT i; Quotient.mk _ ⟨Factor (T.term i.castSucc) (T.term i.succ), inferInstance⟩
  have hf : ∀ i (Q : Type u) (_ : Group Q), f i = Quotient.mk _ ⟨Q, inferInstance⟩ ↔
      FactorHas (fun R _ => Nonempty (R ≃* Q)) (S.term i.castSucc) (S.term i.succ) := fun i Q _ =>
    Quotient.eq.trans ⟨fun e => ⟨nS i, e⟩, fun ⟨_, e⟩ => e⟩
  have hg : ∀ i (Q : Type u) (_ : Group Q), g i = Quotient.mk _ ⟨Q, inferInstance⟩ ↔
      FactorHas (fun R _ => Nonempty (R ≃* Q)) (T.term i.castSucc) (T.term i.succ) := fun i Q _ =>
    Quotient.eq.trans ⟨fun e => ⟨nT i, e⟩, fun ⟨_, e⟩ => e⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_of_fibres f g fun c => by
    obtain ⟨⟨Q, _⟩, rfl⟩ := Quotient.exists_rep c
    by_cases hQ : IsSimpleGroup Q
    · have := h Q hQ
      rw [multiplicity, multiplicity] at this
      rwa [Nat.card_congr (Equiv.subtypeEquivRight fun i => hf i Q _),
        Nat.card_congr (Equiv.subtypeEquivRight fun i => hg i Q _)]
    · have e1 : IsEmpty {a // f a = Quotient.mk _ ⟨Q, inferInstance⟩} := ⟨fun ⟨i, hi⟩ => by
        obtain ⟨_, e⟩ := (hf i Q _).1 hi
        obtain ⟨_, s⟩ := hS i
        exact hQ (isSimpleGroup_invariant _ _ e s)⟩
      have e2 : IsEmpty {a // g a = Quotient.mk _ ⟨Q, inferInstance⟩} := ⟨fun ⟨i, hi⟩ => by
        obtain ⟨_, e⟩ := (hg i Q _).1 hi
        obtain ⟨_, s⟩ := hT i
        exact hQ (isSimpleGroup_invariant _ _ e s)⟩
      rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  refine ⟨σ, fun i => ?_⟩
  have := nT (σ i)
  obtain ⟨a, e⟩ := (hf i _ _).1 (hσ i).symm
  exact ⟨a, nT (σ i), e⟩

end Claim

section Common

variable {G : Type u} [Group G]

/-- A composition series of the trivial group has length `0`. -/
theorem length_eq_zero [Subsingleton G] {S : Series G} (hS : S.IsComposition) : S.length = 0 := by
  by_contra h
  exact strict_iff.1 (strict_of_isComposition hS) 0 (by omega) (Subsingleton.elim _ _)

theorem subsingleton_of_length {S : Series G} (h : S.length = 0) : Subsingleton G := by
  have : (⊤ : Subgroup G) = ⊥ := by rw [← tm_zero S, tm_of_le S h.le]
  exact Subgroup.subsingleton_iff.1 (subsingleton_of_bot_eq_top this.symm)

theorem equivalent_of_subsingleton [Subsingleton G] {S T : Series G} (hS : S.IsComposition)
    (hT : T.IsComposition) : S.Equivalent T :=
  ⟨finCongr ((length_eq_zero hS).trans (length_eq_zero hT).symm),
    fun i => absurd i.2 (by have := length_eq_zero hS; omega)⟩

/-- `equivalent_of_param`, with the positions as natural numbers. -/
theorem equivalent_of_positions {G' : Type u} [Group G'] {ι : Type*} {S : Series G}
    {T : Series G'} {n m : ℕ} (hn : S.length = n) (hm : T.length = m) (e : ι ≃ Fin n)
    (e' : ι ≃ Fin m) (h : ∀ x (i j : ℕ), (e x : ℕ) = i → (e' x : ℕ) = j →
      FactorIso (tm S i) (tm S (i + 1)) (tm T j) (tm T (j + 1))) : S.Equivalent T := by
  subst hn hm
  exact equivalent_of_param e e' fun x => h x _ _ rfl rfl

theorem tm_addTop_one {M : Subgroup G} (A : Series M) : tm (addTop A) 1 = M := by
  rw [tm_addTop_succ, tm_zero, ← MonoidHom.range_eq_map, M.range_subtype]

/-- A composition series `S` of a non-trivial group is `G > M` followed by a composition series of
`M`, where `M` is normal and `G / M` is simple. -/
theorem exists_addTop {S : Series G} (hS : S.IsComposition) (h : S.length ≠ 0) :
    ∃ (M : Subgroup G) (_ : M.Normal) (A : Series M), A.IsComposition ∧
      FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ M ∧ S = addTop A := by
  have h0 := factorsHave_iff.1 hS 0 (by omega)
  rw [tm_zero] at h0
  refine ⟨tm S 1, ⟨fun k hk g => normalIn_iff.1 h0.1 g trivial k hk trivial⟩, tail S,
    tail_isComposition hS, h0, series_ext ?_ fun i _ => ?_⟩
  · change S.length = S.length - 1 + 1; omega
  · rcases i with _ | i
    · rw [tm_zero, tm_zero]
    · rw [tm_addTop_succ, tm_tail, Subgroup.subgroupOf_map_subtype,
        inf_eq_left.2 (tm_antitone S (by omega))]

/-- Adding a common top factor to equivalent series. -/
theorem addTop_equivalent {M : Subgroup G} [M.Normal] {A B : Series M} (hA : A.IsSubnormal)
    (hB : B.IsSubnormal) (h : A.Equivalent B) : (addTop A).Equivalent (addTop B) := by
  obtain ⟨τ, h⟩ := h
  refine equivalent_of_positions (S := addTop A) (T := addTop B) rfl rfl
    (finSuccEquiv A.length).symm ((Equiv.optionCongr τ).trans (finSuccEquiv B.length).symm) ?_
  rintro (_ | i) _ _ rfl rfl
  · exact factorIso_trans (addTop_factor_zero A) (factorIso_symm (addTop_factor_zero B))
  · have := h i
    simp only [term_succ, term_castSucc] at this
    exact factorIso_trans (addTop_factor_succ hA i.2)
      (factorIso_trans this (factorIso_symm (addTop_factor_succ hB (τ i).2)))

end Common

section Refinements

variable {G : Type u} [Group G]

/-- A subnormal refinement of a composition series only repeats its terms: without the repetitions
it is that series. -/
theorem reduced_eq {S S' : Series G} (hS : S.IsComposition) (hS' : S'.IsSubnormal)
    (h : S'.Refines S) : reduced S' = S := by
  have hs := strict_of_isComposition hS
  have no := (isComposition_iff_unrefinable S (isSubnormal_of_factorsHave hS) hs).1 hS
  -- `S'` is not a proper refinement, so each of its terms is a term of `S`
  have key : ∀ k, ∃ i, S'.term k = S.term i := fun k => by
    by_contra hc
    exact no ⟨S', hS', h, k, fun i e => hc ⟨i, e⟩⟩
  refine OperatorJordanHolder.eq_of_refines (reduced_refines hs h)
    (refines_of_strict (reduced_strict S') hs fun k => ?_)
  obtain ⟨e, he⟩ := exists_jumps_eq S' k
  obtain ⟨i, hi⟩ := key ⟨min e S'.length, by omega⟩
  refine ⟨i, ?_⟩
  rw [← hi, ← tm_val, ← he (Nat.le_of_lt_succ k.2), tm_reduced_jumps]
  rfl

/-- grp.series.jordan-holder.proof-equivalent-refinements-of-unrefinable-series -/
theorem by_refinements (S T : Series G) (hS : S.IsComposition) (hT : T.IsComposition) :
    Claim S T := by
  refine claim_of_equivalent hS hT ?_
  rcases subsingleton_or_nontrivial G with _ | _
  · exact equivalent_of_subsingleton hS hT
  · obtain ⟨S', T', h1, h2, h3, h4, h5⟩ := (SchreierRefinement.schreier_by_grid S T
      (isSubnormal_of_factorsHave hS) (isSubnormal_of_factorsHave hT)
      (SchreierRefinement.one_le_length S) (SchreierRefinement.one_le_length T)).1
    have := reduced_equivalent h5
    rwa [reduced_eq hS h1 h3, reduced_eq hT h2 h4] at this

end Refinements

section Cut

variable {G : Type u} [Group G]

/-- The series `GᵢN / N` of `G / N`. -/
abbrev quotientSeries (S : Series G) (N : Subgroup G) [N.Normal] : Series (G ⧸ N) :=
  image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- x.grp.series.composition-series.13, part (a): each factor of a composition series survives on
exactly one side, in `N` or in `G / N`. -/
theorem cut {S : Series G} (hS : S.IsComposition) (N : Subgroup G) [N.Normal] {i : ℕ}
    (hi : i < S.length) :
    (tm (restrict S N) (i + 1) ≠ tm (restrict S N) i ∧
      FactorIso (tm (restrict S N) i) (tm (restrict S N) (i + 1)) (tm S i) (tm S (i + 1)) ∧
      tm (quotientSeries S N) (i + 1) = tm (quotientSeries S N) i) ∨
    (tm (quotientSeries S N) (i + 1) ≠ tm (quotientSeries S N) i ∧
      FactorIso (tm (quotientSeries S N) i) (tm (quotientSeries S N) (i + 1)) (tm S i)
        (tm S (i + 1)) ∧
      tm (restrict S N) (i + 1) = tm (restrict S N) i) := by
  have hs := isSubnormal_of_factorsHave hS
  have hle := tm_antitone S i.le_succ
  obtain ⟨hn, hlt, hX⟩ := (factorHas_isSimpleGroup_iff hle).1 (factorsHave_iff.1 hS i hi)
  have c := InducedSeries.induced_by_isomorphism_theorems S hs
  have h1 := (c.subgroup_factor N i hi).2.2.1
  have h2 := factorIso_trans (c.quotient_factor N i hi).1 (c.quotient_factor N i hi).2.1
  have hN := h2.2.1
  rw [sup_comm] at h1
  rcases hX _ le_sup_left (sup_le hle inf_le_left) hN with e | e
  · rw [e] at h1 h2
    refine .inr ⟨fun h => hlt.not_ge ((factorIso_le_iff h2).1 h.ge), h2, ?_⟩
    exact le_antisymm (tm_antitone _ i.le_succ) ((factorIso_le_iff h1).2 le_rfl)
  · rw [e] at h1 h2
    refine .inl ⟨fun h => hlt.not_ge ((factorIso_le_iff h1).1 h.ge), h1, ?_⟩
    exact le_antisymm (tm_antitone _ i.le_succ) ((factorIso_le_iff h2).2 le_rfl)

/-- Deleting the repeated terms of a series whose other factors are simple. -/
theorem reduced_isComposition {U : Series G} (h : ∀ i < U.length, tm U (i + 1) ≠ tm U i →
    FactorHas (fun Q _ => IsSimpleGroup Q) (tm U i) (tm U (i + 1))) :
    (reduced U).IsComposition := factorsHave_iff.2 fun k hk => by
  obtain ⟨e, he⟩ := exists_reduced_pos U
  rw [(he ⟨k, hk⟩).1, (he ⟨k, hk⟩).2]
  exact h _ (e ⟨k, hk⟩).1.2 (e ⟨k, hk⟩).2

/-- x.grp.series.composition-series.13, part (b), for `N`. -/
theorem restrict_isComposition {S : Series G} (hS : S.IsComposition) (N : Subgroup G) [N.Normal] :
    (reduced (restrict S N)).IsComposition := reduced_isComposition fun i hi h => by
  rcases cut hS N hi with ⟨_, e, _⟩ | ⟨_, _, e⟩
  · exact factorHas_of_iso isSimpleGroup_invariant (factorIso_symm e) (factorsHave_iff.1 hS i hi)
  · exact absurd e h

/-- x.grp.series.composition-series.13, part (b), for `G / N`. -/
theorem quotient_isComposition {S : Series G} (hS : S.IsComposition) (N : Subgroup G) [N.Normal] :
    (reduced (quotientSeries S N)).IsComposition := reduced_isComposition fun i hi h => by
  rcases cut hS N hi with ⟨_, _, e⟩ | ⟨_, e, _⟩
  · exact absurd e h
  · exact factorHas_of_iso isSimpleGroup_invariant (factorIso_symm e) (factorsHave_iff.1 hS i hi)

/-- A simple group `Q` has only the composition series `Q > 1`. -/
theorem length_of_simple [IsSimpleGroup G] {U : Series G} (hU : U.IsComposition) :
    U.length = 1 := by
  have hs := strict_of_isComposition hU
  have h1 := SchreierRefinement.one_le_length U
  have hn := (factorsHave_iff.1 hU 0 h1).1
  rw [tm_zero] at hn
  have hK : (tm U 1).Normal := ⟨fun k hk g => normalIn_iff.1 hn g trivial k hk trivial⟩
  have hK' : tm U 1 = ⊥ := hK.eq_bot_or_eq_top.resolve_right fun h =>
    strict_iff.1 hs 0 h1 (h.trans (tm_zero U).symm)
  by_contra h
  exact not_lt_bot (hK' ▸ tm_lt_of_strict hs (show 1 < 2 by omega) (by omega))

theorem cut_induction (n : ℕ) : ∀ (G : Type u) [Group G] (S T : Series G), S.length = n →
    S.IsComposition → T.IsComposition → S.Equivalent T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ S T hn hS hT
    rcases subsingleton_or_nontrivial G with _ | _
    · exact equivalent_of_subsingleton hS hT
    have := SchreierRefinement.one_le_length T
    obtain ⟨N, _, B, hB, hN, rfl⟩ := exists_addTop hT (by omega)
    have hsimple : IsSimpleGroup (G ⧸ N) :=
      isSimpleGroup_invariant _ _ (factor_top_equiv N) hN.2
    -- exactly one index is in the second case
    obtain ⟨q, _⟩ := exists_reduced_pos (quotientSeries S N)
    have hq := length_of_simple (quotient_isComposition hS N)
    let i₀ : Fin S.length := (q ⟨0, by omega⟩).1
    have hi₀ : tm (quotientSeries S N) (i₀ + 1) ≠ tm (quotientSeries S N) i₀ :=
      (q ⟨0, by omega⟩).2
    have huniq : ∀ i : Fin S.length, tm (quotientSeries S N) (i + 1) ≠ tm (quotientSeries S N) i →
        i = i₀ := fun i hi => by
      obtain ⟨k, hk⟩ := q.surjective ⟨i, hi⟩
      obtain rfl : k = ⟨0, by omega⟩ := Fin.ext (by have := k.2; omega)
      exact (congrArg Subtype.val hk).symm
    have h0 : FactorIso (tm S i₀) (tm S (i₀ + 1)) (⊤ : Subgroup G) N := by
      have e : FactorIso (⊤ : Subgroup (G ⧸ N)) ⊥ (tm S i₀) (tm S (i₀ + 1)) := by
        rcases cut hS N i₀.2 with ⟨_, _, e⟩ | ⟨_, e, _⟩
        · exact absurd e hi₀
        · -- the two terms are the terms `G/N` and `1` of the reduced series
          obtain ⟨q', hq'⟩ := exists_reduced_pos (quotientSeries S N)
          obtain ⟨k, hk⟩ := q'.surjective ⟨i₀, hi₀⟩
          obtain ⟨a, b⟩ := hq' k
          rw [hk] at a b
          have hk0 : (k : ℕ) = 0 := by have := k.2; omega
          rw [hk0, tm_zero] at a
          rw [hk0, zero_add, tm_of_le _ (by omega)] at b
          rwa [← a, ← b] at e
      have := addTop_factor_zero (N := N) B
      rw [tm_zero, tm_addTop_one] at this
      exact factorIso_symm (factorIso_trans this e)
    -- the other indices are in the first case
    obtain ⟨p, hp⟩ := exists_reduced_pos (restrict S N)
    let f : Option (Fin (reduced (restrict S N)).length) → Fin S.length :=
      fun x => x.elim i₀ fun k => (p k).1
    have hf : Function.Bijective f := by
      have h1 : tm (restrict S N) (i₀ + 1) = tm (restrict S N) i₀ := by
        rcases cut hS N i₀.2 with ⟨_, _, e⟩ | ⟨_, _, e⟩
        · exact absurd e hi₀
        · exact e
      constructor
      · rintro (_ | a) (_ | b) hab
        · rfl
        · exact absurd h1 ((show i₀ = (p b).1 from hab) ▸ (p b).2)
        · exact absurd h1 ((show i₀ = (p a).1 from hab.symm) ▸ (p a).2)
        · exact congrArg some (p.injective (Subtype.ext hab))
      · intro i
        rcases cut hS N i.2 with ⟨h, _⟩ | ⟨h, _⟩
        · obtain ⟨k, hk⟩ := p.surjective ⟨i, h⟩
          exact ⟨some k, congrArg Subtype.val hk⟩
        · exact ⟨none, (huniq i h).symm⟩
    have hlen : (reduced (restrict S N)).length < n := by
      have := Fintype.card_congr (Equiv.ofBijective f hf)
      simp only [Fintype.card_option, Fintype.card_fin] at this
      omega
    obtain ⟨τ, hτ⟩ := ih _ hlen N _ B rfl (restrict_isComposition hS N) hB
    refine equivalent_of_positions (T := addTop B) rfl rfl (Equiv.ofBijective f hf)
      ((Equiv.optionCongr τ).trans (finSuccEquiv B.length).symm) ?_
    rintro (_ | k) _ _ rfl rfl
    · have e : FactorIso (tm S i₀) (tm S (i₀ + 1)) (tm (addTop B) 0) (tm (addTop B) (0 + 1)) := by
        rw [tm_zero, zero_add, tm_addTop_one]; exact h0
      exact e
    · have e := hτ k
      simp only [term_succ, term_castSucc] at e
      rw [(hp k).1, (hp k).2] at e
      have e' : FactorIso (tm S (p k).1) (tm S ((p k).1 + 1)) (tm (restrict S N) (p k).1)
          (tm (restrict S N) ((p k).1 + 1)) := by
        rcases cut hS N (p k).1.2 with ⟨_, e', _⟩ | ⟨_, _, e'⟩
        · exact factorIso_symm e'
        · exact absurd e' (p k).2
      exact factorIso_trans e' (factorIso_trans e (factorIso_symm
        (addTop_factor_succ (isSubnormal_of_factorsHave hB) (τ k).2)))

/-- grp.series.jordan-holder.proof-cut-one-series-by-the-others-first-term -/
theorem by_cutting (S T : Series G) (hS : S.IsComposition) (hT : T.IsComposition) : Claim S T :=
  claim_of_equivalent hS hT (cut_induction _ G S T rfl hS hT)

end Cut

section Diamond

variable {G : Type u} [Group G]

/-- `M ∩ N`, as a subgroup of `M` and as a subgroup of `N`. -/
def meetEquiv (M N : Subgroup G) : N.subgroupOf M ≃* M.subgroupOf N where
  toFun x := ⟨⟨x, x.2⟩, x.1.2⟩
  invFun x := ⟨⟨x, x.2⟩, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Different `M` and `N` with simple quotients generate `G`. -/
theorem sup_eq_top {M N : Subgroup G} [M.Normal] [N.Normal]
    (hM : FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ M)
    (hN : FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ N) (hne : M ≠ N) : M ⊔ N = ⊤ := by
  obtain ⟨_, h1, h1'⟩ := (factorHas_isSimpleGroup_iff le_top).1 hM
  obtain ⟨_, _, h2'⟩ := (factorHas_isSimpleGroup_iff le_top).1 hN
  refine (h1' (M ⊔ N) le_sup_left le_top (normal_of_normal inferInstance)).resolve_left fun h => ?_
  rcases h2' M (sup_eq_left.1 h) le_top hM.1 with h | h
  · exact hne h
  · exact h1.ne h

/-- One side of the diamond: `N / (M ∩ N) ≅ G / M`, if `MN = G`. -/
theorem side {M N : Subgroup G} [M.Normal] (h : M ⊔ N = ⊤) :
    FactorIso (⊤ : Subgroup N) (M.subgroupOf N) (⊤ : Subgroup G) M := by
  have h1 := factorIso_second (H := ⊤) (K := M) (L := N) (normal_of_normal inferInstance) le_top
    le_top h.ge
  have h2 := factorIso_subgroupOf (A := N) le_rfl h1.1
  rw [Subgroup.subgroupOf_self, Subgroup.inf_subgroupOf_left] at h2
  exact factorIso_trans h2 h1

/-- The series `G > M > D > ⋯` and `G > N > D > ⋯`, with the same series below `D = M ∩ N`, are
equivalent: the first two factors change places. -/
theorem swap {M N : Subgroup G} [M.Normal] [N.Normal] (h : M ⊔ N = ⊤)
    {R : Series (N.subgroupOf M)} (hR : R.IsSubnormal) :
    (addTop (addTop R)).Equivalent (addTop (addTop (transport R (meetEquiv M N)))) := by
  have hR' : (transport R (meetEquiv M N)).IsSubnormal := image_isSubnormal hR _
  have second : ∀ {M N : Subgroup G} [M.Normal] [N.Normal] {R : Series (N.subgroupOf M)},
      R.IsSubnormal → N ⊔ M = ⊤ →
      FactorIso (tm (addTop (addTop R)) 1) (tm (addTop (addTop R)) (1 + 1)) (⊤ : Subgroup G) N :=
    fun {M N _ _ R} hR h => by
      have e := addTop_factor_succ (addTop_isSubnormal hR) (i := 0) (Nat.succ_pos _)
      rw [tm_zero] at e
      change FactorIso (tm (addTop (addTop R)) 1) (tm (addTop (addTop R)) (1 + 1)) _
        (tm (addTop R) 1) at e
      rw [tm_addTop_one R] at e
      exact factorIso_trans e (side h)
  refine equivalent_of_positions (n := R.length + 2) (m := R.length + 2) (S := addTop (addTop R))
    (T := addTop (addTop (transport R (meetEquiv M N)))) rfl rfl
    (Equiv.refl (Fin (R.length + 2))) (Equiv.swap (0 : Fin (R.length + 2)) 1) fun i => ?_
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · intro _ _ h1 h2
    rw [Equiv.swap_apply_left] at h2
    subst h1 h2
    have e := factorIso_symm (second hR' h)
    change FactorIso (tm (addTop (addTop R)) 0) (tm (addTop (addTop R)) 1) _ _
    rw [tm_zero, tm_addTop_one]; exact e
  · intro _ _ h1 h2
    rw [show (Fin.succ 0 : Fin (R.length + 2)) = 1 from rfl, Equiv.swap_apply_right] at h2
    subst h1 h2
    have e := second hR (sup_comm M N ▸ h)
    change FactorIso (tm (addTop (addTop R)) 1) (tm (addTop (addTop R)) (1 + 1))
      (tm (addTop (addTop (transport R (meetEquiv M N)))) 0)
      (tm (addTop (addTop (transport R (meetEquiv M N)))) 1)
    rw [tm_zero, tm_addTop_one (addTop (transport R (meetEquiv M N)))]; exact e
  · intro _ _ h1 h2
    have hs : Equiv.swap (0 : Fin (R.length + 2)) 1 i.succ.succ = i.succ.succ :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))
    rw [hs] at h2
    subst h1 h2
    have hi : (i : ℕ) < R.length := i.2
    have low : ∀ {M N : Subgroup G} [M.Normal] [N.Normal] {R : Series (N.subgroupOf M)},
        R.IsSubnormal → (i : ℕ) < R.length → FactorIso (tm (addTop (addTop R)) (i + 1 + 1))
          (tm (addTop (addTop R)) (i + 1 + 1 + 1)) (tm R i) (tm R (i + 1)) :=
      fun {M N _ _ R} hR hi => factorIso_trans
        (addTop_factor_succ (addTop_isSubnormal hR) (Nat.succ_lt_succ hi)) (addTop_factor_succ hR hi)
    exact factorIso_trans (low hR hi) (factorIso_trans (transport_factor hR (meetEquiv M N) hi)
      (factorIso_symm (low hR' hi)))

/-- The composition series `M > D > ⋯` and `N > D > ⋯` of the two sides. -/
theorem sides_isComposition {M N : Subgroup G} [M.Normal] [N.Normal]
    (hM : FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ M)
    (hN : FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ N) (hne : M ≠ N)
    {R : Series (N.subgroupOf M)} (hR : R.IsComposition) : (addTop R).IsComposition ∧
      (addTop (transport R (meetEquiv M N))).IsComposition :=
  ⟨addTop_isComposition (factorHas_of_iso isSimpleGroup_invariant
      (factorIso_symm (side (sup_eq_top hN hM hne.symm))) hN) hR,
    addTop_isComposition (factorHas_of_iso isSimpleGroup_invariant
      (factorIso_symm (side (sup_eq_top hM hN hne))) hM)
      (transport_factorsHave isSimpleGroup_invariant hR _)⟩

/-- The passage from `S = (G > M > ⋯)` through `S'` and `T'` to `T = (G > N > ⋯)`. -/
theorem through_diamond {M N : Subgroup G} [M.Normal] [N.Normal]
    (hM : FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ M)
    (hN : FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ N) (hne : M ≠ N) {A : Series M} {B : Series N}
    (hA : A.IsComposition) (hB : B.IsComposition) {R : Series (N.subgroupOf M)}
    (hR : R.IsComposition) (h1 : A.Equivalent (addTop R))
    (h2 : (addTop (transport R (meetEquiv M N))).Equivalent B) :
    (addTop A).Equivalent (addTop B) := by
  obtain ⟨c1, c2⟩ := sides_isComposition hM hN hne hR
  exact equivalent_trans (equivalent_trans
    (addTop_equivalent (isSubnormal_of_factorsHave hA) (isSubnormal_of_factorsHave c1) h1)
    (swap (sup_eq_top hM hN hne) (isSubnormal_of_factorsHave hR)))
    (addTop_equivalent (isSubnormal_of_factorsHave c2) (isSubnormal_of_factorsHave hB) h2)

/-- The statement `P(n)`, about every group at once, by induction on the length `n` of `S`. -/
theorem length_induction (n : ℕ) : ∀ (G : Type u) [Group G] (S T : Series G), S.length = n →
    S.IsComposition → T.IsComposition → S.Equivalent T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ S T hn hS hT
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have := subsingleton_of_length (hn.trans h0)
      exact equivalent_of_subsingleton hS hT
    have hT0 : T.length ≠ 0 := fun h => by
      have := subsingleton_of_length h
      have := length_eq_zero hS
      omega
    obtain ⟨M, _, A, hA, hM, rfl⟩ := exists_addTop hS (by omega)
    obtain ⟨N, _, B, hB, hN, rfl⟩ := exists_addTop hT hT0
    have hAn : A.length + 1 = n := hn
    by_cases hne : M = N
    · subst hne
      exact addTop_equivalent (isSubnormal_of_factorsHave hA) (isSubnormal_of_factorsHave hB)
        (ih A.length (by omega) M A B rfl hA hB)
    · -- `D = M ∩ N` is normal in `M`, so it has a composition series
      have hR := restrict_isComposition hA (N.subgroupOf M)
      obtain ⟨c1, c2⟩ := sides_isComposition hM hN hne hR
      have h1 := ih A.length (by omega) M A _ rfl hA c1
      have hl : (addTop (transport (reduced (restrict A (N.subgroupOf M)))
        (meetEquiv M N))).length = A.length := (length_eq_of_equivalent h1).symm
      exact through_diamond hM hN hne hA hB hR h1 (ih _ (by omega) N _ B rfl c2 hB)

/-- grp.series.jordan-holder.proof-intersect-two-maximal-normal-subgroups -/
theorem by_diamonds (S T : Series G) (hS : S.IsComposition) (hT : T.IsComposition) : Claim S T :=
  claim_of_equivalent hS hT (length_induction _ G S T rfl hS hT)

theorem order_induction (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G] (S T : Series G),
    Nat.card G = n → S.IsComposition → T.IsComposition → S.Equivalent T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ S T hn hS hT
    rcases subsingleton_or_nontrivial G with _ | _
    · exact equivalent_of_subsingleton hS hT
    obtain ⟨M, _, A, hA, hM, rfl⟩ := exists_addTop hS
      (Nat.one_le_iff_ne_zero.1 (SchreierRefinement.one_le_length S))
    obtain ⟨N, _, B, hB, hN, rfl⟩ := exists_addTop hT
      (Nat.one_le_iff_ne_zero.1 (SchreierRefinement.one_le_length T))
    have small : ∀ K : Subgroup G, FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ K →
        Nat.card K < n := fun K hK => hn ▸ lt_of_le_of_ne (Subgroup.card_le_card_group K) fun e =>
      ((factorHas_isSimpleGroup_iff le_top).1 hK).2.1.ne (Subgroup.eq_top_of_card_eq K e)
    by_cases hne : M = N
    · subst hne
      exact addTop_equivalent (isSubnormal_of_factorsHave hA) (isSubnormal_of_factorsHave hB)
        (ih _ (small M hM) M A B rfl hA hB)
    · -- `D = M ∩ N` is finite, so it has a composition series
      obtain ⟨R, hR⟩ := exists_composition_by_descent (N.subgroupOf M)
      obtain ⟨c1, c2⟩ := sides_isComposition hM hN hne hR
      exact through_diamond hM hN hne hA hB hR (ih _ (small M hM) M A _ rfl hA c1)
        (ih _ (small N hN) N _ B rfl c2 hB)

/-- grp.series.jordan-holder.proof-induction-on-the-order -/
theorem by_order [Finite G] (S T : Series G) (hS : S.IsComposition) (hT : T.IsComposition) :
    Claim S T :=
  claim_of_equivalent hS hT (order_induction _ G S T rfl hS hT)

end Diamond

end Arche.Lessons.GroupSeries.JordanHolder

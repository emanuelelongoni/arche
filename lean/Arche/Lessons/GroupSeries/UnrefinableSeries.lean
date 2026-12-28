import Arche.Lessons.GroupSeries.Tools
import Mathlib.Data.Set.Finite.Lattice

/-!
A subnormal series without repeated terms is a composition series exactly when it has no proper
subnormal refinement; and every finite group has a composition series, by descending through maximal
normal subgroups and by taking a longest series.
-/

namespace Arche.Lessons.GroupSeries.UnrefinableSeries

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools

universe u

variable {G : Type u} [Group G]

section Refinement

/-- A term of a refinement of `S` stands between the places matched to two consecutive terms. -/
theorem exists_interval {S T : Series G} (h : T.Refines S) {k : ℕ} (hk : k < T.length) :
    ∃ i < S.length, ∃ p q, p ≤ k ∧ k < q ∧ q ≤ T.length ∧ tm T p = tm S i ∧
      tm T q = tm S (i + 1) := by
  classical
  obtain ⟨j, h0, hl, hj, ht⟩ := refines_iff.1 h
  have hex : ∃ i, i ≤ S.length ∧ k < j i := ⟨S.length, le_rfl, by omega⟩
  obtain ⟨hi, hki⟩ := Nat.find_spec hex
  have hmin := fun m => Nat.find_min hex (m := m)
  generalize Nat.find hex = i at hi hki hmin
  obtain _ | i := i
  · omega
  have hle : ∀ a ≤ S.length, i + 1 ≤ a → j (i + 1) ≤ j a := fun a ha hia => by
    induction a, hia using Nat.le_induction with
    | base => exact le_rfl
    | succ a _ ih => exact (ih (by omega)).trans (hj a ha).le
  refine ⟨i, hi, j i, j (i + 1), ?_, hki, hl ▸ hle _ le_rfl hi, (ht i (by omega)).symm,
    (ht _ hi).symm⟩
  by_contra hc
  exact hmin i (Nat.lt_succ_self i) ⟨by omega, not_le.1 hc⟩

/-- A term of a refinement of `S` that is not a term of `S` lies strictly between two consecutive
terms of `S`. -/
theorem exists_strictly_between {S T : Series G} (h : T.ProperlyRefines S) :
    ∃ i < S.length, ∃ p q k, p ≤ k ∧ k < q ∧ q ≤ T.length ∧ tm T p = tm S i ∧
      tm T q = tm S (i + 1) ∧ tm S (i + 1) < tm T k ∧ tm T k < tm S i := by
  obtain ⟨hr, k, hk⟩ := h
  have hk' : ∀ i ≤ S.length, tm T k ≠ tm S i := fun i hi => by
    rw [tm_val]; exact fun e => hk ⟨i, Nat.lt_succ_of_le hi⟩ (e.trans (tm_val S ⟨i, _⟩))
  have hlt : (k : ℕ) < T.length := lt_of_le_of_ne (Nat.le_of_lt_succ k.2) fun e =>
    hk' _ le_rfl (by rw [e, tm_length, tm_length])
  obtain ⟨i, hi, p, q, hp, hq, hq', e, e'⟩ := exists_interval hr hlt
  exact ⟨i, hi, p, q, k, hp, hq, hq', e, e',
    lt_of_le_of_ne (e' ▸ tm_antitone T hq.le) (hk' _ hi).symm,
    lt_of_le_of_ne (e ▸ tm_antitone T hp) (hk' _ hi.le)⟩

/-- The series `S` with `K` inserted between the terms `i` and `i + 1`. -/
def insertTerm (S : Series G) (i : ℕ) (hi : i < S.length) (K : Subgroup G) (h : tm S (i + 1) ≤ K)
    (h' : K ≤ tm S i) : Series G :=
  mkSeries (S.length + 1)
    (fun p => if p ≤ i then tm S p else if p = i + 1 then K else tm S (p - 1)) (by simp)
    (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp)
    fun p _ => by
      rcases lt_trichotomy p i with hp | rfl | hp
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact tm_antitone S p.le_succ
      · rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left le_rfl]; exact h'
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        split_ifs with e
        · subst e; exact h
        · exact tm_antitone S (by omega)

variable {S : Series G} {i : ℕ} {hi : i < S.length} {K : Subgroup G} {h : tm S (i + 1) ≤ K}
  {h' : K ≤ tm S i}

theorem tm_insert_low {p : ℕ} (hp : p ≤ i) : tm (insertTerm S i hi K h h') p = tm S p :=
  (tm_mkSeries (by omega)).trans (ite_eq_left hp)

theorem tm_insert_mid : tm (insertTerm S i hi K h h') (i + 1) = K :=
  (tm_mkSeries (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left rfl))

theorem tm_insert_high {p : ℕ} (hp : i + 1 ≤ p) (hpS : p ≤ S.length) :
    tm (insertTerm S i hi K h h') (p + 1) = tm S p :=
  (tm_mkSeries (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))

theorem insert_refines : (insertTerm S i hi K h h').Refines S := by
  refine refines_iff.2 ⟨fun p => if p ≤ i then p else p + 1, by simp,
    (ite_eq_right (by omega)).trans rfl, fun p _ => ?_, fun p hp => ?_⟩
  · dsimp only; split_ifs <;> omega
  · dsimp only
    split_ifs with hpi
    · exact (tm_insert_low hpi).symm
    · exact (tm_insert_high (by omega) hp).symm

/-- `K` lies strictly between two consecutive terms of a decreasing chain, so it is no term. -/
theorem insert_properlyRefines (hK : tm S (i + 1) < K) (hK' : K < tm S i) :
    (insertTerm S i hi K h h').ProperlyRefines S := by
  refine ⟨insert_refines, ⟨i + 1, by change i + 1 < S.length + 1 + 1; omega⟩, fun p e => ?_⟩
  rw [← tm_val, ← tm_val] at e
  have e : K = tm S p := (tm_insert_mid (h := h) (h' := h') (hi := hi)).symm.trans e
  rcases le_or_gt (p : ℕ) i with hp | hp
  · exact absurd (tm_antitone S hp) (e ▸ hK').not_ge
  · exact absurd (tm_antitone S (Nat.succ_le_of_lt hp)) (e ▸ hK).not_ge

theorem insert_isSubnormal (hS : S.IsSubnormal) (hn : (K.subgroupOf (tm S i)).Normal) :
    (insertTerm S i hi K h h').IsSubnormal := isSubnormal_iff.2 fun p hp => by
  have hp : p < S.length + 1 := hp
  rcases lt_trichotomy p i with hpi | rfl | hpi
  · rw [tm_insert_low hpi.le, tm_insert_low hpi]; exact isSubnormal_iff.1 hS p (by omega)
  · rw [tm_insert_low le_rfl, tm_insert_mid]; exact hn
  · obtain ⟨p, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    rcases (Nat.le_of_lt_succ hpi).eq_or_lt with rfl | hpi
    · rw [tm_insert_mid, tm_insert_high le_rfl hi]
      exact normal_mono (isSubnormal_iff.1 hS i hi) h'
    · rw [tm_insert_high (by omega) (by omega), tm_insert_high (by omega) (by omega)]
      exact isSubnormal_iff.1 hS p (by omega)

/-- grp.series.composition-iff-unrefinable.proof-insert-a-normal-subgroup-of-a-factor -/
theorem isComposition_iff_unrefinable (S : Series G) (hS : S.IsSubnormal) (hs : S.Strict) :
    S.IsComposition ↔ ¬ ∃ T : Series G, T.IsSubnormal ∧ T.ProperlyRefines S := by
  constructor
  · rintro hc ⟨T, hT, hr⟩
    obtain ⟨i, hi, p, q, k, hp, hq, hq', e, e', h1, h2⟩ := exists_strictly_between hr
    -- the least index `t` after `p` whose term is not `Gᵢ`
    classical
    have hex : ∃ t, p ≤ t ∧ tm T t ≠ tm S i := ⟨k, hp, h2.ne⟩
    obtain ⟨hpt, ht⟩ := Nat.find_spec hex
    have htk : Nat.find hex ≤ k := Nat.find_min' hex ⟨hp, h2.ne⟩
    have hmin := fun m => Nat.find_min hex (m := m)
    generalize Nat.find hex = t at hpt ht htk hmin
    obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 :=
      ⟨t - 1, by have : t ≠ p := fun h => ht (h ▸ e); omega⟩
    have hr' : tm T r = tm S i := by
      by_contra hne
      have hpr : p ≤ r := by
        by_contra hlt
        exact ht ((show r + 1 = p by omega) ▸ e)
      exact hmin r (Nat.lt_succ_self r) ⟨hpr, hne⟩
    have hn := isSubnormal_iff.1 hT r (by omega)
    rw [hr'] at hn
    have hle : tm S (i + 1) ≤ tm T (r + 1) := e' ▸ tm_antitone T (by omega)
    obtain ⟨_, _, hsimple⟩ := (factorHas_isSimpleGroup_iff (tm_antitone S i.le_succ)).1
      (factorsHave_iff.1 hc i hi)
    rcases hsimple _ hle (hr' ▸ tm_antitone T r.le_succ) hn with h | h
    · exact absurd (tm_antitone T htk) (h ▸ h1).not_ge
    · exact ht h
  · intro hno
    refine factorsHave_iff.2 fun i hi => ?_
    by_contra hns
    refine hns ((factorHas_isSimpleGroup_iff (tm_antitone S i.le_succ)).2
      ⟨isSubnormal_iff.1 hS i hi, lt_of_le_of_ne (tm_antitone S i.le_succ) (strict_iff.1 hs i hi),
        fun K h h' hn => ?_⟩)
    by_contra hK
    rw [not_or] at hK
    exact hno ⟨insertTerm S i hi K h h', insert_isSubnormal hS hn,
      insert_properlyRefines (lt_of_le_of_ne h (Ne.symm hK.1)) (lt_of_le_of_ne h' hK.2)⟩

/-- A simple group is not trivial, so a composition series has no repeated terms. -/
theorem strict_of_isComposition {S : Series G} (hS : S.IsComposition) : S.Strict :=
  strict_iff.2 fun i hi => ((factorHas_isSimpleGroup_iff (tm_antitone S i.le_succ)).1
    (factorsHave_iff.1 hS i hi)).2.1.ne

end Refinement

section Descend

theorem isSimpleGroup_invariant (Q R : Type u) [Group Q] [Group R] :
    Nonempty (Q ≃* R) → IsSimpleGroup Q → IsSimpleGroup R := fun ⟨e⟩ _ =>
  have : Nontrivial R := e.symm.toEquiv.nontrivial
  IsSimpleGroup.isSimpleGroup_of_surjective e.toMonoidHom e.surjective

/-- A non-trivial finite group has a maximal normal subgroup `M`: one of largest order. The factor
`G / M` is simple. -/
theorem exists_maximal_normal [Finite G] [Nontrivial G] :
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊤ ∧ FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ M := by
  obtain ⟨M, ⟨hM, hne⟩, hmax⟩ := Set.exists_max_image {N : Subgroup G | N.Normal ∧ N ≠ ⊤}
    (fun N => Nat.card N) (Set.toFinite _) ⟨⊥, inferInstance, bot_ne_top⟩
  refine ⟨M, hM, hne, (factorHas_isSimpleGroup_iff le_top).2
    ⟨normal_of_normal hM, lt_top_iff_ne_top.2 hne, fun X hMX _ hX => ?_⟩⟩
  by_contra hc
  rw [not_or] at hc
  have hX' : X.Normal := ⟨fun x hx g => normalIn_iff.1 hX g trivial x hx trivial⟩
  exact hc.1 (Subgroup.eq_of_le_of_card_ge hMX (hmax X ⟨hX', hc.2⟩)).symm

/-- `G > M = M₀ > M₁ > ⋯` is a composition series if `G / M` is simple and `M₀ > M₁ > ⋯` is one. -/
theorem addTop_isComposition {M : Subgroup G} [M.Normal]
    (hM : FactorHas (fun Q _ => IsSimpleGroup Q) ⊤ M) {T : Series M} (hT : T.IsComposition) :
    (addTop T).IsComposition := factorsHave_iff.2 fun
  | 0, _ => by
    rw [tm_zero, tm_addTop_succ, tm_zero, ← MonoidHom.range_eq_map, M.range_subtype]; exact hM
  | i + 1, h => factorHas_of_iso isSimpleGroup_invariant
      (factorIso_symm (addTop_factor_succ (isSubnormal_of_factorsHave hT)
        (Nat.lt_of_succ_lt_succ h))) (factorsHave_iff.1 hT i (Nat.lt_of_succ_lt_succ h))

/-- Below its first step a composition series of `G` is a composition series of `G₁`. -/
theorem tail_isComposition {S : Series G} (hS : S.IsComposition) : (tail S).IsComposition :=
  factorsHave_iff.2 fun i hi =>
    have hi : i + 1 < S.length := Nat.add_lt_of_lt_sub hi
    factorHas_of_iso isSimpleGroup_invariant
      (factorIso_symm (tail_factor (isSubnormal_of_factorsHave hS) hi)) (factorsHave_iff.1 hS _ hi)

/-- grp.series.composition-series-exists.proof-descend-through-maximal-normal-subgroups -/
theorem exists_composition_by_descent (G : Type u) [Group G] [Finite G] :
    ∃ S : Series G, S.IsComposition := by
  induction h : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    subst h
    rcases subsingleton_or_nontrivial G with _ | _
    · exact ⟨trivialSeries G, fun i => i.elim0⟩
    · obtain ⟨M, hM, hne, hs⟩ := exists_maximal_normal (G := G)
      obtain ⟨T, hT⟩ := ih _ (lt_of_le_of_ne (Subgroup.card_le_card_group M)
        fun e => hne (Subgroup.eq_top_of_card_eq M e)) M rfl
      exact ⟨addTop T, addTop_isComposition hs hT⟩

end Descend

section Longest

/-- The terms of a series without repeated terms are distinct. -/
theorem tm_injOn {S : Series G} (hS : S.Strict) : Set.InjOn (tm S) {i | i ≤ S.length} := by
  intro a ha b hb e
  rcases lt_trichotomy a b with h | h | h
  · exact absurd e (tm_lt_of_strict hS h hb).ne'
  · exact h
  · exact absurd e (tm_lt_of_strict hS h ha).ne

/-- The length bound: `|G| ≥ 2 ^ n` for a series of length `n` without repeated terms, subnormal or
not. -/
theorem two_pow_length_le [Finite G] {S : Series G} (hS : S.Strict) :
    2 ^ S.length ≤ Nat.card G := by
  have e : 2 ^ S.length = ∏ _i : Fin S.length, 2 := by simp
  rw [← prod_relIndex S, e]
  refine Finset.prod_le_prod fun i _ => ?_
  have h0 : (S.term i.succ).relIndex (S.term i.castSucc) ≠ 0 :=
    Subgroup.FiniteIndex.index_ne_zero (H := (S.term i.succ).subgroupOf (S.term i.castSucc))
  have h1 : (S.term i.succ).relIndex (S.term i.castSucc) ≠ 1 := fun h =>
    hS i (le_antisymm (S.step i) (Subgroup.relIndex_eq_one.1 h))
  omega

/-- A series that has the members of `F` among its terms has length at least `|F| - 1`. -/
theorem card_le_length {T : Series G} (F : Finset (Subgroup G)) (h : ∀ X ∈ F, ∃ k, tm T k = X) :
    F.card ≤ T.length + 1 := by
  classical
  refine (Finset.card_le_card (t := (Finset.range (T.length + 1)).image (tm T))
    fun X hX => ?_).trans (Finset.card_image_le.trans (Finset.card_range _).le)
  obtain ⟨k, rfl⟩ := h X hX
  rcases le_total k T.length with hk | hk
  · exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · rw [tm_of_le T hk, ← tm_length T]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_self _))

/-- If every term of `S`, a series without repeated terms, is a term of `T`, and `T` has a further
term, then `T` is longer. -/
theorem length_lt {S T : Series G} (hS : S.Strict) (h : ∀ i ≤ S.length, ∃ k, tm T k = tm S i)
    (hK : ∃ k, ∀ i ≤ S.length, tm T k ≠ tm S i) : S.length < T.length := by
  classical
  obtain ⟨k, hk⟩ := hK
  have h1 : ((Finset.range (S.length + 1)).image (tm S)).card = S.length + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun a ha b hb => tm_injOn hS (Nat.le_of_lt_succ (Finset.mem_range.1 ha))
      (Nat.le_of_lt_succ (Finset.mem_range.1 hb))
  have h2 : tm T k ∉ (Finset.range (S.length + 1)).image (tm S) := fun hm => by
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hm
    exact hk i (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) e.symm
  have := card_le_length (T := T) (insert (tm T k) ((Finset.range (S.length + 1)).image (tm S)))
    fun X hX => by
      rcases Finset.mem_insert.1 hX with rfl | hX
      · exact ⟨k, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hX
        exact h i (Nat.le_of_lt_succ (Finset.mem_range.1 hi))
  rw [Finset.card_insert_of_notMem h2, h1] at this
  omega

/-- A finite group has a longest subnormal series without repeated terms. -/
theorem exists_longest (G : Type u) [Group G] [Finite G] : ∃ S : Series G, S.IsSubnormal ∧
    S.Strict ∧ ∀ T : Series G, T.IsSubnormal → T.Strict → T.length ≤ S.length := by
  classical
  let P (n : ℕ) : Prop := ∃ S : Series G, S.IsSubnormal ∧ S.Strict ∧ S.length = n
  have hb : ∀ T : Series G, T.Strict → T.length ≤ Nat.card G := fun T hT =>
    Nat.lt_two_pow_self.le.trans (two_pow_length_le hT)
  have h0 : P (reduced (oneStep G)).length :=
    ⟨_, reduced_isSubnormal (isSubnormal_of_isNormal oneStep_isNormal), reduced_strict _, rfl⟩
  obtain ⟨S, hS, hs, hl⟩ := Nat.findGreatest_spec (P := P) (hb _ (reduced_strict _)) h0
  exact ⟨S, hS, hs, fun T hT ht => hl ▸ Nat.le_findGreatest (hb T ht) ⟨T, hT, ht, rfl⟩⟩

/-- grp.series.composition-series-exists.proof-take-a-series-of-greatest-length -/
theorem exists_composition_by_length (G : Type u) [Group G] [Finite G] :
    ∃ S : Series G, S.IsComposition := by
  obtain ⟨S, hS, hs, hmax⟩ := exists_longest G
  refine ⟨S, (isComposition_iff_unrefinable S hS hs).2 ?_⟩
  rintro ⟨T, hT, hr, k, hk⟩
  -- delete the repeated terms of `T`
  refine (length_lt (T := reduced T) hs (fun i hi => ?_) ⟨jumps T k, fun i hi e => ?_⟩).not_ge
    (hmax _ (reduced_isSubnormal hT) (reduced_strict T))
  · obtain ⟨j, _, _, _, hj⟩ := refines_iff.1 hr
    exact ⟨jumps T (j i), (tm_reduced_jumps T _).trans (hj i hi).symm⟩
  · rw [tm_reduced_jumps, tm_val] at e
    exact hk ⟨i, Nat.lt_succ_of_le hi⟩ (e.trans (tm_val S ⟨i, _⟩))

end Longest

end Arche.Lessons.GroupSeries.UnrefinableSeries

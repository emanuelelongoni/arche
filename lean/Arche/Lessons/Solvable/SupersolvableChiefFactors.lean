import Arche.Lessons.GroupSeries.SchreierRefinement
import Arche.Lessons.Solvable.SupersolvableClosure

/-!
# Supersolvability by chief factors

Two proofs of `grp.solvable.supersolvable-chief-factors`: push a cyclic factor onto each chief
factor, and refine to prime steps, then compare chief series.
-/

namespace Arche.Lessons.Solvable.SupersolvableChiefFactors

open Subgroup Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.SchreierRefinement Arche.Lessons.Solvable.SupersolvableClosure

universe u

variable {G : Type u} [Group G]

/-- The factor `H / K` has prime order. -/
abbrev PrimeFactor (H K : Subgroup G) : Prop := FactorHas (fun Q _ => (Nat.card Q).Prime) H K

/-- The claim of `grp.solvable.supersolvable-chief-factors`: the formulations (a), (b), (c), (d) of
`grp.solvable.supersolvable-group` are equivalent, and a minimal normal subgroup of a supersolvable
group has prime order. -/
def Claim (G : Type u) [Group G] : Prop :=
  List.TFAE [
    IsSupersolvable G,
    ∃ S : Series G, S.IsNormal ∧ S.FactorsHave fun Q _ => (Nat.card Q).Prime,
    ∃ S : Series G, S.IsChief ∧ S.FactorsHave fun Q _ => (Nat.card Q).Prime,
    ∀ S : Series G, S.IsChief → S.FactorsHave fun Q _ => (Nat.card Q).Prime] ∧
  (IsSupersolvable G → ∀ N : Subgroup G, MinimalNormal N → (Nat.card N).Prime)

section Common

theorem primeFactor_iff {H K : Subgroup G} [hK : K.Normal] :
    PrimeFactor H K ↔ (K.relIndex H).Prime :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨normal_of_normal hK, h⟩⟩

theorem cyclicFactor_of_prime {H K : Subgroup G} (h : PrimeFactor H K) : CyclicFactor H K :=
  let ⟨hn, hp⟩ := h
  have : Fact (Nat.card (Factor H K)).Prime := ⟨hp⟩
  ⟨hn, isCyclic_of_prime_card rfl⟩

/-- A cyclic group has at most one subgroup of each finite order. -/
theorem eq_of_card_eq {Q : Type*} [Group Q] [Finite Q] {A B C : Subgroup Q} (hC : IsCyclic C)
    (hA : A ≤ C) (hB : B ≤ C) (h : Nat.card A = Nat.card B) : A = B := by
  have e : A.subgroupOf C = B.subgroupOf C := IsCyclic.subgroup_eq_iff_card_eq.2 (by
    rw [Nat.card_congr (subgroupOfEquivOfLe hA).toEquiv,
      Nat.card_congr (subgroupOfEquivOfLe hB).toEquiv, h])
  rwa [subgroupOf_inj, inf_eq_left.2 hA, inf_eq_left.2 hB] at e

theorem relIndex_eq_card_map (K Y : Subgroup G) [K.Normal] :
    K.relIndex Y = Nat.card (Y.map (QuotientGroup.mk' K)) := by
  have h := relIndex_comap (⊥ : Subgroup (G ⧸ K)) (QuotientGroup.mk' K) Y
  rwa [MonoidHom.comap_bot, QuotientGroup.ker_mk', relIndex_bot_left] at h

/-- Let `K ≤ H` be normal in `G` with `H / K` cyclic, and let `d` divide `|H / K|`. The only
subgroup of order `d` of `H / K` is `Y / K` for a subgroup `Y` that is normal in `G`. -/
theorem exists_normal_of_dvd [Finite G] {H K : Subgroup G} [hH : H.Normal] [K.Normal] (hKH : K ≤ H)
    (hc : CyclicFactor H K) {d : ℕ} (hd : d ∣ K.relIndex H) :
    ∃ Y : Subgroup G, Y.Normal ∧ K ≤ Y ∧ Y ≤ H ∧ K.relIndex Y = d := by
  let π := QuotientGroup.mk' K
  have hC : IsCyclic (H.map π) := by
    obtain ⟨_, hc⟩ := hc
    refine isCyclic_of_surjective (QuotientGroup.lift (K.subgroupOf H) (π.subgroupMap H)
      fun x hx => Subtype.ext ((QuotientGroup.eq_one_iff (x : G)).2 hx)) fun y => ?_
    obtain ⟨x, rfl⟩ := π.subgroupMap_surjective H y
    exact ⟨QuotientGroup.mk x, rfl⟩
  rw [relIndex_eq_card_map] at hd
  obtain ⟨c, hcard⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H.map π)
  obtain ⟨e, he⟩ := hd
  have hpos : 0 < Nat.card (H.map π) := Nat.card_pos
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact hpos.ne' he
  let L : Subgroup (G ⧸ K) := zpowers ((c ^ e : H.map π) : G ⧸ K)
  have hL : L ≤ H.map π := by rw [zpowers_le]; exact (c ^ e).2
  have hLd : Nat.card L = d := by
    rw [Nat.card_zpowers, orderOf_coe, orderOf_pow_of_dvd he0 (hcard ▸ he ▸ dvd_mul_left e d),
      hcard, he, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero he0)]
  have hHn : (H.map π).Normal := hH.map π (QuotientGroup.mk'_surjective K)
  have hLn : L.Normal := ⟨fun x hx g => by
    have h1 : L.map (MulAut.conj g).toMonoidHom ≤ H.map π := by
      rintro _ ⟨y, hy, rfl⟩
      exact hHn.conj_mem y (hL hy) g
    have h2 : Nat.card (L.map (MulAut.conj g).toMonoidHom) = Nat.card L :=
      (Nat.card_congr (L.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).symm
    rw [← eq_of_card_eq hC h1 hL h2]
    exact ⟨x, hx, rfl⟩⟩
  refine ⟨L.comap π, hLn.comap π, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have : π x = 1 := (QuotientGroup.eq_one_iff x).2 hx
    exact mem_comap.2 (this ▸ one_mem L)
  · have : x ∈ (H.map π).comap π := hL hx
    rwa [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hKH] at this
  · rw [relIndex_eq_card_map, map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K), hLd]

/-- The series `S` with a new term `Y` between `Sᵢ` and `Sᵢ₊₁`. -/
theorem exists_insert (S : Series G) {i : ℕ} (hi : i < S.length) {Y : Subgroup G}
    (h1 : tm S (i + 1) ≤ Y) (h2 : Y ≤ tm S i) : ∃ T : Series G, T.length = S.length + 1 ∧
      (∀ k, ∃ m, tm S k = tm T m) ∧ (∃ m, Y = tm T m) ∧
      (∀ P : Subgroup G → Prop, (∀ k, P (tm S k)) → P Y → ∀ k, P (tm T k)) ∧
      ∀ R : Subgroup G → Subgroup G → Prop, (∀ k < S.length, R (tm S k) (tm S (k + 1))) →
        R (tm S i) Y → R Y (tm S (i + 1)) → ∀ k < T.length, R (tm T k) (tm T (k + 1)) := by
  let f : ℕ → Subgroup G := fun k => if k ≤ i then tm S k else if k = i + 1 then Y else tm S (k - 1)
  have f1 : ∀ k ≤ i, f k = tm S k := fun k h => ite_eq_left h
  have f2 : f (i + 1) = Y := (ite_eq_right (by omega)).trans (ite_eq_left rfl)
  have f3 : ∀ k, i < k → f (k + 1) = tm S k := fun k h =>
    (ite_eq_right (by omega)).trans (ite_eq_right (by omega))
  have steps : ∀ R : Subgroup G → Subgroup G → Prop,
      (∀ k < S.length, R (tm S k) (tm S (k + 1))) → R (tm S i) Y → R Y (tm S (i + 1)) →
      ∀ k < S.length + 1, R (f k) (f (k + 1)) := by
    intro R h h' h'' k hk
    rcases lt_trichotomy k i with hki | rfl | hki
    · rw [f1 k hki.le, f1 (k + 1) hki]; exact h k (by omega)
    · rw [f1 k le_rfl, f2]; exact h'
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rcases (Nat.le_of_lt_succ hki).eq_or_lt with rfl | hki
      · rw [f2, f3 _ (by omega)]; exact h''
      · rw [f3 k hki, f3 _ (by omega)]; exact h k (by omega)
  let T : Series G := mkSeries (S.length + 1) f ((f1 0 (Nat.zero_le _)).trans (tm_zero S))
    ((f3 _ hi).trans (tm_length S))
    (steps (fun A B => B ≤ A) (fun k _ => tm_antitone S k.le_succ) h2 h1)
  have hT : ∀ k ≤ S.length + 1, tm T k = f k := fun k hk => tm_mkSeries hk
  refine ⟨T, rfl, fun k => ?_, ⟨i + 1, by rw [hT _ (by omega), f2]⟩, fun P hP hY k => ?_,
    fun R h h' h'' k (hk : k < S.length + 1) => ?_⟩
  · rcases le_or_gt k i with h | h
    · exact ⟨k, by rw [hT _ (by omega), f1 k h]⟩
    · rcases le_or_gt k S.length with h' | h'
      · exact ⟨k + 1, by rw [hT _ (by omega), f3 k h]⟩
      · exact ⟨S.length + 1, by rw [hT _ le_rfl, f3 _ hi, tm_length, tm_of_le S h'.le]⟩
  · change P (f _)
    dsimp only [f]
    split_ifs
    exacts [hP _, hY, hP _]
  · rw [hT _ hk.le, hT _ hk]; exact steps R h h' h'' k hk

theorem strict_of_steps {S : Series G} (h : ∀ i < S.length, tm S (i + 1) < tm S i) : S.Strict :=
  strict_iff.2 fun i hi => (h i hi).ne

theorem tm_succ_lt {S : Series G} (h : S.Strict) {i : ℕ} (hi : i < S.length) :
    tm S (i + 1) < tm S i := tm_lt_of_strict h i.lt_succ_self hi

/-- Inserting a normal subgroup strictly between two terms of a normal series without repeated
terms. -/
theorem exists_insert_normal {S : Series G} (hN : S.IsNormal) (hS : S.Strict) {i : ℕ}
    (hi : i < S.length) {Y : Subgroup G} (hY : Y.Normal) (h1 : tm S (i + 1) < Y)
    (h2 : Y < tm S i) : ∃ T : Series G, T.length = S.length + 1 ∧ T.IsNormal ∧ T.Strict ∧
      T.Refines S ∧ (∃ j, T.term j = Y) ∧
      ∀ R : Subgroup G → Subgroup G → Prop, (∀ k < S.length, R (tm S k) (tm S (k + 1))) →
        R (tm S i) Y → R Y (tm S (i + 1)) → ∀ k < T.length, R (tm T k) (tm T (k + 1)) := by
  obtain ⟨T, hl, ht, ⟨m, hm⟩, hP, hR⟩ := exists_insert S hi h1.le h2.le
  have hs : T.Strict := strict_of_steps
    (hR (fun A B => B < A) (fun k hk => tm_succ_lt hS hk) h2 h1)
  refine ⟨T, hl, isNormal_iff.2 (hP _ (isNormal_iff.1 hN) hY), hs,
    refines_of_strict hS hs fun k => ?_, ⟨_, hm.symm⟩, hR⟩
  obtain ⟨m, hm⟩ := ht k
  exact ⟨_, (tm_val S k).symm.trans hm⟩

/-- A series is a chief series when it is normal and no normal subgroup of `G` lies strictly between
two neighbouring terms. -/
theorem isChief_iff {S : Series G} : S.IsChief ↔
    S.IsNormal ∧ ∀ i < S.length, IsChiefFactor (tm S i) (tm S (i + 1)) := by
  constructor
  · rintro ⟨hN, hS, h⟩
    refine ⟨hN, fun i hi => ⟨isNormal_iff.1 hN _, isNormal_iff.1 hN _, tm_succ_lt hS hi,
      fun X hX ⟨h1, h2⟩ => ?_⟩⟩
    obtain ⟨T, _, hT, _, hr, ⟨j, hj⟩, _⟩ := exists_insert_normal hN hS hi hX h1 h2
    refine h T hT ⟨hr, j, fun k e => ?_⟩
    rw [hj, ← tm_val] at e
    rcases le_or_gt (k : ℕ) i with hk | hk
    · exact (h2.trans_le (tm_antitone S hk)).ne e
    · exact ((tm_antitone S hk).trans_lt h1).ne' e
  · rintro ⟨hN, h⟩
    refine ⟨hN, strict_of_steps fun i hi => (h i hi).2.2.1, fun T hT ⟨hr, m, hm⟩ => ?_⟩
    obtain ⟨j, _, _, _, hj⟩ := hr
    classical
    let p : ℕ → Prop := fun k => T.term m ≤ tm S k
    let i := Nat.findGreatest p S.length
    have hi : i ≤ S.length := Nat.findGreatest_le _
    have h0 : T.term m ≤ tm S i :=
      Nat.findGreatest_spec (P := p) (Nat.zero_le _) (by simp only [p, tm_zero]; exact le_top)
    have hne : ∀ k, T.term m ≠ tm S k := fun k => hm _
    rcases hi.lt_or_eq with hi' | hi'
    · have h1 : ¬ T.term m ≤ tm S (i + 1) :=
        Nat.findGreatest_is_greatest (P := p) (Nat.lt_succ_self _) hi'
      have h2 : tm S (i + 1) ≤ T.term m := by
        have e : tm S (i + 1) = T.term (j ⟨i + 1, by omega⟩) := by rw [← hj, ← tm_val]
        rw [e] at h1 ⊢
        exact (le_total m _).elim (fun h => term_antitone T h) fun h => (h1 (term_antitone T h)).elim
      exact (h i hi').2.2.2 _ (hT m) ⟨lt_of_le_of_ne h2 (hne _).symm, lt_of_le_of_ne h0 (hne _)⟩
    · rw [tm_of_le S hi'.ge, le_bot_iff] at h0
      exact hne S.length (h0.trans (tm_length S).symm)

/-- A series without repeated terms of a finite group `G` has length at most `log₂ |G|`. -/
theorem two_pow_length_le [Finite G] {S : Series G} (hS : S.Strict) :
    2 ^ S.length ≤ Nat.card G := by
  rw [← prod_relIndex S]
  calc 2 ^ S.length = ∏ _i : Fin S.length, 2 := by simp
    _ ≤ _ := Finset.prod_le_prod fun i _ => ?_
  rw [term_succ, term_castSucc]
  have h1 : (tm S (i + 1)).relIndex (tm S i) ≠ 1 := fun h =>
    (tm_succ_lt hS i.2).not_ge (relIndex_eq_one.1 h)
  have h0 : (tm S (i + 1)).relIndex (tm S i) ≠ 0 := index_ne_zero_of_finite
  omega

/-- Insertions of new terms stop: a longest series exists. -/
theorem exists_longest [Finite G] (P : Series G → Prop) (hP : ∀ S, P S → S.Strict)
    (h : ∃ S, P S) : ∃ S, P S ∧ ∀ T, P T → T.length ≤ S.length := by
  let A : Set ℕ := {n | ∃ S, P S ∧ S.length = n}
  have hb : BddAbove A := ⟨Nat.card G, by
    rintro _ ⟨S, hS, rfl⟩
    exact (Nat.lt_two_pow_self).le.trans (two_pow_length_le (hP S hS))⟩
  obtain ⟨S, hS⟩ := h
  obtain ⟨T, hT, hl⟩ := Nat.sSup_mem (s := A) ⟨_, S, hS, rfl⟩ hb
  exact ⟨T, hT, fun U hU => hl ▸ le_csSup hb ⟨U, hU, rfl⟩⟩

/-- `grp.series.chief-series-exists`: a normal series without repeated terms of a finite group can
be refined to a chief series. -/
theorem exists_chief_refinement [Finite G] {S : Series G} (hN : S.IsNormal) (hS : S.Strict) :
    ∃ T : Series G, T.IsChief ∧ T.Refines S := by
  obtain ⟨T, ⟨h1, h2, h3⟩, hmax⟩ := exists_longest
    (fun T : Series G => T.IsNormal ∧ T.Strict ∧ T.Refines S) (fun _ h => h.2.1)
    ⟨S, hN, hS, refines_refl S⟩
  refine ⟨T, isChief_iff.2 ⟨h1, fun i hi => ⟨isNormal_iff.1 h1 _, isNormal_iff.1 h1 _,
    tm_succ_lt h2 hi, fun X hX ⟨hl, hr⟩ => ?_⟩⟩, h3⟩
  obtain ⟨U, hU, a, b, c, _⟩ := exists_insert_normal h1 h2 hi hX hl hr
  have := hmax U ⟨a, b, refines_trans h3 c⟩
  omega

/-- A normal subgroup of a finite group is a term of a chief series. -/
theorem exists_chief_through [Finite G] (N : Subgroup G) [hN : N.Normal] :
    ∃ T : Series G, T.IsChief ∧ ∃ m, tm T m = N := by
  let f : ℕ → Subgroup G := fun i => if i = 0 then ⊤ else if i = 1 then N else ⊥
  let S : Series G := mkSeries 2 f rfl rfl fun i hi => by
    interval_cases i
    · exact le_top
    · exact bot_le
  have hS : S.IsNormal := fun i => by
    change (f _).Normal
    dsimp only [f]
    split_ifs <;> infer_instance
  obtain ⟨T, hT, j, _, _, _, hj⟩ := exists_chief_refinement (reduced_isNormal hS) (reduced_strict S)
  refine ⟨T, hT, j ⟨min (jumps S 1) _, Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_⟩
  rw [tm_val, ← hj]
  exact (tm_reduced_jumps S 1).trans (tm_mkSeries (by omega))

/-- Formulation (d) gives a chief series with factors of prime order. -/
theorem chief_of_all [Finite G]
    (h : ∀ S : Series G, S.IsChief → S.FactorsHave fun Q _ => (Nat.card Q).Prime) :
    ∃ S : Series G, S.IsChief ∧ S.FactorsHave fun Q _ => (Nat.card Q).Prime :=
  let ⟨S, hS, _⟩ := exists_chief_through (⊤ : Subgroup G)
  ⟨S, hS, h S hS⟩

/-- Refine `G ≥ N ≥ 1` to a chief series; its last step is `N / 1`. -/
theorem minimalNormal_prime [Finite G]
    (h : ∀ S : Series G, S.IsChief → S.FactorsHave fun Q _ => (Nat.card Q).Prime)
    {N : Subgroup G} (hN : MinimalNormal N) : (Nat.card N).Prime := by
  obtain ⟨hn, hne, hmin⟩ := hN
  obtain ⟨S, hS, m, hm⟩ := exists_chief_through N
  have hml : m < S.length := by
    by_contra hc
    exact hne (hm.symm.trans (tm_of_le S (not_lt.1 hc)))
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (show S.length ≠ 0 by omega)
  have hlN : tm S l = N := by
    refine (hmin _ (isNormal_iff.1 hS.1 l) (hm ▸ tm_antitone S (by omega))).resolve_left fun e => ?_
    have := tm_succ_lt hS.2.1 (show l < S.length by omega)
    rw [e] at this
    exact not_lt_bot this
  have hp := factorsHave_iff.1 (h S hS) l (by omega)
  rw [hlN, tm_of_le S (show S.length ≤ l + 1 by omega)] at hp
  exact relIndex_bot_left N ▸ primeFactor_iff.1 hp

end Common

section ProofA

/-- The implication (a) ⇒ (d) for one chief factor `H / K`. The subgroups `Xᵢ = (Gᵢ ∩ H)K` jump from
`H` to `K` at one index `i`; there `(Gᵢ ∩ H)/(Gᵢ₊₁ ∩ H)` embeds in `Gᵢ/Gᵢ₊₁` and maps onto `H/K`. -/
theorem prime_of_isChiefFactor [Finite G] (hG : IsSupersolvable G) {H K : Subgroup G}
    (h : IsChiefFactor H K) : PrimeFactor H K := by
  obtain ⟨hH, hK, hlt, hmin⟩ := h
  obtain ⟨S, hS, hF⟩ := hG
  let X : ℕ → Subgroup G := fun i => tm S i ⊓ H ⊔ K
  have hX : ∀ i, X i = K ∨ X i = H := fun i => by
    have h1 := isNormal_iff.1 hS i
    have h2 : K ≤ X i := le_sup_right
    have h3 : X i ≤ H := sup_le inf_le_right hlt.le
    have := hmin (X i) inferInstance
    by_contra hc
    rw [not_or] at hc
    exact this ⟨lt_of_le_of_ne h2 (Ne.symm hc.1), lt_of_le_of_ne h3 hc.2⟩
  have hX0 : X 0 = H := by simp only [X, tm_zero, top_inf_eq]; exact sup_eq_left.2 hlt.le
  have hXn : X S.length = K := by simp only [X, tm_length, bot_inf_eq, bot_sup_eq]
  have hex : ∃ i, X i = K := ⟨_, hXn⟩
  classical
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 from fun h0 => by
    have := Nat.find_spec hex
    rw [h0, hX0] at this
    exact hlt.ne' this)
  have hi1 : X (i + 1) = K := by rw [← Nat.succ_eq_add_one, ← hi]; exact Nat.find_spec hex
  have hi0 : X i = H := (hX i).resolve_left (Nat.find_min hex (by omega))
  have hin : i < S.length := by have := Nat.find_min' hex hXn; omega
  -- `(Gᵢ ∩ H)/(Gᵢ₊₁ ∩ H)` is isomorphic to a subgroup of `Gᵢ/Gᵢ₊₁`
  have c1 : CyclicFactor (tm S i ⊓ H) (tm S (i + 1) ⊓ H) :=
    cyclicFactor_of_injective (inclusion inf_le_left)
      (fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, x.2.2⟩⟩) (factorsHave_iff.1 hF i hin)
  -- and `x ↦ xK` maps it onto `H/K`
  have c2 : CyclicFactor H K := by
    refine cyclicFactor_of_surjective (inclusion inf_le_right) (normal_of_normal hK)
      (fun x hx => hi1.le ((le_sup_left : tm S (i + 1) ⊓ H ≤ X (i + 1)) hx)) (fun y => ?_) c1
    have hy : (y : G) ∈ X i := hi0.ge y.2
    obtain ⟨x, hx, k, hk, hxk⟩ := mem_sup_of_normal_right.1 hy
    exact ⟨⟨x, hx⟩, by
      change (y : G)⁻¹ * x ∈ K
      rw [← hxk, mul_inv_rev, inv_mul_cancel_right]; exact inv_mem hk⟩
  -- the subgroup of prime order `q` of `H/K`
  have hm : K.relIndex H ≠ 1 := fun e => hlt.not_ge (relIndex_eq_one.1 e)
  have hq := Nat.minFac_prime hm
  obtain ⟨L, hL, hKL, hLH, hc⟩ := exists_normal_of_dvd hlt.le c2 (Nat.minFac_dvd _)
  have hKL' : K < L := lt_of_le_not_ge hKL fun h => hq.one_lt.ne' (hc ▸ relIndex_eq_one.2 h)
  have : L = H := by
    by_contra hne
    exact hmin L hL ⟨hKL', lt_of_le_of_ne hLH hne⟩
  rw [primeFactor_iff]
  rw [this] at hc
  exact hc ▸ hq

/-- `grp.solvable.supersolvable-chief-factors.proof-restrict-and-project`. -/
theorem chief_factors_by_projection (G : Type u) [Group G] [Finite G] : Claim G := by
  have ad : IsSupersolvable G →
      ∀ S : Series G, S.IsChief → S.FactorsHave fun Q _ => (Nat.card Q).Prime := fun hG S hS =>
    factorsHave_iff.2 fun i hi => prime_of_isChiefFactor hG ((isChief_iff.1 hS).2 i hi)
  refine ⟨?_, fun hG N hN => minimalNormal_prime (ad hG) hN⟩
  tfae_have 4 → 3 := chief_of_all
  tfae_have 3 → 2 := fun ⟨S, hS, hF⟩ => ⟨S, hS.1, hF⟩
  tfae_have 2 → 1 := fun ⟨S, hS, hF⟩ => ⟨S, hS, fun i => cyclicFactor_of_prime (hF i)⟩
  tfae_have 1 → 4 := ad
  tfae_finish

end ProofA

section ProofB

/-- (a) ⇒ (b): as long as a factor has an order `m` that is not prime, a subgroup `Y` with
`|Y / Gᵢ₊₁| = m / q` can be inserted. -/
theorem prime_steps_of_cyclic [Finite G] (hG : IsSupersolvable G) :
    ∃ S : Series G, S.IsNormal ∧ S.FactorsHave fun Q _ => (Nat.card Q).Prime := by
  obtain ⟨S₀, hN₀, hF₀⟩ := hG
  obtain ⟨S, ⟨hN, hS, hF⟩, hmax⟩ := exists_longest
    (fun T : Series G => T.IsNormal ∧ T.Strict ∧ T.FactorsHave fun Q _ => IsCyclic Q)
    (fun _ h => h.2.1) ⟨reduced S₀, reduced_isNormal hN₀, reduced_strict S₀, reduced_factorsHave hF₀⟩
  refine ⟨S, hN, factorsHave_iff.2 fun i hi => ?_⟩
  have hH := isNormal_iff.1 hN i
  have hK := isNormal_iff.1 hN (i + 1)
  have hlt := tm_succ_lt hS hi
  have hc := factorsHave_iff.1 hF i hi
  refine primeFactor_iff.2 ?_
  by_contra hp
  have h1 : (tm S (i + 1)).relIndex (tm S i) ≠ 1 := fun e => hlt.not_ge (relIndex_eq_one.1 e)
  have h0 : (tm S (i + 1)).relIndex (tm S i) ≠ 0 := index_ne_zero_of_finite
  have hq := Nat.minFac_prime h1
  obtain ⟨d, hd⟩ := Nat.minFac_dvd ((tm S (i + 1)).relIndex (tm S i))
  obtain ⟨Y, hY, hKY, hYH, hYd⟩ := exists_normal_of_dvd hlt.le hc (Dvd.intro_left _ hd.symm)
  have hd0 : d ≠ 0 := by rintro rfl; exact h0 (by rw [hd, mul_zero])
  have hYq : Y.relIndex (tm S i) = Nat.minFac ((tm S (i + 1)).relIndex (tm S i)) := by
    have := relIndex_mul_relIndex _ _ _ hKY hYH
    rw [hYd, hd, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd0) this
  have hKY' : tm S (i + 1) < Y := lt_of_le_not_ge hKY fun h => hp (by
    rw [← hYd, relIndex_eq_one.2 h, mul_one] at hd
    exact hd ▸ hq)
  have hYH' : Y < tm S i := lt_of_le_not_ge hYH fun h => hq.one_lt.ne'
    (hYq ▸ relIndex_eq_one.2 h)
  obtain ⟨T, hl, hT, hs, _, _, hR⟩ := exists_insert_normal hN hS hi hY hKY' hYH'
  have := hmax T ⟨hT, hs, factorsHave_iff.2 (hR CyclicFactor (factorsHave_iff.1 hF)
    (cyclicFactor_of_prime (primeFactor_iff.2 (hYq ▸ hq)))
    (cyclicFactor_of_injective (inclusion hYH) (fun _ => Iff.rfl) hc))⟩
  omega

/-- (b) ⇒ (c): a normal series with factors of prime order cannot be refined. -/
theorem isChief_of_prime_steps {S : Series G} (hN : S.IsNormal)
    (hF : S.FactorsHave fun Q _ => (Nat.card Q).Prime) : S.IsChief := by
  refine isChief_iff.2 ⟨hN, fun i hi => ?_⟩
  have hK := isNormal_iff.1 hN (i + 1)
  have hp := primeFactor_iff.1 (factorsHave_iff.1 hF i hi)
  refine ⟨isNormal_iff.1 hN i, hK, lt_of_le_not_ge (tm_antitone S i.le_succ) fun h =>
    hp.one_lt.ne' (relIndex_eq_one.2 h), fun L _ ⟨h1, h2⟩ => ?_⟩
  have hd := relIndex_dvd_of_le_left (tm S i) h1.le
  have hm := relIndex_mul_relIndex _ _ _ h1.le h2.le
  rcases (Nat.dvd_prime hp).1 (Dvd.intro _ hm) with h | h
  · exact h1.not_ge (relIndex_eq_one.1 h)
  · rw [h] at hm
    exact h2.not_ge (relIndex_eq_one.1 (Nat.eq_of_mul_eq_mul_left hp.pos (hm.trans (mul_one _).symm)))

/-- Two series that refine each other are equal. -/
theorem eq_of_refines {S T : Series G} (h : T.Refines S) (h' : S.Refines T) : S = T := by
  have low : ∀ {S T : Series G} {j : ℕ → ℕ}, (∀ i < S.length, j i < j (i + 1)) →
      ∀ i ≤ S.length, i ≤ j i := fun hs i => by
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih => intro hi; have := ih (by omega); have := hs i hi; omega
  obtain ⟨j, _, hl, hs, ht⟩ := refines_iff.1 h
  obtain ⟨j', _, hl', hs', _⟩ := refines_iff.1 h'
  have e : S.length = T.length := le_antisymm (hl ▸ low (T := T) hs _ le_rfl)
    (hl' ▸ low (T := S) hs' _ le_rfl)
  have up : ∀ d ≤ S.length, j (S.length - d) ≤ S.length - d := fun d => by
    induction d with
    | zero => intro _; rw [Nat.sub_zero, hl, e]
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hs (S.length - (d + 1)) (by omega)
      rw [show S.length - (d + 1) + 1 = S.length - d by omega] at h2
      omega
  refine series_ext e fun i hi => ?_
  have h1 := low (T := T) hs i hi
  have h2 := up (S.length - i) (by omega)
  rw [show S.length - (S.length - i) = i by omega] at h2
  rw [ht i hi, le_antisymm h2 h1]

/-- A chief series is equal to each normal refinement of it, once repeated terms are deleted. -/
theorem reduced_eq_of_chief {S T : Series G} (hS : S.IsChief) (hT : T.IsNormal)
    (h : T.Refines S) : reduced T = S := by
  have hr := reduced_refines hS.2.1 h
  refine (eq_of_refines hr (refines_of_strict (reduced_strict T) hS.2.1 fun i => ?_)).symm
  by_contra hc
  exact hS.2.2 _ (reduced_isNormal hT) ⟨hr, i, fun k e => hc ⟨k, e⟩⟩

theorem grid_isNormal {S T : Series G} (hS : S.IsNormal) (hT : T.IsNormal) (h : 1 ≤ T.length) :
    (grid S T h).IsNormal := fun p => by
  change (cell S T _ _).Normal
  have h1 := isNormal_iff.1 hS
  have h2 := isNormal_iff.1 hT
  have := h1 (p / T.length + 1)
  have := h1 (p / T.length)
  have := h2 (p % T.length)
  unfold cell
  infer_instance

/-- `grp.series.chief-jordan-holder`, without the action of `G`: two chief series of `G` have
isomorphic factors, up to order. The grids of Schreier's theorem consist of normal subgroups. -/
theorem chief_equivalent [Nontrivial G] {S T : Series G} (hS : S.IsChief) (hT : T.IsChief) :
    S.Equivalent T := by
  have h := one_le_length S
  have h' := one_le_length T
  have e := reduced_equivalent (grid_equivalent (isSubnormal_of_isNormal hS.1)
    (isSubnormal_of_isNormal hT.1) h h')
  rwa [reduced_eq_of_chief hS (grid_isNormal hS.1 hT.1 h') (grid_refines h'),
    reduced_eq_of_chief hT (grid_isNormal hT.1 hS.1 h) (grid_refines h)] at e

/-- (c) ⇒ (d): all chief series have the same factors. -/
theorem prime_of_equivalent {S T : Series G} (hS : S.IsChief) (hT : T.IsChief)
    (hF : S.FactorsHave fun Q _ => (Nat.card Q).Prime) :
    T.FactorsHave fun Q _ => (Nat.card Q).Prime := by
  rcases subsingleton_or_nontrivial G with hG | hG
  · intro i
    exact (hT.2.1 i (Subsingleton.elim _ _)).elim
  · obtain ⟨σ, hσ⟩ := chief_equivalent hS hT
    intro i
    have := hσ (σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    exact factorHas_of_iso (P := fun Q _ => (Nat.card Q).Prime)
      (fun Q R _ _ ⟨e⟩ h => Nat.card_congr e.toEquiv ▸ h) this (hF _)

/-- `grp.solvable.supersolvable-chief-factors.proof-refine-and-compare`. -/
theorem chief_factors_by_refinement (G : Type u) [Group G] [Finite G] : Claim G := by
  have ab : IsSupersolvable G → _ := prime_steps_of_cyclic
  have bc : (∃ S : Series G, S.IsNormal ∧ S.FactorsHave fun Q _ => (Nat.card Q).Prime) →
      ∃ S : Series G, S.IsChief ∧ S.FactorsHave fun Q _ => (Nat.card Q).Prime :=
    fun ⟨S, hN, hF⟩ => ⟨S, isChief_of_prime_steps hN hF, hF⟩
  have cd : (∃ S : Series G, S.IsChief ∧ S.FactorsHave fun Q _ => (Nat.card Q).Prime) →
      ∀ S : Series G, S.IsChief → S.FactorsHave fun Q _ => (Nat.card Q).Prime :=
    fun ⟨_, hS, hF⟩ _ hT => prime_of_equivalent hS hT hF
  refine ⟨?_, fun hG N hN => minimalNormal_prime (cd (bc (ab hG))) hN⟩
  tfae_have 1 → 2 := ab
  tfae_have 2 → 3 := bc
  tfae_have 3 → 4 := cd
  tfae_have 4 → 1 := fun h =>
    let ⟨S, hS, hF⟩ := chief_of_all h
    ⟨S, hS.1, fun i => cyclicFactor_of_prime (hF i)⟩
  tfae_finish

end ProofB

end Arche.Lessons.Solvable.SupersolvableChiefFactors

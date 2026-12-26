import Arche.Lessons.GroupSeries.ChiefByFactors
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
Every normal series without repeated terms of a finite group refines to a chief series: by taking a
refinement of greatest length, and by induction with a minimal normal subgroup at the bottom. The
first argument is stated for any group in which the lengths are bounded.
-/

namespace Arche.Lessons.GroupSeries.ChiefSeriesExist

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.ChiefByFactors

universe u

section Bounded

variable {G : Type u} [Group G]

/-- A chief series, in terms of the terms with natural indices. -/
theorem isChief_iff_tm {S : Series G} : S.IsChief ↔ (∀ i, (tm S i).Normal) ∧
    (∀ i < S.length, tm S (i + 1) < tm S i) ∧
    ∀ i < S.length, ∀ X : Subgroup G, X.Normal → ¬ (tm S (i + 1) < X ∧ X < tm S i) := by
  constructor
  · intro h
    refine ⟨isNormal_iff.1 h.1, fun i hi => tm_lt_of_strict h.2.1 i.lt_succ_self hi,
      fun i hi X hX => ?_⟩
    simpa only [term_succ, term_castSucc] using no_between_of_isChief h ⟨i, hi⟩ X hX
  · rintro ⟨h1, h2, h3⟩
    refine isChief_of_no_between (isNormal_iff.2 h1) (strict_iff.2 fun i hi => (h2 i hi).ne) ?_
    intro i X hX
    rw [term_succ, term_castSucc]
    exact h3 i i.2 X hX

/-- Part 2 of Proof A: if the lengths of the normal series without repeated terms are bounded, a
refinement of greatest length of a given one is a chief series. -/
theorem exists_chief_refinement {n : ℕ}
    (hb : ∀ T : Series G, T.IsNormal → T.Strict → T.length ≤ n) {S : Series G} (hS : S.IsNormal)
    (hs : S.Strict) : ∃ T : Series G, T.IsChief ∧ T.Refines S := by
  classical
  let P : ℕ → Prop := fun k => ∃ T : Series G, T.IsNormal ∧ T.Strict ∧ T.Refines S ∧ T.length = k
  obtain ⟨T, hT, ht, hr, hl⟩ := Nat.findGreatest_spec (P := P) (hb S hS hs)
    ⟨S, hS, hs, refines_refl S, rfl⟩
  refine ⟨T, ⟨hT, ht, fun T' hT' ⟨hr', k, hk⟩ => ?_⟩, hr⟩
  -- `T'` without its repeated terms still refines `T` and has a further term, so it is longer
  have h1 := reduced_refines ht hr'
  have h2 : (reduced T').length ≤ T.length := by
    rw [hl]
    exact Nat.le_findGreatest (hb _ (reduced_isNormal hT') (reduced_strict T'))
      ⟨_, reduced_isNormal hT', reduced_strict T', refines_trans hr h1, rfl⟩
  obtain ⟨j, hj, -, -, hjT⟩ := h1
  have onto : Function.Surjective j := by
    refine ((Fintype.bijective_iff_injective_and_card j).2 ⟨hj.injective, ?_⟩).2
    have := Fintype.card_le_of_injective j hj.injective
    simp only [Fintype.card_fin] at this ⊢
    omega
  obtain ⟨i, hi⟩ := onto ⟨jumps T' k, Nat.lt_succ_of_le (jumps_le T' k)⟩
  refine hk i ?_
  rw [hjT i, hi, ← tm_val, ← tm_val]
  exact (tm_reduced_jumps T' k).symm

theorem exists_tm_of_refines {T C : Series G} (h : T.Refines (reduced C)) (i : ℕ) :
    ∃ k ≤ T.length, tm T k = tm C i := by
  obtain ⟨j, _, _, _, hj⟩ := h
  refine ⟨j ⟨jumps C i, Nat.lt_succ_of_le (jumps_le C i)⟩, Nat.le_of_lt_succ (Fin.is_lt _), ?_⟩
  rw [tm_val, ← hj, ← tm_val]
  exact tm_reduced_jumps C i

/-- The series `G ≥ H ≥ K ≥ 1`. -/
def through (H K : Subgroup G) (h : K ≤ H) : Series G :=
  mkSeries 3 (fun i => if i = 0 then ⊤ else if i = 1 then H else if i = 2 then K else ⊥) rfl rfl
    (by intro i hi; interval_cases i <;> simp [h])

theorem through_isNormal {H K : Subgroup G} (hH : H.Normal) (hK : K.Normal) (h : K ≤ H) :
    (through H K h).IsNormal := fun i => by
  change (ite ((i : ℕ) = 0) ⊤ (ite ((i : ℕ) = 1) H (ite ((i : ℕ) = 2) K ⊥))).Normal
  split_ifs <;> infer_instance

/-- Part 3 of Proof A, from part 2: a chief factor is a factor of a chief series. -/
theorem factor_of_chief_series
    (h : ∀ S : Series G, S.IsNormal → S.Strict → ∃ T : Series G, T.IsChief ∧ T.Refines S)
    {H K : Subgroup G} (hc : IsChiefFactor H K) :
    ∃ T : Series G, T.IsChief ∧ ∃ i : Fin T.length, T.term i.castSucc = H ∧ T.term i.succ = K := by
  obtain ⟨hH, hK, hlt, hn⟩ := hc
  obtain ⟨T, hT, hr⟩ := h _ (reduced_isNormal (through_isNormal hH hK hlt.le)) (reduced_strict _)
  obtain ⟨a, ha, ea⟩ := exists_tm_of_refines hr 1
  obtain ⟨b, hb, eb⟩ := exists_tm_of_refines hr 2
  replace ea : tm T a = H := ea.trans (tm_mkSeries (by omega))
  replace eb : tm T b = K := eb.trans (tm_mkSeries (by omega))
  have hab : a < b := lt_of_not_ge fun hle => hlt.not_ge (ea ▸ eb ▸ tm_antitone T hle)
  obtain ⟨h1, h2, -⟩ := isChief_iff_tm.1 hT
  have hle : K ≤ tm T (a + 1) := eb ▸ tm_antitone T hab
  have hlt' : tm T (a + 1) < H := ea ▸ h2 a (by omega)
  have e : tm T (a + 1) = K := by
    by_contra hne
    exact hn _ (h1 _) ⟨lt_of_le_of_ne hle (Ne.symm hne), hlt'⟩
  exact ⟨T, hT, ⟨a, by omega⟩, by rw [term_castSucc]; exact ea, by rw [term_succ]; exact e⟩

/-- Part 3 of Proof A, from part 2: a normal subgroup is a term of a chief series. -/
theorem term_of_chief_series
    (h : ∀ S : Series G, S.IsNormal → S.Strict → ∃ T : Series G, T.IsChief ∧ T.Refines S)
    {N : Subgroup G} (hN : N.Normal) : ∃ T : Series G, T.IsChief ∧ ∃ i, T.term i = N := by
  obtain ⟨T, hT, hr⟩ := h _ (reduced_isNormal (through_isNormal hN hN le_rfl)) (reduced_strict _)
  obtain ⟨a, ha, ea⟩ := exists_tm_of_refines hr 1
  exact ⟨T, hT, ⟨a, by omega⟩, by rw [← tm_val]; exact ea.trans (tm_mkSeries (by omega))⟩

theorem exists_normal_strict (G : Type u) [Group G] :
    ∃ S : Series G, S.IsNormal ∧ S.Strict :=
  ⟨_, reduced_isNormal oneStep_isNormal, reduced_strict _⟩

end Bounded

section LengthBound

variable {G : Type u} [Group G]

/-- Part 1 of Proof A: each index in a strict series is at least `2`, and their product is `|G|`. -/
theorem two_pow_length_le [Finite G] {S : Series G} (hs : S.Strict) :
    2 ^ S.length ≤ Nat.card G := by
  rw [← prod_relIndex S]
  calc 2 ^ S.length = ∏ _i : Fin S.length, 2 := by simp
    _ ≤ _ := Finset.prod_le_prod fun i _ => by
      have h0 : (S.term i.succ).relIndex (S.term i.castSucc) ≠ 0 :=
        Subgroup.index_ne_zero_of_finite
      have h1 : (S.term i.succ).relIndex (S.term i.castSucc) ≠ 1 := fun h =>
        hs i (le_antisymm (S.step i) (Subgroup.relIndex_eq_one.1 h))
      omega

/-- grp.series.chief-series-exists.proof-refine-until-the-length-bound -/
theorem by_length_bound (G : Type u) [Group G] [Finite G] :
    (∀ S : Series G, S.IsNormal → S.Strict → (S.length : ℝ) ≤ Real.logb 2 (Nat.card G)) ∧
    (∀ S : Series G, S.IsNormal → S.Strict → ∃ T : Series G, T.IsChief ∧ T.Refines S) ∧
    (∃ T : Series G, T.IsChief) ∧
    (∀ N : Subgroup G, N.Normal → ∃ T : Series G, T.IsChief ∧ ∃ i, T.term i = N) ∧
    ∀ H K : Subgroup G, IsChiefFactor H K → ∃ T : Series G, T.IsChief ∧
      ∃ i : Fin T.length, T.term i.castSucc = H ∧ T.term i.succ = K := by
  have h2 : ∀ S : Series G, S.IsNormal → S.Strict → ∃ T : Series G, T.IsChief ∧ T.Refines S :=
    fun S => exists_chief_refinement fun T _ ht =>
      (Nat.lt_two_pow_self.le).trans (two_pow_length_le ht)
  refine ⟨fun S _ hs => ?_, h2, ?_, fun N hN => term_of_chief_series h2 hN,
    fun H K hc => factor_of_chief_series h2 hc⟩
  · rw [Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast Nat.card_pos), Real.rpow_natCast]
    exact_mod_cast two_pow_length_le hs
  · obtain ⟨S, hS, hs⟩ := exists_normal_strict G
    exact (h2 S hS hs).imp fun _ h => h.1

end LengthBound

section Induction

variable {G : Type u} [Group G]

/-- A minimal normal subgroup, as the bottom of a chief series. -/
theorem no_between_bot {N : Subgroup G} (hN : MinimalNormal N) (X : Subgroup G) (hX : X.Normal) :
    ¬ (⊥ < X ∧ X < N) := fun ⟨h1, h2⟩ =>
  (hN.2.2 X hX h2.le).elim h1.ne' h2.ne

/-- Part 1 of grp.series.minimal-normal-subgroup-exists. -/
theorem exists_minimalNormal_le [Finite G] {L : Subgroup G} (hL : L.Normal) (h : L ≠ ⊥) :
    ∃ N ≤ L, MinimalNormal N := by
  obtain ⟨N, hle, hN⟩ := (Set.toFinite {N : Subgroup G | N.Normal ∧ N ≠ ⊥}).exists_le_minimal
    (show L ∈ _ from ⟨hL, h⟩)
  exact ⟨N, hle, hN.prop.1, hN.prop.2, fun M hM hMN =>
    or_iff_not_imp_left.2 fun hb => le_antisymm hMN (hN.le_of_le ⟨hM, hb⟩ hMN)⟩

/-- The inverse images `X₀ ≥ ⋯ ≥ X_k = N` of the terms of a series of `G / N`, followed by `1`. -/
def under (N : Subgroup G) [N.Normal] (Q : Series (G ⧸ N)) : Series G :=
  mkSeries (Q.length + 1)
    (fun i => if i ≤ Q.length then (tm Q i).comap (QuotientGroup.mk' N) else ⊥) (by simp) (by simp)
    fun i _ => by
      split_ifs with h h'
      · exact Subgroup.comap_mono (tm_antitone Q i.le_succ)
      · omega
      all_goals exact bot_le

variable {N : Subgroup G} [N.Normal] {Q : Series (G ⧸ N)}

theorem tm_under {i : ℕ} (h : i ≤ Q.length) :
    tm (under N Q) i = (tm Q i).comap (QuotientGroup.mk' N) :=
  (tm_mkSeries (by omega)).trans (ite_eq_left h)

theorem tm_under_last : tm (under N Q) (Q.length + 1) = ⊥ := tm_length (under N Q)

theorem comap_tm_length : (tm Q Q.length).comap (QuotientGroup.mk' N) = N := by
  rw [tm_length, MonoidHom.comap_bot, QuotientGroup.ker_mk']

/-- The correspondence theorem for the steps of a chief series of `G / N`. -/
theorem comap_steps (hQ : Q.IsChief) {i : ℕ} (hi : i < Q.length) :
    (tm Q (i + 1)).comap (QuotientGroup.mk' N) < (tm Q i).comap (QuotientGroup.mk' N) ∧
    ∀ X : Subgroup G, X.Normal → ¬ ((tm Q (i + 1)).comap (QuotientGroup.mk' N) < X ∧
      X < (tm Q i).comap (QuotientGroup.mk' N)) := by
  have hs := QuotientGroup.mk'_surjective N
  obtain ⟨-, h2, h3⟩ := isChief_iff_tm.1 hQ
  refine ⟨(Subgroup.comap_lt_comap_of_surjective hs).2 (h2 i hi), fun X hX ⟨a, b⟩ => ?_⟩
  have e : (X.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = X :=
    comap_inQuotient ((le_comap N _).trans a.le)
  rw [← e, Subgroup.comap_lt_comap_of_surjective hs] at a b
  exact h3 i hi _ (hX.map _ hs) ⟨a, b⟩

theorem under_isChief (hN : MinimalNormal N) (hQ : Q.IsChief) : (under N Q).IsChief := by
  have h1 := (isChief_iff_tm.1 hQ).1
  refine isChief_iff_tm.2 ⟨fun i => ?_, fun i hi => ?_, fun i hi X hX => ?_⟩
  · rcases le_or_gt i Q.length with h | h
    · rw [tm_under h]; exact (h1 i).comap _
    · rw [tm_of_le _ (show (under N Q).length ≤ i from h)]; infer_instance
  · rcases (Nat.le_of_lt_succ hi).lt_or_eq with h | rfl
    · rw [tm_under h.le, tm_under h]; exact (comap_steps hQ h).1
    · rw [tm_under_last, tm_under le_rfl, comap_tm_length]; exact bot_lt_iff_ne_bot.2 hN.2.1
  · rcases (Nat.le_of_lt_succ hi).lt_or_eq with h | rfl
    · rw [tm_under h.le, tm_under h]; exact (comap_steps hQ h).2 X hX
    · rw [tm_under_last, tm_under le_rfl, comap_tm_length]; exact no_between_bot hN X hX

omit [N.Normal] in
theorem card_quotient_lt [Finite G] (hN : N ≠ ⊥) : Nat.card (G ⧸ N) < Nat.card G := by
  rw [N.card_eq_card_quotient_mul_card_subgroup]
  exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.2 hN)

/-- The induction of Proof B on the order of the group. -/
theorem refine_by_induction (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n →
    ∀ S : Series G, S.IsNormal → S.Strict → ∃ T : Series G, T.IsChief ∧ T.Refines S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro G _ _ rfl S hS hs
    rcases Nat.eq_zero_or_pos S.length with h0 | h0
    · -- the series of length `0`
      exact ⟨S, isChief_iff_tm.2 ⟨isNormal_iff.1 hS, fun i hi => by omega, fun i hi => by omega⟩,
        refines_refl S⟩
    have hne : tm S (S.length - 1) ≠ ⊥ := fun e =>
      strict_iff.1 hs (S.length - 1) (by omega) (by
        rw [e, show S.length - 1 + 1 = S.length by omega, tm_length])
    obtain ⟨N, hle, hN⟩ := exists_minimalNormal_le (isNormal_iff.1 hS (S.length - 1)) hne
    have := hN.1
    have hf := QuotientGroup.mk'_surjective N
    -- the images `Gᵢ / N`, without the repeated term
    obtain ⟨Q, hQ, hr⟩ := ih _ (card_quotient_lt hN.2.1) (G ⧸ N) rfl
      (reduced (image S _ hf)) (reduced_isNormal (image_isNormal hS hf)) (reduced_strict _)
    refine ⟨under N Q, under_isChief hN hQ, refines_of_strict hs (under_isChief hN hQ).2.1 ?_⟩
    intro i
    rcases (Nat.le_of_lt_succ i.2).lt_or_eq with hi | hi
    · obtain ⟨k, hk, e⟩ := exists_tm_of_refines hr i
      refine ⟨⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hk)⟩, ?_⟩
      rw [← tm_val, ← tm_val]
      refine Eq.symm ((tm_under hk).trans ?_)
      rw [e, tm_image]
      exact comap_inQuotient (hle.trans (tm_antitone S (by omega)))
    · refine ⟨Fin.last _, ?_⟩
      rw [(under N Q).last, ← tm_val, hi, tm_length]

/-- grp.series.chief-series-exists.proof-minimal-normal-subgroup-and-induction -/
theorem by_minimal_normal_subgroup (G : Type u) [Group G] [Finite G] :
    (∀ S : Series G, S.IsNormal → S.Strict → ∃ T : Series G, T.IsChief ∧ T.Refines S) ∧
    ∃ T : Series G, T.IsChief := by
  refine ⟨refine_by_induction _ G rfl, ?_⟩
  obtain ⟨S, hS, hs⟩ := exists_normal_strict G
  exact (refine_by_induction _ G rfl S hS hs).imp fun _ h => h.1

end Induction

end Arche.Lessons.GroupSeries.ChiefSeriesExist

import Arche.Lessons.GroupSeries.CompositionSeriesChainConditions
import Arche.Lessons.GroupSeries.OperatorNormalSubgroup

/-!
In a group with a composition series every subnormal series without repeated terms refines to a
composition series: by Schreier's refinement theorem, and by induction through the first term.
Subnormal subgroups and quotients then have composition series too.
-/

namespace Arche.Lessons.GroupSeries.RefineToComposition

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.UnrefinableSeries Arche.Lessons.GroupSeries.SchreierRefinement
open Arche.Lessons.GroupSeries.OperatorJordanHolder (eq_of_refines length_of_subsingleton)

universe u

/-- Part 1 of grp.series.refine-to-composition-series, for a composition series `C` of `G`. -/
def PartOne {G : Type u} [Group G] (C : Series G) : Prop :=
  ∀ S : Series G, S.IsSubnormal → S.Strict →
    S.length ≤ C.length ∧ ∃ T : Series G, T.IsComposition ∧ T.Refines S

/-- Part 2 of grp.series.refine-to-composition-series. -/
def PartTwo (G : Type u) [Group G] : Prop :=
  (∀ A : Subgroup G, A.IsSubnormal → ∃ T : Series A, T.IsComposition) ∧
    ∀ (N : Subgroup G) [N.Normal], ∃ Q : Series (G ⧸ N), Q.IsComposition

section Common

variable {G : Type u} [Group G]

/-- The part of a series below its term `p`. -/
def below (S : Series G) (p : ℕ) : Series (tm S p) :=
  mkSeries (S.length - p) (fun i => (tm S (p + i)).subgroupOf (tm S p)) (by simp)
    (by rw [tm_of_le S (show S.length ≤ p + (S.length - p) by omega)]; simp)
    fun i _ => Subgroup.comap_mono (tm_antitone S (by omega))

theorem below_isComposition {S : Series G} (hS : S.IsComposition) (p : ℕ) :
    (below S p).IsComposition := factorsHave_iff.2 fun i hi => by
  have hi : i < S.length - p := hi
  rw [show tm (below S p) i = _ from tm_mkSeries hi.le,
    show tm (below S p) (i + 1) = _ from tm_mkSeries hi, ← add_assoc]
  exact factorHas_of_iso isSimpleGroup_invariant (factorIso_symm (factorIso_subgroupOf
    (tm_antitone S (Nat.le_add_right p i))
    (isSubnormal_iff.1 (isSubnormal_of_factorsHave hS) (p + i) (by omega))))
    (factorsHave_iff.1 hS (p + i) (by omega))

/-- The part of a series above its normal term `N`, taken modulo `N`. -/
def above (S : Series G) {p : ℕ} {N : Subgroup G} [N.Normal] (h : tm S p = N) : Series (G ⧸ N) :=
  mkSeries p (fun i => (tm S i).map (QuotientGroup.mk' N))
    (by simp [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)])
    (by rw [h]; exact (Subgroup.map_eq_bot_iff _).2 (QuotientGroup.ker_mk' N).ge)
    fun i _ => Subgroup.map_mono (tm_antitone S i.le_succ)

theorem above_isComposition {S : Series G} (hS : S.IsComposition) {p : ℕ} {N : Subgroup G}
    [N.Normal] (h : tm S p = N) (hp : p ≤ S.length) : (above S h).IsComposition :=
  factorsHave_iff.2 fun i hi => by
    have hi : i < p := hi
    rw [above, tm_mkSeries hi.le, tm_mkSeries hi]
    have hn := isSubnormal_iff.1 (isSubnormal_of_factorsHave hS) i (by omega)
    have hN : N ≤ tm S (i + 1) := h ▸ tm_antitone S hi
    exact factorHas_of_iso isSimpleGroup_invariant (factorIso_map (QuotientGroup.mk' N) hn
      (fun x _ hx => hN ((QuotientGroup.eq_one_iff x).1 hx)) (tm_antitone S i.le_succ))
      (factorsHave_iff.1 hS i (by omega))

/-- A subnormal subgroup is a term of a composition series, if part 1 holds. -/
theorem exists_through {C : Series G} (h : PartOne C) {A : Subgroup G} (hA : A.IsSubnormal) :
    ∃ T : Series G, T.IsComposition ∧ ∃ p ≤ T.length, tm T p = A := by
  obtain ⟨S, hS, hk⟩ := CompositionSeriesChainConditions.exists_series_through (m := 0)
    (H := fun _ => A) (fun _ _ _ => le_rfl) fun _ => hA
  obtain ⟨k, hk⟩ := hk 0
  obtain ⟨_, T, hT, hr⟩ := h _ (reduced_isSubnormal hS) (reduced_strict S)
  obtain ⟨j, _, _, _, hj⟩ := hr
  refine ⟨T, hT, j ⟨jumps S k, Nat.lt_succ_of_le (jumps_le S k)⟩, Nat.le_of_lt_succ (Fin.is_lt _), ?_⟩
  rw [tm_val, ← hj, ← hk, ← tm_reduced_jumps, ← tm_val]

/-- Part 2 follows from part 1: take the part of a composition series below, or above, a term. -/
theorem partTwo_of_partOne {C : Series G} (h : PartOne C) : PartTwo G := by
  refine ⟨fun A hA => ?_, fun N hN => ?_⟩
  · obtain ⟨T, hT, p, _, rfl⟩ := exists_through h hA
    exact ⟨_, below_isComposition hT p⟩
  · obtain ⟨T, hT, p, hp, e⟩ := exists_through h (Subgroup.Normal.isSubnormal hN)
    exact ⟨_, above_isComposition hT e hp⟩

end Common

section ProofA

variable {G : Type u} [Group G]

/-- A subnormal refinement of a composition series has no new terms, so without its repeated terms
it is the composition series itself. -/
theorem reduced_eq {C T : Series G} (hC : C.IsComposition) (hT : T.IsSubnormal)
    (h : T.Refines C) : reduced T = C := by
  have hc := strict_of_isComposition hC
  have hr := reduced_refines hc h
  refine eq_of_refines hr (refines_of_strict (reduced_strict T) hc fun k => ?_)
  by_contra hno
  exact (isComposition_iff_unrefinable C (isSubnormal_of_factorsHave hC) hc).1 hC
    ⟨_, reduced_isSubnormal hT, hr, k, fun i e => hno ⟨i, e⟩⟩

/-- grp.series.refine-to-composition-series.proof-refine-against-a-composition-series -/
theorem refine_against_composition_series (G : Type u) [Group G] (C : Series G)
    (hC : C.IsComposition) : PartOne C ∧ PartTwo G := by
  have h1 : PartOne C := fun S hS hs => by
    have hCs := isSubnormal_of_factorsHave hC
    have hc := strict_of_isComposition hC
    rcases subsingleton_or_nontrivial G with _ | _
    · have h0 := length_of_subsingleton hs
      exact ⟨by omega, S, fun i => absurd i.2 (by omega), refines_refl S⟩
    · obtain ⟨C', S', hC', hS', hrC, hrS, e⟩ :=
        (schreier_by_grid C S hCs hS (one_le_length C) (one_le_length S)).1
      have e := reduced_equivalent e
      rw [reduced_eq hC hC' hrC] at e
      have hr := reduced_refines hs hrS
      refine ⟨(length_eq_of_equivalent e).symm ▸
        OperatorJordanHolder.length_le_of_refines hr, _, ?_, hr⟩
      obtain ⟨σ, hσ⟩ := equivalent_symm e
      exact fun i => factorHas_of_iso isSimpleGroup_invariant (factorIso_symm (hσ i)) (hC (σ i))
  exact ⟨h1, partTwo_of_partOne h1⟩

end ProofA

section ProofB

/-- Composition series are the operator composition series for an empty set of operators. -/
theorem isComposition_iff_op {G : Type u} [Group G] {op : PEmpty.{1} → G →* G} {S : Series G} :
    S.IsComposition ↔ IsOpComposition op S := by
  rw [OperatorJordanHolder.isOpComposition_iff, Series.IsComposition, factorsHave_iff]
  have ha : ∀ H : Subgroup G, Admissible op H := fun _ w => w.elim
  constructor
  · refine fun h => ⟨fun _ => ha _, fun i hi => ?_⟩
    obtain ⟨a, b, c⟩ := (factorHas_isSimpleGroup_iff (tm_antitone S i.le_succ)).1 (h i hi)
    exact ⟨a, b, fun X h1 h2 h3 _ => c X h1 h2 h3⟩
  · rintro ⟨_, h⟩ i hi
    obtain ⟨a, b, c⟩ := h i hi
    exact (factorHas_isSimpleGroup_iff (tm_antitone S i.le_succ)).2
      ⟨a, b, fun X h1 h2 h3 => c X h1 h2 h3 (ha X)⟩

/-- Part (b) of x.grp.series.composition-series.13: a composition series of `G`, cut along `N`, gives
composition series of `N` and of `G / N` whose lengths add up. -/
theorem cut {G : Type u} [Group G] {C : Series G} (hC : C.IsComposition) (N : Subgroup G)
    [N.Normal] : ∃ (T : Series N) (Q : Series (G ⧸ N)), T.IsComposition ∧ Q.IsComposition ∧
      T.length + Q.length = C.length := by
  obtain ⟨h1, h2, σ, _⟩ := OperatorNormalSubgroup.induced (op := fun w : PEmpty.{1} => w.elim)
    (isComposition_iff_op.1 hC) N fun w => w.elim
  exact ⟨_, _, isComposition_iff_op.2 h1, isComposition_iff_op.2 h2,
    by simpa using (Fintype.card_congr σ).symm⟩

/-- Part 1 by strong induction on the length of a composition series, for all groups at once. -/
theorem partOne_by_induction (n : ℕ) : ∀ (G : Type u) [Group G] (C : Series G), C.IsComposition →
    C.length = n → PartOne C := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ C hC hn S hS hs
    rcases subsingleton_or_nontrivial G with _ | _
    · have h0 := length_of_subsingleton hs
      exact ⟨by omega, S, fun i => absurd i.2 (by omega), refines_refl S⟩
    have hk := one_le_length S
    -- `N = S₁` is a proper normal subgroup of `G`
    have hN : (tm S 1).Normal := by
      have := isSubnormal_iff.1 hS 0 hk
      rw [tm_zero] at this
      exact ⟨fun k hk g => normalIn_iff.1 this g trivial k hk trivial⟩
    have hne : tm S 1 ≠ ⊤ := fun e => strict_iff.1 hs 0 hk (e.trans (tm_zero S).symm)
    have : Nontrivial (G ⧸ tm S 1) := QuotientGroup.nontrivial_iff.2 hne
    obtain ⟨A, Q, hA, hQ, hl⟩ := cut hC (tm S 1)
    have hb := one_le_length Q
    -- the tail of `S` is a series of `N` without repetition
    have ht : (tail S).Strict := strict_iff.2 fun i hi e => by
      have hi : i + 1 < S.length := Nat.add_lt_of_lt_sub hi
      exact strict_iff.1 hs _ hi (le_antisymm (tm_antitone S (Nat.le_succ _))
        ((factorIso_le_iff (tail_factor hS hi)).1 e.ge))
    obtain ⟨hle, V, hV, hr⟩ := ih A.length (by omega) _ A hA rfl _ (tail_isSubnormal hS) ht
    have hle : S.length - 1 ≤ A.length := hle
    exact ⟨by omega, splice Q V, splice_factorsHave isSimpleGroup_invariant hQ hV,
      splice_refines hb hk hr⟩

/-- grp.series.refine-to-composition-series.proof-induct-through-the-first-term -/
theorem induct_through_first_term (G : Type u) [Group G] (C : Series G) (hC : C.IsComposition) :
    PartOne C ∧ PartTwo G :=
  have h := partOne_by_induction C.length G C hC rfl
  ⟨h, partTwo_of_partOne h⟩

end ProofB

end Arche.Lessons.GroupSeries.RefineToComposition

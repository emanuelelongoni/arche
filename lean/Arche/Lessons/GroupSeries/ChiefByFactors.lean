import Mathlib.Data.List.TFAE
import Arche.Lessons.GroupSeries.Tools

/-!
# Chief series by their factors

A factor `H / K` is a chief factor of `G` exactly when it is a minimal normal subgroup of `G / K`,
and the chief series are the strict normal series all of whose factors are chief.
-/

namespace Arche.Lessons.GroupSeries.ChiefByFactors

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools

universe u

variable {G : Type u} [Group G]

/-- `H / K` as a subgroup of `G / K`. -/
abbrev inQuotient (H K : Subgroup G) [K.Normal] : Subgroup (G ⧸ K) := H.map (QuotientGroup.mk' K)

/-- The correspondence theorem: `X ↦ X / K` and the inverse image undo each other above `K`. -/
theorem comap_inQuotient {X K : Subgroup G} [K.Normal] (h : K ≤ X) :
    (inQuotient X K).comap (QuotientGroup.mk' K) = X := by
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 h]

theorem inQuotient_comap (K : Subgroup G) [K.Normal] (M : Subgroup (G ⧸ K)) :
    inQuotient (M.comap (QuotientGroup.mk' K)) K = M :=
  Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) M

theorem inQuotient_self (K : Subgroup G) [K.Normal] : inQuotient K K = ⊥ :=
  QuotientGroup.map_mk'_self K

theorem le_comap (K : Subgroup G) [K.Normal] (M : Subgroup (G ⧸ K)) :
    K ≤ M.comap (QuotientGroup.mk' K) := fun x hx => by
  rw [Subgroup.mem_comap, show QuotientGroup.mk' K x = 1 from (QuotientGroup.eq_one_iff x).2 hx]
  exact one_mem M

/-- Part 1: the normal subgroups of `G / K` inside `H / K` are the `X / K` with `X ⊴ G` and
`K ≤ X ≤ H`. -/
theorem chiefFactor_iff {H K : Subgroup G} (hH : H.Normal) [hK : K.Normal] (hlt : K < H) :
    IsChiefFactor H K ↔ MinimalNormal (inQuotient H K) := by
  constructor
  · rintro ⟨-, -, -, h⟩
    refine ⟨hH.map _ (QuotientGroup.mk'_surjective K), fun e => hlt.ne ?_, fun M hM hMH => ?_⟩
    · rw [← comap_inQuotient hlt.le, e, ← inQuotient_self K, comap_inQuotient le_rfl]
    · have h1 : M.comap (QuotientGroup.mk' K) ≤ H := by
        rw [← comap_inQuotient hlt.le]; exact Subgroup.comap_mono hMH
      by_cases e : K = M.comap (QuotientGroup.mk' K)
      · left; rw [← inQuotient_comap K M, ← e, inQuotient_self]
      · right
        rw [← inQuotient_comap K M]
        congr 1
        by_contra e'
        exact h _ (hM.comap _) ⟨lt_of_le_of_ne (le_comap K M) e, lt_of_le_of_ne h1 e'⟩
  · rintro ⟨-, -, h⟩
    refine ⟨hH, hK, hlt, fun X hX ⟨h1, h2⟩ => ?_⟩
    rcases h (inQuotient X K) (hX.map _ (QuotientGroup.mk'_surjective K))
      (Subgroup.map_mono h2.le) with e | e
    · refine h1.ne ?_
      rw [← comap_inQuotient h1.le, e, ← inQuotient_self K, comap_inQuotient le_rfl]
    · refine h2.ne ?_
      rw [← comap_inQuotient h1.le, ← comap_inQuotient hlt.le, e]

/-- The series `S` with `X` inserted between the terms `i` and `i + 1`. -/
def insertTerm (S : Series G) (i : ℕ) (hi : i < S.length) (X : Subgroup G) (h : tm S (i + 1) ≤ X)
    (h' : X ≤ tm S i) : Series G :=
  mkSeries (S.length + 1) (fun j => if j ≤ i then tm S j else if j = i + 1 then X else tm S (j - 1))
    (by simp) (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp) (fun j _ => by
      rcases lt_trichotomy j i with hj | rfl | hj
      · rw [ite_eq_left (by omega), ite_eq_left hj.le]; exact tm_antitone S j.le_succ
      · rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left le_rfl]; exact h'
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        split_ifs with e
        · subst e; exact h
        · exact tm_antitone S (by omega))

theorem insertTerm_isNormal {S : Series G} (hS : S.IsNormal) {i : ℕ} (hi : i < S.length)
    {X : Subgroup G} (hX : X.Normal) (h : tm S (i + 1) ≤ X) (h' : X ≤ tm S i) :
    (insertTerm S i hi X h h').IsNormal := fun j => by
  change (if (j : ℕ) ≤ i then tm S j else if (j : ℕ) = i + 1 then X else tm S (j - 1)).Normal
  split_ifs
  exacts [isNormal_iff.1 hS _, hX, isNormal_iff.1 hS _]

theorem insertTerm_refines (S : Series G) {i : ℕ} (hi : i < S.length)
    {X : Subgroup G} (h : tm S (i + 1) ≤ X) (h' : X ≤ tm S i) :
    (insertTerm S i hi X h h').Refines S := by
  refine refines_iff.2 ⟨fun j => if j ≤ i then j else j + 1, by simp, ?_, fun j _ => ?_,
    fun j hj => ?_⟩
  · exact ite_eq_right (by omega)
  · dsimp only; split_ifs <;> omega
  · dsimp only
    split_ifs with e
    · exact ((tm_mkSeries (by omega)).trans (ite_eq_left e)).symm
    · refine ((tm_mkSeries (by omega)).trans ?_).symm
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

/-- (i) ⇒ (ii), by contraposition: a normal subgroup strictly between two consecutive terms can be
inserted, and it is not a term of the strict series. -/
theorem no_between_of_isChief {S : Series G} (h : S.IsChief) (i : Fin S.length) (X : Subgroup G)
    (hX : X.Normal) : ¬ (S.term i.succ < X ∧ X < S.term i.castSucc) := by
  rw [term_succ, term_castSucc]
  rintro ⟨h1, h2⟩
  refine h.2.2 _ (insertTerm_isNormal h.1 i.2 hX h1.le h2.le)
    ⟨insertTerm_refines S i.2 h1.le h2.le, ⟨i + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.2)⟩,
      fun j e => ?_⟩
  have e' : X = tm S j := by
    rw [tm_val, ← e]
    exact ((ite_eq_right (by simp)).trans (ite_eq_left rfl)).symm
  rcases le_or_gt (j : ℕ) i with hj | hj
  · exact absurd (tm_antitone S hj) (e' ▸ h2).not_ge
  · exact absurd (tm_antitone S hj) (e' ▸ h1).not_ge

/-- (ii) ⇒ (i), by contraposition: a term `X` of a refinement stands between the places of two
consecutive terms of the series. -/
theorem isChief_of_no_between {S : Series G} (hS : S.IsNormal) (hs : S.Strict)
    (h : ∀ (i : Fin S.length) (X : Subgroup G), X.Normal →
      ¬ (S.term i.succ < X ∧ X < S.term i.castSucc)) : S.IsChief := by
  refine ⟨hS, hs, fun T hT ⟨hr, p, hp⟩ => ?_⟩
  obtain ⟨j, h0, hl, -, ht⟩ := refines_iff.1 hr
  have hX : ∀ i ≤ S.length, tm T p ≠ tm S i := fun i hi e => by
    exact hp ⟨i, Nat.lt_succ_of_le hi⟩ (by rw [← tm_val, ← tm_val]; exact e)
  have key : ∀ i ≤ S.length, (p : ℕ) ≤ j i → ∃ m < S.length, j m ≤ p ∧ (p : ℕ) ≤ j (m + 1) := by
    intro i
    induction i with
    | zero =>
      intro hi hpi
      refine absurd ?_ (hX 0 hi)
      rw [show (p : ℕ) = 0 by omega, tm_zero, tm_zero]
    | succ i ih =>
      intro hi hpi
      rcases le_total (j i) p with h | h
      · exact ⟨i, hi, h, hpi⟩
      · exact ih (by omega) h
  obtain ⟨m, hm, h1, h2⟩ := key S.length le_rfl (by have := p.2; omega)
  refine h ⟨m, hm⟩ (tm T p) (isNormal_iff.1 hT _) ?_
  rw [term_succ, term_castSucc]
  refine ⟨lt_of_le_of_ne ?_ (hX (m + 1) hm).symm, lt_of_le_of_ne ?_ (hX m hm.le)⟩
  · rw [ht _ hm]; exact tm_antitone T h2
  · rw [ht _ hm.le]; exact tm_antitone T h1

/-- For `W = G` acting by conjugation the `W`-subgroups are the normal subgroups. -/
theorem admissible_conj_iff {H : Subgroup G} :
    Admissible (fun g : G => (MulAut.conj g).toMonoidHom) H ↔ H.Normal :=
  ⟨fun h => ⟨fun x hx g => h g x hx⟩, fun h g x hx => h.conj_mem x hx g⟩

/-- grp.series.chief-iff-minimal-normal-factors.proof-correspondence-of-normal-subgroups -/
theorem chief_by_factors (G : Type u) [Group G] :
    (∀ H K : Subgroup G, H.Normal → ∀ _ : K.Normal, K < H →
      (IsChiefFactor H K ↔ MinimalNormal (H.map (QuotientGroup.mk' K)))) ∧
    ∀ (S : Series G) (hS : S.IsNormal), S.Strict → List.TFAE [
      S.IsChief,
      ∀ (i : Fin S.length) (X : Subgroup G), X.Normal →
        ¬ (S.term i.succ < X ∧ X < S.term i.castSucc),
      ∀ i : Fin S.length, IsChiefFactor (S.term i.castSucc) (S.term i.succ),
      ∀ i : Fin S.length, have := hS i.succ
        MinimalNormal ((S.term i.castSucc).map (QuotientGroup.mk' (S.term i.succ))),
      IsOpComposition (fun g : G => (MulAut.conj g).toMonoidHom) S] := by
  refine ⟨fun H K hH _ hlt => chiefFactor_iff hH hlt, fun S hS hs => ?_⟩
  have hlt (i : Fin S.length) : S.term i.succ < S.term i.castSucc :=
    lt_of_le_of_ne (S.step i) (hs i)
  tfae_have 1 ↔ 2 := ⟨no_between_of_isChief, isChief_of_no_between hS hs⟩
  tfae_have 2 ↔ 3 :=
    ⟨fun h i => ⟨hS _, hS _, hlt i, h i⟩, fun h i => (h i).2.2.2⟩
  tfae_have 3 ↔ 4 := forall_congr' fun i =>
    have := hS i.succ
    chiefFactor_iff (hS i.castSucc) (hlt i)
  tfae_have 2 ↔ 5 := by
    constructor
    · refine fun h => ⟨⟨isSubnormal_of_isNormal hS, fun i => admissible_conj_iff.2 (hS i)⟩,
        fun i => ⟨normal_of_normal (hS _), hlt i, fun X h1 h2 _ hX => ?_⟩⟩
      by_contra! hne
      exact h i X (admissible_conj_iff.1 hX)
        ⟨lt_of_le_of_ne h1 hne.1.symm, lt_of_le_of_ne h2 hne.2⟩
    · rintro ⟨-, h⟩ i X hX ⟨h1, h2⟩
      rcases (h i).2.2 X h1.le h2.le (normal_of_normal hX) (admissible_conj_iff.2 hX) with e | e
      · exact h1.ne' e
      · exact h2.ne e
  tfae_finish

end Arche.Lessons.GroupSeries.ChiefByFactors

import Arche.Lessons.GroupSeries.SeriesTools

/-! Deletion of the repeated terms of a series, for `Arche.Lessons.GroupSeries.Tools`: see the list
of lemmas there. -/

namespace Arche.Lessons.GroupSeries.Tools

open Arche.Lessons.GroupSeries.Defs

universe u v

open Series

variable {G : Type u} [Group G] {G' : Type v} [Group G']

section Reduced

open Classical in
/-- The number of steps before position `i` at which the series `S` really descends. -/
noncomputable def jumps (S : Series G) (i : ℕ) : ℕ := Nat.count (fun k => tm S (k + 1) ≠ tm S k) i

theorem tm_eq_of_jumps {S : Series G} {i j : ℕ} (hij : i ≤ j) (h : jumps S i = jumps S j) :
    tm S j = tm S i := by
  classical
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h1 : jumps S i ≤ jumps S j := Nat.count_monotone _ hij
    have h2 : jumps S (j + 1) = jumps S j + if tm S (j + 1) ≠ tm S j then 1 else 0 := by
      unfold jumps; convert Nat.count_succ _ _
    split_ifs at h2 with hj
    · omega
    · rw [not_not.1 hj, ih (by omega)]

theorem jumps_zero (S : Series G) : jumps S 0 = 0 := by classical exact Nat.count_zero _

theorem jumps_monotone (S : Series G) : Monotone (jumps S) := by
  classical exact Nat.count_monotone _

theorem exists_jump {S : Series G} {k : ℕ} (h : k < jumps S S.length) : ∃ i < S.length,
    jumps S i = k ∧ jumps S (i + 1) = k + 1 ∧ tm S (i + 1) ≠ tm S i := by
  classical
  have hc : ∀ hf : (Set.ofPred fun k => tm S (k + 1) ≠ tm S k).Finite, k < hf.toFinset.card :=
    fun hf => lt_of_lt_of_le (by unfold jumps at h; convert h) (Nat.count_le_card hf S.length)
  refine ⟨Nat.nth _ k, Nat.nth_lt_of_lt_count (by unfold jumps at h; convert h), ?_, ?_,
    Nat.nth_mem k hc⟩
  · unfold jumps; convert Nat.count_nth hc
  · unfold jumps; convert Nat.count_nth_succ hc

theorem jumps_le (S : Series G) (i : ℕ) : jumps S i ≤ jumps S S.length := by
  classical
  rcases le_total i S.length with h | h
  · exact Nat.count_monotone _ h
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      refine le_trans (le_of_eq ?_) ih
      unfold jumps
      exact Nat.count_succ_eq_count_iff.2 (not_not.2 (by rw [tm_of_le S hi, tm_of_le S (by omega)]))

theorem exists_jumps_eq (S : Series G) (k : ℕ) : ∃ i, k ≤ jumps S S.length → jumps S i = k := by
  by_cases h : k < jumps S S.length
  · obtain ⟨i, _, hi, _⟩ := exists_jump h; exact ⟨i, fun _ => hi⟩
  · exact ⟨S.length, fun h' => by omega⟩

theorem tm_congr_jumps {S : Series G} {i j : ℕ} (h : jumps S i = jumps S j) : tm S i = tm S j :=
  (le_total i j).elim (fun hij => (tm_eq_of_jumps hij h).symm) fun hij => tm_eq_of_jumps hij h.symm

/-- The series `S` without its repeated terms. -/
noncomputable def reduced (S : Series G) : Series G :=
  mkSeries (jumps S S.length) (fun k => tm S (exists_jumps_eq S k).choose)
    ((tm_congr_jumps (((exists_jumps_eq S 0).choose_spec (Nat.zero_le _)).trans
      (jumps_zero S).symm)).trans (tm_zero S))
    ((tm_congr_jumps ((exists_jumps_eq S _).choose_spec le_rfl)).trans (tm_length S))
    fun k hk => by
      obtain ⟨i, _, h1, h2, _⟩ := exists_jump hk
      rw [tm_congr_jumps (((exists_jumps_eq S k).choose_spec hk.le).trans h1.symm),
        tm_congr_jumps (((exists_jumps_eq S (k + 1)).choose_spec hk).trans h2.symm)]
      exact tm_antitone S i.le_succ

theorem tm_reduced_jumps (S : Series G) (i : ℕ) : tm (reduced S) (jumps S i) = tm S i :=
  (tm_mkSeries (jumps_le S i)).trans
    (tm_congr_jumps ((exists_jumps_eq S _).choose_spec (jumps_le S i)))

theorem exists_reduced_pos (S : Series G) :
    ∃ e : Fin (reduced S).length ≃o {i : Fin S.length // tm S (i + 1) ≠ tm S i},
      ∀ k : Fin (reduced S).length, tm (reduced S) k = tm S (e k).1 ∧ tm (reduced S) (k + 1) = tm S ((e k).1 + 1) := by
  classical
  choose p hp h1 h2 h3 using fun k : Fin (reduced S).length => exists_jump (S := S) k.2
  have hm : Monotone (jumps S) := jumps_monotone S
  have hs : StrictMono fun k => (⟨⟨p k, hp k⟩, h3 k⟩ :
      {i : Fin S.length // tm S (i + 1) ≠ tm S i}) := fun a b hab => by
    refine lt_of_not_ge fun hle => ?_
    have := hm (show p b ≤ p a from hle)
    rw [h1, h1] at this
    exact absurd hab (not_lt.2 this)
  refine ⟨StrictMono.orderIsoOfSurjective _ hs ?_, fun k => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi⟩
    have hj : jumps S (i + 1) = jumps S i + 1 := by
      unfold jumps; exact Nat.count_succ_eq_succ_count_iff.2 hi
    have hlt : jumps S i < jumps S S.length := by have := jumps_le S (i + 1); omega
    refine ⟨⟨jumps S i, hlt⟩, Subtype.ext (Fin.ext ?_)⟩
    have e1 := h1 ⟨jumps S i, hlt⟩
    have e2 := h2 ⟨jumps S i, hlt⟩
    dsimp only at e1 e2 ⊢
    rcases lt_trichotomy (p ⟨jumps S i, hlt⟩) (i : ℕ) with h | h | h
    · have := hm (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one] at this; omega
    · exact h
    · have := hm (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one] at this; omega
  · have := tm_reduced_jumps S (p k); rwa [h1] at this
  · have := tm_reduced_jumps S (p k + 1); rwa [h2] at this

theorem reduced_strict (S : Series G) : (reduced S).Strict := strict_iff.2 fun k hk => by
  obtain ⟨e, he⟩ := exists_reduced_pos S
  rw [(he ⟨k, hk⟩).1, (he ⟨k, hk⟩).2]; exact (e ⟨k, hk⟩).2

theorem reduced_factorsHave {P : ∀ (Q : Type u) [Group Q], Prop} {S : Series G}
    (h : S.FactorsHave P) : (reduced S).FactorsHave P := factorsHave_iff.2 fun k hk => by
  obtain ⟨e, he⟩ := exists_reduced_pos S
  rw [(he ⟨k, hk⟩).1, (he ⟨k, hk⟩).2]; exact factorsHave_iff.1 h _ (e ⟨k, hk⟩).1.2

theorem reduced_isSubnormal {S : Series G} (h : S.IsSubnormal) : (reduced S).IsSubnormal :=
  isSubnormal_of_factorsHave (P := fun _ _ => True) (reduced_factorsHave fun i => ⟨h i, trivial⟩)

theorem reduced_isNormal {S : Series G} (h : S.IsNormal) : (reduced S).IsNormal := fun _ => h _

theorem reduced_refines {S T : Series G} (hS : S.Strict) (h : T.Refines S) :
    (reduced T).Refines S := by
  obtain ⟨j, _, _, _, hj⟩ := h
  refine refines_of_strict hS (reduced_strict T) fun i =>
    ⟨⟨jumps T (j i), Nat.lt_succ_of_le (jumps_le T _)⟩, ?_⟩
  rw [hj, ← tm_val, ← tm_val, tm_reduced_jumps]

theorem reduced_equivalent {S : Series G} {T : Series G'} (h : S.Equivalent T) :
    (reduced S).Equivalent (reduced T) := by
  obtain ⟨σ, h⟩ := h
  simp only [term_succ, term_castSucc] at h
  obtain ⟨e, he⟩ := exists_reduced_pos S
  obtain ⟨e', he'⟩ := exists_reduced_pos T
  let τ : {i : Fin S.length // tm S (i + 1) ≠ tm S i} ≃
      {i : Fin T.length // tm T (i + 1) ≠ tm T i} := σ.subtypeEquiv fun i => by
    rw [← not_iff_not, not_not, not_not]
    have a := factorIso_le_iff (h i)
    exact ⟨fun hh => le_antisymm (tm_antitone T (Nat.le_succ _)) (a.1 hh.ge),
      fun hh => le_antisymm (tm_antitone S (Nat.le_succ _)) (a.2 hh.ge)⟩
  refine equivalent_of_param (Equiv.refl _) ((e.toEquiv.trans τ).trans e'.symm.toEquiv) fun k => ?_
  have h1 := he k
  have h2 := he' (e'.symm (τ (e k)))
  rw [OrderIso.apply_symm_apply] at h2
  exact factorIso_congr (h (e k).1) h1.1.symm h1.2.symm h2.1.symm h2.2.symm

end Reduced

end Arche.Lessons.GroupSeries.Tools

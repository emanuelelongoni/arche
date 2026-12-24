import Arche.Lessons.Degrees.Stages

/-! # Promises that are broken finitely often (logic.degrees.friedberg-muchnik.proof)

The stages, which are step 1, are in `Stages.lean`. The proof in TauCeti is not used. -/

noncomputable section
open TauCeti.Oracle.Single Encodable Denumerable
open scoped Classical
namespace Arche.Lessons.Degrees.FriedbergMuchnik
open Shared Oracle Stages

/-! ### Step 2: finitely many actions -/

/-- Each `R_i` acts only finitely often. -/
lemma finite_acts (i : ℕ) : ∃ N, ∀ s ≥ N, ¬ Acts s i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    -- after `N` no more important requirement acts
    choose! f hf using ih
    obtain ⟨N, hN⟩ := ((Set.finite_lt_nat i).image f).bddAbove
    have hq {s j : ℕ} (hs : N ≤ s) (hj : j < i) : ¬ Acts s j :=
      hf j hj s ((hN ⟨j, hj, rfl⟩).trans hs)
    by_cases h : ∃ s ≥ N, Acts s i
    · obtain ⟨s, hs, ha⟩ := h
      -- `R_i` stays done
      have hdone : ∀ t ≥ s + 1, (entry t i).2 = true := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => rw [entry_act ha]
        | succ t ht ih =>
          by_cases hi : Acts t i
          · rw [entry_act hi]
          · rw [entry_keep (by have := ha.2; omega) fun j hj => ?_, ih]
            rcases hj.eq_or_lt with rfl | hj
            exacts [hi, hq (by omega) hj]
      refine ⟨s + 1, fun t ht hi => ?_⟩
      have h0 := hi.wants.1
      rw [← entry, hdone t ht] at h0
      exact absurd h0 (by simp)
    · push Not at h
      exact ⟨N, h⟩

/-- After some stage no `R_j` with `j ≤ i` acts. -/
lemma exists_quiet (i : ℕ) : ∃ N ≥ i, ∀ s ≥ N, ∀ j ≤ i, ¬ Acts s j := by
  choose f hf using finite_acts
  obtain ⟨N, hN⟩ := ((Set.finite_le_nat i).image f).bddAbove
  exact ⟨max N i, le_max_right _ _, fun s hs j hj =>
    hf j s ((hN ⟨j, hj, rfl⟩).trans ((le_max_left N i).trans hs))⟩

/-! ### Step 3: all requirements hold -/

/-- If `R_i` has acted with a candidate, it is done as long as it has this candidate. -/
lemma done_of_acts {t s i : ℕ} (h : Acts t i) (hs : t < s) (he : (entry s i).1 = (entry t i).1) :
    (entry s i).2 = true := by
  induction s, hs using Nat.le_induction with
  | base => rw [entry_act h]
  | succ s hs ih =>
    rcases entry_cases s i with ⟨-, -, hc⟩ | ⟨-, hc⟩ | hc
    · rw [hc] at he ⊢; exact ih he
    · rw [hc]
    · obtain ⟨u, h1, h2, h3⟩ := exists_fresh h.2
      rw [hc, h3] at he
      have := (fresh_inj (by have := h.2; omega) h1 he).1
      omega

/-- Only `R_i` puts its candidate into the set. -/
lemma not_mem_put {N i : ℕ} (hN : i ≤ N) (hq : ∀ s ≥ N, entry s i = entry N i)
    (h0 : (entry N i).2 = false) : (entry N i).1 ∉ put (side i) := by
  rintro ⟨u, hu⟩
  have key : ∀ u, (side i, (entry N i).1) ∈ (stage u).1 →
      ∃ v j, Acts v j ∧ (entry N i).1 = (entry v j).1 := by
    intro u
    induction u with
    | zero => simp [stage]
    | succ u ih =>
      exact fun h => (mem_succ.1 h).elim ih fun ⟨j, hj, _, hx⟩ => ⟨u, j, hj, hx⟩
  obtain ⟨v, j, hj, hx⟩ := key u hu
  obtain ⟨t, h1, -, h3⟩ := exists_fresh hN
  obtain ⟨t', h1', -, h3'⟩ := exists_fresh hj.2
  obtain rfl : i = j := (fresh_inj h1 h1' (by rw [← h3, ← h3', hx])).2
  have hmax := hq (max N (v + 1)) (le_max_left _ _)
  have := done_of_acts hj (s := max N (v + 1)) (by omega) (by rw [hmax, hx])
  rw [hmax, h0] at this
  exact absurd this (by simp)

/-- If `R_i` is done, it has acted with its candidate, and no `R_j` with `j ≤ i` has acted since. -/
lemma exists_acts_of_done {s i : ℕ} (h : (entry s i).2 = true) : ∃ t < s, Acts t i ∧
    (entry t i).1 = (entry s i).1 ∧ ∀ u, t < u → u < s → ∀ j ≤ i, ¬ Acts u j := by
  induction s with
  | zero => simp [entry_zero] at h
  | succ s ih =>
    rcases entry_cases s i with ⟨-, hq, he⟩ | ⟨ha, he⟩ | he
    · rw [he] at h ⊢
      obtain ⟨t, h1, h2, h3, h4⟩ := ih h
      refine ⟨t, h1.trans (Nat.lt_succ_self s), h2, h3, fun u hu hus => ?_⟩
      rcases (Nat.lt_succ_iff.1 hus).eq_or_lt with rfl | hus
      exacts [hq, h4 u hu hus]
    · exact ⟨s, Nat.lt_succ_self s, ha, by rw [he], fun u h1 h2 => by omega⟩
    · rw [he] at h; exact absurd h (by simp)

/-- After an action of `R_i` in the stage `t` the candidates of the less important requirements are
chosen after this stage and are larger than `t`. -/
lemma lt_candidate {t u i j : ℕ} (h : Acts t i) (hu : t < u) (hj : i < j) : t < (entry u j).1 := by
  induction u, hu using Nat.le_induction with
  | base => rw [entry_new (.inr ⟨i, hj, h⟩)]; exact (Nat.lt_succ_self t).trans (lt_fresh _ _)
  | succ u hu ih =>
    rcases entry_cases u j with ⟨-, -, he⟩ | ⟨-, he⟩ | he <;> rw [he]
    · exact ih
    · exact ih
    · exact (show t < u + 1 by omega).trans (lt_fresh _ _)

/-- So the answers below `t` are final if no `R_j` with `j ≤ i` acts after the stage `t`. -/
lemma mem_put_iff {t i z : ℕ} (h : Acts t i) (hq : ∀ u > t, ∀ j ≤ i, ¬ Acts u j) (hz : z ≤ t) :
    z ∈ put (!side i) ↔ (!side i, z) ∈ (stage t).1 := by
  refine ⟨fun ⟨u, hu⟩ => ?_, fun h => ⟨t, h⟩⟩
  rcases le_total u t with hut | hut
  · exact stage_mono hut hu
  induction u, hut using Nat.le_induction with
  | base => exact hu
  | succ u hut ih =>
    refine (mem_succ.1 hu).elim ih ?_
    rintro ⟨j, hj, hb, hx⟩
    rcases hut.eq_or_lt with rfl | hut
    · obtain rfl : i = j := h.1.symm.trans hj.1
      simp at hb
    · have := lt_candidate h hut (not_le.1 fun hji => hq u hut j hji hj)
      omega

/-- A finite part of the set is complete after some stage. -/
lemma exists_settled (b : Bool) (m : ℕ) :
    ∃ M, ∀ s ≥ M, ∀ z < m, (b, z) ∈ (stage s).1 ↔ z ∈ put b := by
  have h (z : ℕ) : ∃ M, z ∈ put b → (b, z) ∈ (stage M).1 := by
    by_cases hz : z ∈ put b
    · exact hz.imp fun _ h _ => h
    · exact ⟨0, fun h => absurd h hz⟩
  choose f hf using h
  obtain ⟨M, hM⟩ := ((Set.finite_lt_nat m).image f).bddAbove
  exact ⟨M, fun s hs z hz => ⟨fun h => ⟨s, h⟩, fun h =>
    stage_mono ((hM ⟨z, hz, rfl⟩).trans hs) (hf z h)⟩⟩

/-- Each requirement holds. -/
theorem requirement (i : ℕ) : phi (put (!side i)) (i / 2) ≠ (put (side i)).oracle := by
  intro heq
  obtain ⟨N, hiN, hN⟩ := exists_quiet i
  -- the final candidate
  have hfin : ∀ s ≥ N, entry s i = entry N i := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih => rw [entry_keep (by omega) (hN s hs), ih]
  have hx := congrFun heq (entry N i).1
  rw [Set.oracle_apply, indicator_eq] at hx
  cases h : (entry N i).2 with
  | false =>
    -- `R_i` never acts with this candidate
    have hnot := not_mem_put hiN hfin h
    rw [show chi (put (side i)) (entry N i).1 = false by simp [chi, hnot]] at hx
    obtain ⟨k, d, hd, h0⟩ := Code.exists_evaln_eq_some_of_mem_eval
      (σ := fun z => some (chi (put (!side i)) z).toNat) (fun z y hy => by
        rw [Set.oracle_apply, Part.mem_some_iff, indicator_eq] at hy; rw [hy]) (Part.eq_some_iff.1 hx)
    obtain ⟨M, hM⟩ := exists_settled (!side i) d.use
    let s := max (max N M) k
    have hsN : N ≤ s := (le_max_left N M).trans (le_max_left _ _)
    have hrun : run (stage s).1 s i (entry N i).1 = some 0 := by
      refine Option.map_eq_some_iff.2 ⟨d, Code.evaln_mono (le_max_right _ k)
        (Code.evaln_eq_some_of_eqOn hd fun z hz => ?_), h0⟩
      have := hM s ((le_max_right N M).trans (le_max_left _ _)) z hz
      by_cases hz : z ∈ put (!side i) <;> simp [answer, chi, this, hz]
    have hw : Wants s (stage s) i := by
      rw [Wants, ← entry, hfin s hsN]; exact ⟨h, hrun⟩
    obtain ⟨j, hj, ha⟩ := exists_acts (hiN.trans hsN) hw
    exact hN s hsN j hj ha
  | true =>
    -- `R_i` has acted in the stage `t` with this candidate
    obtain ⟨t, htN, ha, hc, hq⟩ := exists_acts_of_done h
    have hq' : ∀ u > t, ∀ j ≤ i, ¬ Acts u j := fun u hu =>
      (lt_or_ge u N).elim (hq u hu) (hN u)
    have hmem : (entry N i).1 ∈ put (side i) :=
      ⟨t + 1, mem_succ.2 (.inr ⟨i, ha, rfl, hc.symm⟩)⟩
    rw [chi_iff.2 hmem] at hx
    have hrun := ha.wants.2
    rw [← entry, hc] at hrun
    obtain ⟨d, hd, h0⟩ := Option.map_eq_some_iff.1 hrun
    have hval : d.output ∈ phi (put (!side i)) (i / 2) (entry N i).1 := by
      refine Code.evaln_sound hd fun z hz y hy => ?_
      have hiff := mem_put_iff ha hq' (hz.le.trans (Code.evaln_use_le hd))
      rw [Set.oracle_apply, Part.mem_some_iff, indicator_eq, ← Option.some_inj, ← hy]
      by_cases hz : z ∈ put (!side i) <;> simp [answer, chi, ← hiff, hz]
    rw [hx, h0, Part.mem_some_iff] at hval
    exact absurd hval (by simp)

/-- logic.degrees.friedberg-muchnik.proof. There are listable sets `A, B` with `A ≰_T B` and
`B ≰_T A`. -/
theorem friedbergMuchnik : ∃ A B : Set ℕ, (Listable A ∅ ∧ Listable B ∅) ∧ ¬ A ≤ₜ B ∧ ¬ B ≤ₜ A := by
  refine ⟨put true, put false, ⟨listable_put _, listable_put _⟩, ?_, ?_⟩
  · rintro ⟨e, he⟩
    have := requirement (2 * e)
    rw [show side (2 * e) = true by simp [side], show 2 * e / 2 = e by omega] at this
    exact this he
  · rintro ⟨e, he⟩
    have := requirement (2 * e + 1)
    rw [show side (2 * e + 1) = false by simp [side], show (2 * e + 1) / 2 = e by omega] at this
    exact this he

end Arche.Lessons.Degrees.FriedbergMuchnik

import Mathlib

namespace Arche.Lessons.CommutativeRings.Avoidance

variable {R ι : Type*} [CommRing R] (I : Ideal R) (P : ι → Ideal R)

private lemma escape (s : Finset ι) (hp : ∀ t : Finset ι, t ⊆ s →
      2 < t.card → ∃ i ∈ t, (P i).IsPrime)
    (hn : ∀ i ∈ s, ¬ I ≤ P i) : ∃ a ∈ I, ∀ i ∈ s, a ∉ P i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty : s = ∅
    · exact ⟨0, I.zero_mem, by simp [empty]⟩
    have pick : ∃ n ∈ s, 2 < s.card → (P n).IsPrime := by
      by_cases big : 2 < s.card
      · obtain ⟨n, hn, prime⟩ := hp s (Finset.Subset.refl _) big
        exact ⟨n, hn, fun _ => prime⟩
      obtain ⟨n, hn⟩ := Finset.ne_empty_iff_nonempty.mp empty
      exact ⟨n, hn, fun h => (big h).elim⟩
    obtain ⟨n, ns, prime⟩ := pick
    by_cases single : s.erase n = ∅
    · obtain ⟨a, ha, out⟩ := Set.not_subset.mp (hn n ns)
      refine ⟨a, ha, fun i hi => ?_⟩
      have : i = n := by
        by_contra ne
        have := Finset.mem_erase.mpr ⟨ne, hi⟩
        simp [single] at this
      exact this.symm ▸ out
    have choices (i : ι) : ∃ a ∈ I, i ∈ s → ∀ j ∈ s.erase i, a ∉ P j := by
      by_cases hi : i ∈ s
      · obtain ⟨a, ha, h⟩ := ih _ (Finset.erase_ssubset hi)
          (fun t ht => hp t (ht.trans (Finset.erase_subset _ _)))
          (fun j hj => hn j (Finset.mem_of_mem_erase hj))
        exact ⟨a, ha, fun _ => h⟩
      · exact ⟨0, I.zero_mem, fun h => (hi h).elim⟩
    choose x hx outside using choices
    by_cases diag : ∀ i ∈ s, x i ∈ P i
    · let b := ∏ j ∈ s.erase n, x j
      have inside (J : Ideal R) (i : ι) (hi : i ∈ s.erase n) (h : x i ∈ J) : b ∈ J :=
        J.mem_of_dvd (Finset.dvd_prod_of_mem x hi) h
      obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.mp single
      refine ⟨b + x n, I.add_mem (inside I k hk (hx k)) (hx n), ?_⟩
      intro i hi h
      by_cases e : i = n
      · subst i
        have hb : b ∈ P n := by simpa using (P n).sub_mem h (diag n ns)
        have factor : ∃ j ∈ s.erase n, x j ∈ P n := by
          by_cases big : 2 < s.card
          · have := prime big
            exact Ideal.IsPrime.prod_mem_iff.mp hb
          -- With two ideals the product has just one factor.
          have count := Finset.card_erase_add_one ns
          have pos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp single)
          obtain ⟨j, ej⟩ := Finset.card_eq_one.mp (show (s.erase n).card = 1 by omega)
          exact ⟨j, by simp [ej], by simpa [b, ej] using hb⟩
        obtain ⟨j, hj, hjp⟩ := factor
        exact outside j (Finset.mem_of_mem_erase hj) _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm, ns⟩) hjp
      · have hb := inside (P i) i (Finset.mem_erase.mpr ⟨e, hi⟩) (diag i hi)
        exact outside n ns _ (Finset.mem_erase.mpr ⟨e, hi⟩) (by simpa using (P i).sub_mem h hb)
    · push Not at diag
      obtain ⟨i, hi, h⟩ := diag
      refine ⟨x i, hx i, fun j hj => ?_⟩
      by_cases e : j = i
      · exact e.symm ▸ h
      exact outside i hi _ (Finset.mem_erase.mpr ⟨e, hj⟩)

/-- ring.comm.false-avoidance.witness, the remark allowing at most two nonprime ideals.
Every subfamily with at least three indices must include a prime. -/
theorem twoExceptions (s : Finset ι)
    (hp : ∀ t : Finset ι, t ⊆ s → 2 < t.card → ∃ i ∈ t, (P i).IsPrime)
    (cover : ∀ a ∈ I, ∃ i ∈ s, a ∈ P i) : ∃ i ∈ s, I ≤ P i := by
  by_contra! h
  obtain ⟨a, ha, out⟩ := escape I P s hp h
  obtain ⟨i, hi, hin⟩ := cover a ha
  exact out i hi hin

/-- ring.comm.avoidance.proof -/
theorem avoidance (s : Finset ι) (hp : ∀ i ∈ s, (P i).IsPrime)
    (cover : ∀ a ∈ I, ∃ i ∈ s, a ∈ P i) : ∃ i ∈ s, I ≤ P i := by
  refine twoExceptions I P s ?_ cover
  intro t ht big
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
  exact ⟨i, hi, hp i (ht hi)⟩

end Arche.Lessons.CommutativeRings.Avoidance

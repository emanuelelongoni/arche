import Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Unique
import Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Complete
import Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Witness

namespace Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Worlds
open Shared Enumerate

private def candidates (m x : ℕ) := ((ways m 13 x 2).map (fun L : List ℕ => (↑L : Multiset ℕ))).toFinset

private lemma size (m x : ℕ) : (candidates m x).card ≤ (ways m 13 x 2).length := by
  unfold candidates
  exact (List.toFinset_card_le _).trans (by simp)

private lemma covers {m x : ℕ} {l : Multiset ℕ} (hx : member m x) (bound : x < 2^13)
    (h : productOf m x l) : l ∈ candidates m x := by
  obtain ⟨L,hL,e⟩ := Complete.complete h hx.1 bound (lo := 2) (fun a ha => (h.2 a ha).2.1)
  rw [← e, candidates, List.mem_toFinset]
  exact List.mem_map_of_mem (f := fun L : List ℕ => (↑L : Multiset ℕ)) hL

theorem certificate :
    (∀ m x : ℕ, 1 ≤ m → (member m x ↔ ∃ k : ℕ, x = 1 + m*k)) ∧
    (∀ m : ℕ, m = 1 ∨ m = 2 → ∀ x, member m x → ∃! l, productOf m x l) ∧
    ∀ m n : ℕ, (m,n) ∈ casesList →
      member m n ∧
      (∀ x < n, member m x → ∀ l t, productOf m x l → productOf m x t → l = t) ∧
      ∃ l t, l ≠ t ∧ ∀ u, productOf m n u ↔ u = l ∨ u = t := by
  refine ⟨?_, Unique.certificate, ?_⟩
  · intro m x hm
    constructor
    · rintro ⟨hx,he⟩
      have hd : m ∣ x - 1 := (Nat.modEq_iff_dvd' hx).mp he.symm
      obtain ⟨k,hk⟩ := hd
      exact ⟨k, by omega⟩
    · rintro ⟨k,rfl⟩
      exact ⟨by omega, by simp⟩
  intro m n hc
  obtain ⟨hn,l,t,hl,ht,ne⟩ := Witness.witnesses m n hc
  have ok := List.all_eq_true.mp checked (m,n) hc
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨early,last⟩,bound⟩ := ok
  refine ⟨hn, ?_, l, t, ne, ?_⟩
  · intro x hxn hx a b ha hb
    have he := List.all_eq_true.mp early x (List.mem_range.mpr hxn)
    simp [hx.1.ne', hx.2] at he
    have h := Finset.card_le_one.mp ((size m x).trans he)
    exact h a (covers hx (hxn.trans bound) ha) b (covers hx (hxn.trans bound) hb)
  · intro u
    constructor
    · intro hu
      by_contra! h
      have sub : ({u,l,t} : Finset (Multiset ℕ)) ⊆ candidates m n := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨covers hn bound hu, covers hn bound hl, covers hn bound ht⟩
      have big := (Finset.card_le_card sub).trans ((size m n).trans last)
      simp [h.1,h.2,ne] at big
    · rintro (rfl | rfl) <;> assumption

end Arche.Lessons.Astra.ClaimsDevNtDivisionExponentsOneFactorisation1.Worlds

import Mathlib

open Set

namespace Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Overlook

noncomputable section

abbrev Bits := ℕ → Bool

def changes (u v : Bits) : Set ℕ := {n | v n ≠ u n}

def Overlooks (A : Set Bits) (u : Bits) : Prop :=
  ∃ K : Finset ℕ, ∀ v : Bits, (changes u v).Finite →
    (∀ n ∈ K, v n = u n) → (v ∈ A ↔ u ∈ A)

def zeroBits : Bits := fun _ => false
def oneBits : Bits := fun _ => true

def leadingZero : Set Bits := {u | ∀ n < 100, u n = false}
def ones (u : Bits) : Set ℕ := {n | u n = true}
def infinitelyMany : Set Bits := {u | (ones u).Infinite}
def finiteEven : Set Bits := {u | (ones u).Finite ∧ Even (ones u).ncard}

def atOne (k : ℕ) : Bits := fun n => decide (n = k)

private theorem test_bit (K : Finset ℕ) (k : ℕ) (hk : k ∉ K) :
    (changes zeroBits (atOne k)).Finite ∧ (∀ n ∈ K, atOne k n = zeroBits n) := by
  refine ⟨?_, fun n hn => by simp [atOne, zeroBits, show n ≠ k by rintro rfl; exact hk hn]⟩
  have e : changes zeroBits (atOne k) = {k} := by ext n; simp [changes, zeroBits, atOne]
  rw [e]
  exact finite_singleton _

theorem overlook_at_zero :
    Overlooks leadingZero zeroBits ∧ Overlooks infinitelyMany zeroBits ∧
    ¬ Overlooks {zeroBits} zeroBits ∧ ¬ Overlooks finiteEven zeroBits := by
  refine ⟨⟨Finset.range 100, ?_⟩, ⟨∅, ?_⟩, ?_, ?_⟩
  · intro v _ hv
    have hz : zeroBits ∈ leadingZero := by simp [leadingZero, zeroBits]
    exact iff_of_true (fun n hn => hv n (Finset.mem_range.mpr hn)) hz
  · intro v hfin _
    have eq : ones v = changes zeroBits v := by
      ext n
      simp [ones, changes, zeroBits]
    have hz : zeroBits ∉ infinitelyMany := by simp [infinitelyMany, ones, zeroBits]
    exact iff_of_false (fun h => h (eq ▸ hfin)) hz
  · rintro ⟨K, hK⟩
    obtain ⟨k, hk⟩ := K.exists_notMem
    have e := (hK (atOne k) (test_bit K k hk).1 (test_bit K k hk).2).2 (mem_singleton _)
    have h := congrFun (mem_singleton_iff.mp e) k
    simp [atOne, zeroBits] at h
  · rintro ⟨K, hK⟩
    obtain ⟨k, hk⟩ := K.exists_notMem
    have hz : zeroBits ∈ finiteEven := by simp [finiteEven, ones, zeroBits]
    have e := (hK (atOne k) (test_bit K k hk).1 (test_bit K k hk).2).2 hz
    have eq : ones (atOne k) = {k} := by ext n; simp [ones, atOne]
    change (ones (atOne k)).Finite ∧ Even (ones (atOne k)).ncard at e
    simp [eq] at e

theorem somewhere_blind : Overlooks finiteEven oneBits := by
  refine ⟨∅, fun v hfin _ => ?_⟩
  have hz : oneBits ∉ finiteEven := by
    simpa [finiteEven, ones, oneBits] using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
  have hv : v ∉ finiteEven := by
    intro h
    have hu : (Set.univ : Set ℕ) ⊆ ones v ∪ changes oneBits v := by
      intro n _
      by_cases hh : v n = true
      · exact Or.inl hh
      · exact Or.inr hh
    exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite) ((h.1.union hfin).subset hu)
  exact iff_of_false hv hz

end

end Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames2.Overlook

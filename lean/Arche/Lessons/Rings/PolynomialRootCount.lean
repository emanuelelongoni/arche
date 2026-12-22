import Arche.Lessons.Rings.RightDivision

namespace Arche.RightDivision
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R]

theorem count (f : R[X]) (hf : f ≠ 0) : f.roots.card ≤ f.natDegree := by
  by_cases e : f.roots = 0
  · simp [e]
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero e
  obtain ⟨q,hq⟩ := (factor f a).mp ((mem_roots hf).mp ha)
  have hn : q*(X-C a) ≠ 0 := hq ▸ hf
  have qn := left_ne_zero_of_mul hn
  have degree : f.natDegree = q.natDegree+1 := by
    rw [hq,natDegree_mul qn (right_ne_zero_of_mul hn),natDegree_X_sub_C]
  have lt : q.natDegree < f.natDegree := by omega
  have ih := count q qn
  rw [degree,hq,roots_mul hn,roots_X_sub_C,Multiset.card_add,Multiset.card_singleton]
  omega
termination_by f.natDegree

theorem bound (f : R[X]) (d : ℕ) (hf : f ≠ 0) (hd : f.natDegree ≤ d) :
    f.roots.card ≤ f.natDegree ∧ f.roots.card ≤ d :=
  ⟨count f hf,(count f hf).trans hd⟩

theorem tooMany (f : R[X]) (d : ℕ) (hd : f.natDegree ≤ d) :
    ((∃ s : Finset R, d < s.card ∧ ∀ a ∈ s, f.eval a = 0) → f = 0) ∧
    (({a | f.eval a = 0} : Set R).Infinite → f = 0) := by
  classical
  have many : (∃ s : Finset R, d < s.card ∧ ∀ a ∈ s, f.eval a = 0) → f = 0 := by
    rintro ⟨s,h,van⟩
    by_contra hf
    have sub : s ⊆ f.roots.toFinset := by
      intro a ha
      exact Multiset.mem_toFinset.mpr ((mem_roots hf).mpr (van a ha))
    exact h.not_ge ((Finset.card_le_card sub).trans
      ((Multiset.toFinset_card_le _).trans (bound f d hf hd).2))
  refine ⟨many,fun h => ?_⟩
  obtain ⟨s,sub,card⟩ := h.exists_subset_card_eq (d+1)
  exact many ⟨s,by omega,fun _ ha => sub ha⟩

end Arche.RightDivision

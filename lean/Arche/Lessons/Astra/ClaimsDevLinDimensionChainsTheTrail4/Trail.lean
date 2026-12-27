import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Trail
open Function Set

theorem trail {X : Type*} (f : X → X) (hf : Function.Injective f) (y : X)
    (h : (∀ k : ℕ, y ∈ Set.range (f^[k])) → f (f y) = y) :
    (f (f y) = y ∧ ∀ k : ℕ, y ∈ Set.range (f^[k])) ∨
    (f (f y) ≠ y ∧ ∃! p : ℕ × X, p.2 ∉ Set.range f ∧ y = f^[p.1] p.2) := by
  classical
  by_cases eq : f (f y) = y
  · left
    refine ⟨eq,fun k => ?_⟩
    induction k with
    | zero => exact ⟨y,rfl⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih
      refine ⟨f x,?_⟩
      rw [iterate_succ_apply', ← iterate_succ_apply, iterate_succ_apply', hx, eq]
  right
  refine ⟨eq,?_⟩
  -- The first missing preimage depth is one step past the start of the trail.
  have miss : ∃ i : ℕ, y ∉ range (f^[i]) := not_forall.mp (mt h eq)
  have stop : ∃ k : ℕ, y ∈ range (f^[k]) ∧ y ∉ range (f^[k+1]) := by
    have no := Nat.find_spec miss
    cases he : Nat.find miss with
    | zero => rw [he] at no; exact (no ⟨y,rfl⟩).elim
    | succ k =>
      rw [he] at no
      exact ⟨k,not_not.mp (Nat.find_min miss (show k < Nat.find miss by omega)),no⟩
  obtain ⟨k,⟨z,hz⟩,no⟩ := stop
  refine ⟨(k,z),⟨?_,hz.symm⟩,?_⟩
  · rintro ⟨u,hu⟩
    exact no ⟨u,by rw [iterate_succ_apply,show f u = z from hu,hz]⟩
  · rintro ⟨m,u⟩ ⟨hu,hm⟩
    change y = f^[m] u at hm
    rcases lt_trichotomy m k with lt | rfl | gt
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
      rw [ha,Nat.succ_add,← Nat.add_succ,iterate_add_apply,iterate_succ_apply'] at hz
      exact (hu ⟨_,hf.iterate m (hz.trans hm)⟩).elim
    · exact Prod.ext rfl (hf.iterate m (hm.symm.trans hz.symm))
    · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt gt)
      rw [ha,iterate_add_apply] at hm
      exact (no ⟨_,hm.symm⟩).elim

end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Trail

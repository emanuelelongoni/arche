import Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Rings
open scoped Fin.CommRing
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Orient
open Rings
variable {V F : Type*} [DecidableEq V] [DecidableEq F] {n : ℕ} [NeZero n]

-- Start with the incident triangles listed in either cyclic order.
-- Each oriented triangle has only one incoming side at v.
theorem certificate (E : V → V → Prop) (rev : ∀ x y, E x y → E y x)
    (L : V → V → F)
    (uniqueEdge : ∀ x y a b, E x y → E a b → L x y = L a b → L y x = L b a →
      x = a ∧ y = b)
    (v : V) (spokes : Fin n → V) (walk : Fin n → F)
    (once : Function.Injective spokes) (allSpokes : ∀ x, E v x ↔ ∃ i, spokes i = x)
    (incoming : Function.Injective (fun i => L (spokes i) v))
    (size : 3 ≤ n)
    (adj : ∀ i, (walk i = L v (spokes i) ∧ walk (i+1) = L (spokes i) v) ∨
      (walk i = L (spokes i) v ∧ walk (i+1) = L v (spokes i))) :
    ∃ w : Fin n → F, (w = walk ∨ w = fun i => walk (-i)) ∧
      ∀ x y, E x y → crossings L w x y - crossings L w y x = clock v y - clock v x := by
  let good := fun i => walk i = L v (spokes i) ∧ walk (i+1) = L (spokes i) v
  have step (i) (h : good i) : good (i+1) := by
    rcases adj (i+1) with h'|h'
    · exact h'
    · have he : i = i+1 := incoming (h.2.symm.trans h'.1)
      have bad : (0 : Fin n) = 1 := add_left_cancel ((add_zero i).trans he)
      have := congrArg Fin.val bad
      simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at this
  by_cases h : ∃ i, good i
  · obtain ⟨i,hi⟩ := h
    have all (k : ℕ) : good (i+(k : Fin n)) := by
      induction k with
      | zero => simpa using hi
      | succ k ih => simpa [add_assoc] using step _ ih
    have ha (j : Fin n) : good j := by simpa using all (j-i).val
    exact ⟨walk,Or.inl rfl,ring E rev L uniqueEdge v spokes walk once allSpokes ha⟩
  · let s := fun i : Fin n => spokes (-(i+1))
    have inj : Function.Injective s := fun _ _ he => add_right_cancel (neg_injective (once he))
    have cover (x) : E v x ↔ ∃ i, s i = x := by
      rw [allSpokes]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨-i-1,by simp [s]⟩
      · exact fun ⟨i,hi⟩ => ⟨_,hi⟩
    refine ⟨fun i => walk (-i),Or.inr rfl,ring E rev L uniqueEdge v s _ inj cover ?_⟩
    intro i
    have r := (adj (-(i+1))).resolve_left (fun he => h ⟨_,he⟩)
    exact ⟨by simpa [s] using r.2,r.1⟩
end Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams1.Orient

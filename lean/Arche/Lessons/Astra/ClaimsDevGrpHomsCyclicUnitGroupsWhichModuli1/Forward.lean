import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGrpHomsCyclicUnitGroupsWhichModuli1.Forward

/-- In a cyclic group at most two elements square to one. For n > 2
the two distinct units 1 and -1 already exhaust this allowance. -/
theorem forward (n : ℕ) (hn : 0 < n) (cyc : IsCyclic (ZMod n)ˣ)
    (x : ZMod n) (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  by_cases small : n ≤ 2
  · interval_cases n
    · exact Or.inl (Subsingleton.elim _ _)
    · exact Or.inl ((by decide : ∀ a : ZMod 2, a ^ 2 = 1 → a = 1) x hx)
  let : NeZero n := ⟨hn.ne'⟩
  let : IsCyclic (ZMod n)ˣ := cyc
  have hm : (-1 : ZMod n) ≠ 1 := by rw [Ne, ZMod.neg_one_eq_one_iff]; omega
  have hmu : (-1 : (ZMod n)ˣ) ≠ 1 := fun e => hm (congrArg Units.val e)
  let u : (ZMod n)ˣ := ⟨x, x, by rwa [sq] at hx, by rwa [sq] at hx⟩
  have hu : u ^ 2 = 1 := Units.ext (by simpa [u] using hx)
  by_contra! h
  have h1 : u ≠ 1 := fun e => h.1 (congrArg Units.val e)
  have h2 : u ≠ -1 := fun e => h.2 (congrArg Units.val e)
  have hs : ({u, -1, 1} : Finset (ZMod n)ˣ) ⊆
      Finset.univ.filter (fun a => a ^ 2 = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hu]
  have hc := (Finset.card_le_card hs).trans
    (IsCyclic.card_pow_eq_one_le (α := (ZMod n)ˣ) (by decide : 0 < 2))
  simp [h1, h2, hmu] at hc

end Arche.Lessons.Astra.ClaimsDevGrpHomsCyclicUnitGroupsWhichModuli1.Forward

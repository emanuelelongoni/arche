import Mathlib

namespace Arche.Lessons.GroebnerBases.WellOrder

private lemma dickson {α : Type*} [PartialOrder α] [WellQuasiOrderedLE α]
    (M : Set α) :
    {a | Minimal (· ∈ M) a}.Finite ∧ ∀ b ∈ M, ∃ a ≤ b, Minimal (· ∈ M) a := by
  constructor
  · apply WellQuasiOrderedLE.finite_of_isAntichain
    intro a ha b hb hne hab
    exact hne (le_antisymm hab (hb.2 ha.1 hab))
  · exact exists_minimal_le_of_wellFoundedLT _

-- Supply the total order separately so no well-foundedness is assumed.
variable {n : ℕ}
abbrev Exp (n : ℕ) := Fin n →₀ ℕ

/-- ring.groebner.well-order.proof -/
theorem certify (o : LinearOrder (Exp n))
    (hzero : ∀ a, o.le 0 a)
    (hadd : ∀ a b c, o.le a b → o.le (a+c) (b+c)) :
    (∀ a b : Exp n, a ≤ b → o.le a b) ∧
    ∀ M : Set (Exp n), M.Nonempty → ∃ a ∈ M, ∀ b ∈ M, o.le a b := by
  classical
  have extendsOrder (a b : Exp n) (h : a ≤ b) : o.le a b := by
    obtain ⟨c,rfl⟩ := exists_add_of_le h
    simpa only [zero_add, add_comm c a] using hadd 0 c a (hzero c)
  refine ⟨extendsOrder, fun M hm => ?_⟩
  obtain ⟨hf, cover⟩ := dickson M
  obtain ⟨b,hb⟩ := hm
  obtain ⟨z,_,hz⟩ := cover b hb
  have hn : hf.toFinset.Nonempty := ⟨z,hf.mem_toFinset.mpr hz⟩
  obtain ⟨a,ha,hle⟩ := @Finset.exists_min_image (Exp n) (Exp n) o hf.toFinset id hn
  refine ⟨a,(hf.mem_toFinset.mp ha).1,fun x hx => ?_⟩
  obtain ⟨y,hy,hyM⟩ := cover x hx
  exact o.le_trans _ _ _ (hle y (hf.mem_toFinset.mpr hyM)) (extendsOrder _ _ hy)

end Arche.Lessons.GroebnerBases.WellOrder

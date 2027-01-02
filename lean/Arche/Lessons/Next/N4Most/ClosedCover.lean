import Arche.Lessons.Next.N4Most.Baire

/-! `top.most.baire` (b) with any countable index set, as the solutions of the folder cite it. -/

namespace Arche.Lessons.Next.N4Most.ClosedCover
open Set

/-- Countably many closed sets cover a nonempty open set `U` of a complete metric space only if one
of them contains a nonempty open subset of `U`. -/
theorem baire_closed {X ι : Type*} [MetricSpace X] [CompleteSpace X] [Countable ι] {U : Set X}
    (hU : IsOpen U) (ne : U.Nonempty) {F : ι → Set X} (hF : ∀ i, IsClosed (F i))
    (cover : U ⊆ ⋃ i, F i) : ∃ i, ∃ V, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ F i := by
  have : Nonempty ι := by
    obtain ⟨x, hx⟩ := ne
    exact ⟨(mem_iUnion.mp (cover hx)).choose⟩
  obtain ⟨l, hl⟩ := exists_surjective_nat ι
  obtain ⟨n, h⟩ := Baire.part_b hU ne (F := fun n => F (l n)) (fun n => hF (l n))
    (by rwa [hl.iUnion_comp F])
  exact ⟨l n, h⟩

end Arche.Lessons.Next.N4Most.ClosedCover

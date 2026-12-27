import Arche.Lessons.Astra.PgroupsOrderPCubed1.Eight
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Kernel

namespace Arche.Lessons.Astra.PgroupsOrderPCubed1.Classification
open Shared Arche.Lessons.PGroups HeisenbergRecognition PSquaredByPRecognition

theorem certificate {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]
    (card : Nat.card G = p ^ 3) :
    (p ≠ 2 → Eight.Five p (Heis p) (Model p) G ∧
      Monoid.exponent (Heis p) = p ∧ Monoid.exponent (Model p) = p ^ 2) ∧
    (p = 2 → Eight.Five 2 (DihedralGroup 4) (QuaternionGroup 2) G ∧
      Monoid.exponent (DihedralGroup 4) = 4 ∧ Monoid.exponent (QuaternionGroup 2) = 4 ∧
      Nat.card {x : DihedralGroup 4 // orderOf x = 2} = 5 ∧
      Nat.card {x : QuaternionGroup 2 // orderOf x = 2} = 1) := by
  constructor
  · intro odd
    have diff : ¬ Nonempty (Heis p ≃* Model p) := by
      rintro ⟨e⟩
      have eq := Monoid.exponent_eq_of_mulEquiv e
      rw [heisExp odd, modelExp] at eq
      nlinarith [hp.out.two_le]
    refine ⟨Eight.five card (Heis.card_heis p) (model_hyp p).card (heisNC p) (modelNC p)
      diff ?_,heisExp odd,modelExp p⟩
    intro nab
    obtain ⟨first,second,_⟩ := Kernel.certificate odd card nab
    by_cases h : Monoid.exponent G = p
    · exact .inl (first.mp h)
    · exact .inr (second.mp h).2
  · rintro rfl
    exact Eight.certificate card

end Arche.Lessons.Astra.PgroupsOrderPCubed1.Classification

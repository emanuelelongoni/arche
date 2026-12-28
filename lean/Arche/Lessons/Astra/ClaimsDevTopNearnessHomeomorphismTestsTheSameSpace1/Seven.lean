import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Connected
import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Classification
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Seven
open Shared
open scoped unitInterval

open Reduction Classification Display Gates Arche.Developments.SameSpace.Claim3

/-- Bit i specifies whether the ith stroke is lit. -/
def bits (m : Mask) (i : Stroke) := m.val.testBit i.val

theorem masks : Function.Bijective bits ∧
    ∀ m i, i ∈ strokes m ↔ bits m i = true := by
  constructor
  · apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro m n h
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 7
      · exact congrFun h ⟨i,hi⟩
      have le : 128 ≤ 2^i := (show 128 = 2^7 by decide).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_eq_false_of_lt (m.isLt.trans_le le),
        Nat.testBit_eq_false_of_lt (n.isLt.trans_le le)]
    · simp [Mask,Stroke]
  · simp [strokes,bits]

/-- In a,b,c,d,e,f,g order, the bit masks for digits zero through nine. -/
def digit : Fin 10 → Mask := ![63,6,91,79,102,109,125,7,127,111]
def groupNo : Fin 10 → ℕ := ![0,1,1,3,3,1,6,1,8,6]

theorem lit : ∀ i, strokes (digit i) =
    (![[0,1,2,3,4,5],
       [1,2],
       [0,1,3,4,6],
       [0,1,2,3,6],
       [1,2,5,6],
       [0,2,3,5,6],
       [0,2,3,4,5,6],
       [0,1,2],
       [0,1,2,3,4,5,6],
       [0,1,2,3,5,6]] : Fin 10 → List Stroke) i := by
  decide

theorem digits (i j : Fin 10) :
    Nonempty (Figure (digit i) ≃ₜ Figure (digit j)) ↔ groupNo i = groupNo j := by
  rw [(classify _ _).2]
  revert i j
  decide

theorem gates (m : Mask) (h : ¬ ConnectedSpace (Figure m)) (p : Figure m) : Gate p := by
  exact Glue.allGates (display m) (fun pc => h { toPreconnectedSpace := pc, toNonempty := ⟨p⟩ }) p

abbrev zeroDigit := Figure (digit 0)
abbrev eightDigit := Figure (digit 8)
def z : Atlas zeroDigit Shared.circle := reduced 63
def e : Atlas eightDigit theta := realize (display 127) plan127

theorem crossbar : (e.arc T 0).val = (0,1) ∧ (e.arc T 1).val = (1,1) := by
  change draw 6 0 = _ ∧ draw 6 1 = _
  norm_num [draw]


theorem certificate :
    (Function.Bijective bits ∧ ∀ m i, i ∈ strokes m ↔ bits m i = true) ∧
    (∀ m n : Mask, Nonempty (Figure m ≃ₜ Figure n) ↔ Agree (edges m) (edges n)) ∧
    (∀ i j : Fin 10, Nonempty (Figure (digit i) ≃ₜ Figure (digit j)) ↔ groupNo i = groupNo j) ∧
    (∀ m : Mask, ¬ ConnectedSpace (Figure m) → ∀ p : Figure m, Gate p) ∧
    (∀ p : zeroDigit, ¬ Gate p) ∧ (∀ p : eightDigit, ¬ Gate p) ∧
    (∀ p q : zeroDigit, (Finite (Pieces p q) ∧ Nat.card (Pieces p q) ≤ 2) ∧
      Finite (Connected.Pieces p q) ∧ Nat.card (Connected.Pieces p q) ≤ 2) ∧
    ∃ p q : eightDigit, p.val = (0,1) ∧ q.val = (1,1) ∧ Nat.card (Pieces p q) = 3 ∧
      Nat.card (Connected.Pieces p q) = 3 :=
  ⟨masks, fun m n => (classify m n).1, digits, gates, circle_gate z, theta_gate e,
    fun p q => ⟨circle_pieces z p q, Connected.circle_pieces z p q⟩,
    e.arc T 0, e.arc T 1, crossbar.1, crossbar.2, theta_pieces e, Connected.theta_pieces e⟩

end Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Seven
end


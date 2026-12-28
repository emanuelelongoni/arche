import Arche.Lessons.Descriptions

set_option autoImplicit false

namespace Arche.Developments.ThirtyThreePeople.Claim3

/-!
Certificate for the claim `m3` of `dev.phil.absent.gap.thirty-three-people`: the problem "If there is
one". The values are `some true` for `1`, `some false` for `0` and `none` for `*`.
-/

open Arche.Lessons.Descriptions

variable {Ω : Type*}

/-- The infectious rule for "if `X`, then `Y`": `*` if one of the parts has the value `*`, and otherwise
the value of the implication, which is `0` only for the values `1` and `0`. -/
def infectious (X Y : Gapped Ω) : Gapped Ω := fun w =>
  match X w, Y w with
  | none, _ => none
  | some _, none => none
  | some x, some y => some (!x || y)

/-- The rule from left to right for "if `X`, then `Y`": `*` if `X` has the value `*`, true if `X` is
false, and the value of `Y` if `X` is true. -/
def leftToRight (X Y : Gapped Ω) : Gapped Ω := fun w =>
  match X w with
  | none => none
  | some false => some true
  | some true => Y w

/-- The claim `m3`. The first two conjuncts say that the definitions are the two rules of the text. Then
let `A` have no gap, let `P` be the set of the situations in which `A` is true, and let `B` presuppose
`P`. Where `A` is false, `B` is neither, the infectious rule gives `*` for "if `A`, then `B`" and the
other rule gives true. If `B` has a gap only outside `P`, the second rule never gives a gap for "if `A`,
then `B`". Where `B` is neither, the second rule gives `*` for "if `B`, then `A`". The last conjunct is
an example that meets all assumptions and has a situation in which `A` is false. -/
theorem certificate :
    (∀ (Ω : Type*) (X Y : Gapped Ω) (w : Ω),
      (infectious X Y w = none ↔ X w = none ∨ Y w = none) ∧
      (infectious X Y w = some false ↔ X w = some true ∧ Y w = some false)) ∧
    (∀ (Ω : Type*) (X Y : Gapped Ω) (w : Ω),
      (X w = none → leftToRight X Y w = none) ∧
      (X w = some false → leftToRight X Y w = some true) ∧
      (X w = some true → leftToRight X Y w = Y w)) ∧
    (∀ (Ω : Type*) (A B : Gapped Ω) (P : Set Ω), NoGap A → P = {w | A w = some true} →
      Presupposes B P →
      (∀ w, A w = some false → B w = none) ∧
      (∀ w, A w = some false → B w = none →
        infectious A B w = none ∧ leftToRight A B w = some true) ∧
      ((∀ w, B w = none → w ∉ P) → NoGap (leftToRight A B)) ∧
      ∀ w, B w = none → leftToRight B A w = none) ∧
    ∃ A B : Gapped Bool, NoGap A ∧ Presupposes B {w | A w = some true} ∧
      (∀ w, B w = none → w ∉ {w | A w = some true}) ∧ ∃ w, A w = some false := by
  refine ⟨fun Ω X Y w => ?_, fun Ω X Y w => ?_, ?_, ?_⟩
  · unfold infectious
    rcases X w with _ | _ | _ <;> rcases Y w with _ | _ | _ <;> simp
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [leftToRight, h]
  · rintro Ω A B P hA rfl hB
    refine ⟨fun w h => ?_, fun w h h' => ⟨by simp [infectious, h, h'], by simp [leftToRight, h]⟩,
      fun hgap w => ?_, fun w h => by simp [leftToRight, h]⟩
    · by_contra h'
      have : A w = some true := hB w h'
      rw [h] at this
      cases this
    · rcases h : A w with _ | _ | _
      · exact absurd h (hA w)
      · simp [leftToRight, h]
      · simpa [leftToRight, h] using fun h' => hgap w h' h
  · refine ⟨fun w => some w, fun w => if w then some true else none, by simp [NoGap], ?_, ?_,
      false, rfl⟩
    · intro w; cases w <;> simp
    · intro w; cases w <;> simp

end Arche.Developments.ThirtyThreePeople.Claim3

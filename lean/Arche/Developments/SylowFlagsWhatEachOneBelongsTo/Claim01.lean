import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

namespace Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim01

open Subgroup Pointwise

/-- A finite group `G` acts on a nonempty set `X`, each `x` has a Sylow `p`-subgroup `P x`, different
things have different ones, and `g (P x) g⁻¹ = P (g x)`. Then every Sylow `p`-subgroup is `P x` for
exactly one `x`, there are as many Sylow `p`-subgroups as elements of `X`, and the normaliser of
`P x` is the stabiliser of `x`. -/
theorem certificate {G X : Type*} [Group G] [Finite G] [MulAction G X] [Nonempty X] {p : ℕ}
    (hp : p.Prime) (P : X → Sylow p G) (inj : ∀ x y, x ≠ y → P x ≠ P y)
    (move : ∀ (g : G) (x : X),
      MulAut.conj g • (P x : Subgroup G) = (P (g • x) : Subgroup G)) :
    (∀ S : Sylow p G, ∃! x, S = P x) ∧ Nat.card (Sylow p G) = Nat.card X ∧
    ∀ x, normalizer (P x : Set G) = MulAction.stabilizer G x := by
  have := Fact.mk hp
  have hi : Function.Injective P := fun x y h => by_contra fun hne => inj x y hne h
  have hm (g : G) (x : X) : g • P x = P (g • x) := Sylow.ext (move g x)
  -- every Sylow subgroup is a conjugate of one of them
  have hs : Function.Surjective P := by
    intro S
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (P x) S
    exact ⟨g • x, by rw [← hm, hg]⟩
  refine ⟨fun S => ?_, (Nat.card_congr (Equiv.ofBijective P ⟨hi, hs⟩)).symm, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := hs S
    exact ⟨x, hx.symm, fun y hy => hi (hy.symm.trans hx.symm)⟩
  -- `g` normalises `P x` exactly when `P (g x) = P x`, that is, when `g x = x`
  · ext g
    rw [MulAction.mem_stabilizer_iff, ← Sylow.smul_eq_iff_mem_normalizer, hm, hi.eq_iff]

end Arche.Developments.SylowFlagsWhatEachOneBelongsTo.Claim01

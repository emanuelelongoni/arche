import Arche.Lessons.First.W3Natural.Orders

set_option autoImplicit false

namespace Arche.Developments.RuleForEveryone.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.natural.power-maps.a-rule-for-everyone`, stated at "One can go
from each row to each other one by exactly one rearrangement". A row is a linear order `r` on `X`, where
`r x y` means that `x` stands before `y` or is `y`; `Rows X` is the set of these relations.
-/

open Arche.Lessons.First.W3Natural.Orders (orderOf orderOf_spec orderOf_bijective card_L)

universe u

/-- The rows of `X`: the linear orders on it. -/
abbrev Rows (X : Type u) : Type u := Arche.Lessons.First.W3Natural.Orders.Ord X

/-- Claim `m4`. A bijection `f` carries `r` to `s` if `f(x)` stands before `f(y)` in `s` exactly when `x`
stands before `y` in `r`. The third part says how a row lists the elements, from the first to the last, in
exactly one way. -/
theorem certificate (X : Type u) [Finite X] :
    (∀ r s : Rows X, ∃! f : X ≃ X, ∀ x y, s.1 (f x) (f y) ↔ r.1 x y) ∧
    (∀ n : ℕ, Nat.card X = n → Nat.card (Rows X) = n.factorial ∧ Nat.card (X ≃ X) = n.factorial) ∧
    ∀ r : Rows X, ∃! q : Fin (Nat.card X) ≃ X, ∀ i j, r.1 (q i) (q j) ↔ i ≤ j := by
  have list (r : Rows X) : ∃! q : Fin (Nat.card X) ≃ X, ∀ i j, r.1 (q i) (q j) ↔ i ≤ j := by
    obtain ⟨q, rfl⟩ := (orderOf_bijective (A := X) rfl).2 r
    refine ⟨q, orderOf_spec q, fun p hp => (orderOf_bijective rfl).1 (Subtype.ext ?_)⟩
    funext x y
    have h := (hp (p.symm x) (p.symm y)).symm
    rw [p.apply_symm_apply, p.apply_symm_apply] at h
    exact propext h
  refine ⟨fun r s => ?_, ?_, list⟩
  · obtain ⟨q, hq, -⟩ := list r
    obtain ⟨p, hp, only⟩ := list s
    refine ⟨q.symm.trans p, fun x y => ?_, fun f hf => ?_⟩
    · have h := (hp (q.symm x) (q.symm y)).trans (hq _ _).symm
      rwa [q.apply_symm_apply, q.apply_symm_apply] at h
    · have h : q.trans f = p := only _ fun i j => (hf _ _).trans (hq i j)
      rw [← h, ← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]
  · rintro n rfl
    exact ⟨card_L ⟨X, inferInstance⟩, Nat.card_perm⟩

end Arche.Developments.RuleForEveryone.Claim4

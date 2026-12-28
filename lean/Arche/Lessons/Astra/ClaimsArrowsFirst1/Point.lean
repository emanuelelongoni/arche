import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsArrowsFirst1.Point

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

abbrev Ordered (G : SimpleGraph V) := {e : V × V // G.Adj e.1 e.2}

def onPairs (f : G →g H) (e : Ordered G) : Ordered H :=
  ⟨(f e.val.1, f e.val.2), f.map_rel' e.property⟩

theorem certificate (G : SimpleGraph V) (H : SimpleGraph W)
    (p : V → W) (q : Ordered G → Ordered H)
    (left : ∀ e, (q e).val.1 = p e.val.1)
    (right : ∀ e, (q e).val.2 = p e.val.2) :
    ∃! f : G →g H, (∀ x, f x = p x) ∧ onPairs f = q := by
  have adj : ∀ {x y}, G.Adj x y → H.Adj (p x) (p y) := by
    intro x y h
    let e : Ordered G := ⟨(x,y), h⟩
    have a := (q e).property
    rw [left, right] at a
    exact a
  refine ⟨⟨p, adj⟩, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · funext e
    exact Subtype.ext (Prod.ext (left e).symm (right e).symm)
  · intro f hf
    exact DFunLike.ext _ _ hf.1

end Arche.Lessons.Astra.ClaimsArrowsFirst1.Point


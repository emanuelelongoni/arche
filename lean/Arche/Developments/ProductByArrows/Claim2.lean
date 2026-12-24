import Mathlib.Tactic.Choose

set_option autoImplicit false

namespace Arche.Developments.ProductByArrows.Claim2

/-!
Certificate for the claim `m2` of `dev.cat.products.comparison.known-by-arrows`, stated in the
section "From points to arrows".

Sets are types. `P`, `X`, `Y` and the test sets `S` may lie in four different universes; the test
sets run through all types of one universe, which is arbitrary.
-/

universe u v w t

/-- The claim `m2`. -/
theorem certificate {P : Type u} {X : Type v} {Y : Type w} (p : P → X) (q : P → Y) :
    -- (a) for every `x` and `y` there is exactly one element of `P` with `p = x` and `q = y`
    (∀ (x : X) (y : Y), ∃! e : P, p e = x ∧ q e = y) ↔
    -- (b) for every set `S` and all maps `a : S → X`, `b : S → Y` there is exactly one map
    -- `u : S → P` with `p ∘ u = a` and `q ∘ u = b`
    (∀ (S : Type t) (a : S → X) (b : S → Y), ∃! u : S → P, p ∘ u = a ∧ q ∘ u = b) := by
  constructor
  · intro h S a b
    choose e he huniq using fun s => h (a s) (b s)
    refine ⟨e, ⟨funext fun s => (he s).1, funext fun s => (he s).2⟩, ?_⟩
    rintro u ⟨h1, h2⟩
    exact funext fun s => huniq s (u s) ⟨congrFun h1 s, congrFun h2 s⟩
  · intro h x y
    -- take for `S` a set with one element
    obtain ⟨u, ⟨h1, h2⟩, huniq⟩ := h PUnit (fun _ => x) (fun _ => y)
    refine ⟨u PUnit.unit, ⟨congrFun h1 _, congrFun h2 _⟩, ?_⟩
    rintro e ⟨h3, h4⟩
    exact congrFun (huniq (fun _ => e) ⟨funext fun _ => h3, funext fun _ => h4⟩) PUnit.unit

end Arche.Developments.ProductByArrows.Claim2

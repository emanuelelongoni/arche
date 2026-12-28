import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams2.Toll

variable {V E F : Type*}

/-- Walks on an oriented multigraph, allowing either direction along each edge. -/
inductive Walk (s t : E → V) : V → V → Type _ where
  | stay (v : V) : Walk s t v v
  | step (e : E) : Walk s t (s e) (t e)
  | back {u v : V} (p : Walk s t u v) : Walk s t v u
  | join {u v w : V} (p : Walk s t u v) (q : Walk s t v w) : Walk s t u w

variable {s t : E → V} {u v : V}

/-- Total signed toll, with repeated visits counted separately. -/
def toll (a : E → ℤ) : {x y : V} → Walk s t x y → ℤ
  | _, _, .stay _ => 0
  | _, _, .step e => a e
  | _, _, .back p => -toll a p
  | _, _, .join p q => toll a p + toll a q

/-- Integrate along a chosen path to each town. Comparing the path to the
target with the path to the source followed by the edge proves exactness. -/
theorem potential (a : E → ℤ) (root : V)
    (connected : ∀ x, Nonempty (Walk s t root x))
    (zero : ∀ x (p : Walk s t x x), toll a p = 0) :
    ∃ g : V → ℤ, ∀ e, a e = g (t e) - g (s e) := by
  let path (x : V) := Classical.choice (connected x)
  refine ⟨fun x => toll a (path x), fun e => ?_⟩
  have h := zero root (.join (.join (path (s e)) (.step e)) (.back (path (t e))))
  simp only [toll] at h
  change toll a (path (s e)) + a e + -toll a (path (t e)) = 0 at h
  change a e = toll a (path (t e)) - toll a (path (s e))
  linarith

/-- The dual stream runs from the right field to the left field.
Its net traversals are exactly the signed crossings on the primal edge. -/
def crossings [DecidableEq E] {right left : E → F} {x y : F}
    (river : Walk right left x y) (e : E) : ℤ :=
  toll (fun i => if i = e then 1 else 0) river

/-- The oriented shore of the region at v uses each incoming edge's
stream positively and each outgoing edge's stream negatively. -/
def shore [DecidableEq V] (src dst : E → V) (x : V) (e : E) : ℤ :=
  (if x = dst e then 1 else 0) - (if x = src e then 1 else 0)

theorem no_toll [Fintype V] [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (root : V)
    (connected : ∀ x, Nonempty (Walk src dst root x))
    {right left : E → F} {field : F} (river : Walk right left field field)
    (zero : ∀ x (p : Walk src dst x x), toll (crossings river) p = 0) :
    ∃ g : V → ℤ, (∀ e, crossings river e = g (dst e) - g (src e)) ∧
      crossings river = ∑ x : V, g x • shore src dst x := by
  obtain ⟨g, hg⟩ := potential (crossings river) root connected zero
  refine ⟨g, hg, ?_⟩
  funext e
  simp [hg, Finset.sum_apply, shore, mul_sub, Finset.sum_sub_distrib]

end Arche.Lessons.Astra.ClaimsDevTopCohomologyDualityMillsAndStreams2.Toll

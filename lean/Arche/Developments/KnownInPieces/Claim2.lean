import Arche.Lessons.First.W1Maps.Gluing

set_option autoImplicit false

namespace Arche.Developments.KnownInPieces.Claim2

/-!
Certificate for the claim `m2` of `dev.set.maps.by-parts.known-in-pieces`: gluing in two steps. The
disjoint union of the subsets `A i` of `X` is the type `Σ i, A i` of the pairs `(i, x)`.
-/

open Function Arche.Lessons.First.W1Maps.Gluing

universe u v w

/-- The second step: a map on `E` with equal values on elements with the same image under a
surjective map `q : E → X` comes from exactly one map on `X`. -/
theorem descend {E : Type u} {X : Type v} {Y : Type w} {q : E → X} (hq : Surjective q)
    {b : E → Y} (h : ∀ z z', q z = q z' → b z = b z') : ∃! f : X → Y, ∀ z, f (q z) = b z := by
  choose s hs using hq
  exact ⟨fun x => b (s x), fun z => h _ _ (hs (q z)), fun f hf => funext fun x => by
    rw [← hf, hs]⟩

/-- The claim `m2`. -/
theorem certificate (I : Type u) (X : Type v) (Y : Type w) (A : I → Set X)
    (hA : ⋃ i, A i = Set.univ) :
    -- the map `(i, x) ↦ x` is surjective
    Surjective (fun z : Σ i, A i => (z.2 : X)) ∧
    (∀ b' : ∀ i, A i → Y,
      -- the maps `b' i` are one map `b` on the disjoint union
      (∃! b : (Σ i, A i) → Y, ∀ i x, b ⟨i, x⟩ = b' i x) ∧
      ∀ b : (Σ i, A i) → Y, (∀ i x, b ⟨i, x⟩ = b' i x) →
        -- it has equal values on elements with the same image iff the `b' i` agree on the overlaps
        ((∀ z z' : Σ i, A i, (z.2 : X) = z'.2 → b z = b z') ↔
          ∀ (i j : I) (x : X) (hi : x ∈ A i) (hj : x ∈ A j), b' i ⟨x, hi⟩ = b' j ⟨x, hj⟩) ∧
        -- and then it comes from exactly one map on `X`
        ((∀ z z' : Σ i, A i, (z.2 : X) = z'.2 → b z = b z') →
          ∃! f : X → Y, ∀ (i : I) (x : A i), f x = b ⟨i, x⟩)) ∧
    -- if no two pieces have a common element, there is no condition
    ((∀ i j, i ≠ j → A i ∩ A j = ∅) →
      ∀ b' : ∀ i, A i → Y, ∃! f : X → Y, ∀ (i : I) (x : A i), f x = b' i x) := by
  have sur : Surjective (fun z : Σ i, A i => (z.2 : X)) := fun x => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hA ▸ Set.mem_univ x)
    exact ⟨⟨i, x, hi⟩, rfl⟩
  have glue : ∀ b : (Σ i, A i) → Y, (∀ z z' : Σ i, A i, (z.2 : X) = z'.2 → b z = b z') →
      ∃! f : X → Y, ∀ (i : I) (x : A i), f x = b ⟨i, x⟩ := fun b h => by
    obtain ⟨f, hf, unique⟩ := descend sur h
    exact ⟨f, fun i x => hf ⟨i, x⟩, fun g hg => unique g fun z => hg z.1 z.2⟩
  refine ⟨sur, fun b' => ⟨(read_on_union A b').1, fun b hb => ⟨?_, glue b⟩⟩, fun disjoint b' => ?_⟩
  · obtain rfl : b = fun z => b' z.1 z.2 := funext fun z => hb z.1 z.2
    exact (read_on_union A b').2.2.symm
  · refine glue (fun z => b' z.1 z.2) ((read_on_union A b').2.2.1 fun i j x hi hj => ?_)
    -- a point in two pieces: the two indices are the same
    obtain rfl : i = j := by
      by_contra hij
      exact Set.notMem_empty x (disjoint i j hij ▸ ⟨hi, hj⟩)
    rfl

end Arche.Developments.KnownInPieces.Claim2

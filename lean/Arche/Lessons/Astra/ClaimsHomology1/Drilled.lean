import Arche.Lessons.Astra.ClaimsHomology1.Cells

namespace Arche.Lessons.Astra.ClaimsHomology1.Drilled

open Ball Handles Skin Cells Mesh Set Metric Relation

/-- A handle presentation by spheres sewn along square rims. The tree
joins all eight balls, leaving n disjoint additional disc identifications.
All sets here are actual subsets of the drilled solid, so both faces of
each seam use the same pointwise coordinates. -/
structure Presentation (a : ℝ) (n : ℕ) : Prop where
  cover : wood a = ⋃ s, block a s
  balls : ∀ s, Nonempty (↥(closedBall (0:X) 1) ≃ₜ ↥(block a s))
  spheres : ∀ s, Nonempty (↥(sphere (0:X) 1) ≃ₜ ↥(frontier (block a s)))
  sew : frontier (wood a) = (⋃ s, frontier (block a s)) \ ⋃ e, openDisc a e
  seams : ∀ e, block a (src e) ∩ block a (dst e) = disc a e
  squares : ∀ e x, x ∈ disc a e ↔ x (axis e) = 0 ∧
    ∀ j, j ≠ axis e → Ball.flip (src e) x j ∈ Icc a 1
  boundary : ∀ e, disc a e ⊆ frontier (block a (src e)) ∩ frontier (block a (dst e))
  rims : ∀ e, disc a e ∩ frontier (wood a) = disc a e \ openDisc a e
  disjoint : ∀ e f, e ≠ f → Disjoint (disc a e) (disc a f)
  exhaustive : ∀ s t, s ≠ t → ∀ x, x ∈ block a s → x ∈ block a t →
    ∃ e, x ∈ disc a e ∧ ((src e = s ∧ dst e = t) ∨ (src e = t ∧ dst e = s))
  connected : ∀ s, ReflTransGen Next (fun _ => false) s
  counts : Fintype.card Sign = 8 ∧ Fintype.card Bridge = 12 ∧
    tree.card = 7 ∧ (Finset.univ \ tree).card = n

/-- The solid is the cube [-1,1]³ with the three through-tunnels of
half-width a drilled out. Its net and the induced boundary net use the
same edges and vertices. Holes count independent mod-two cycles modulo
the span of the square boundaries, calculated on these nets. -/
theorem certificate {a : ℝ} (ha : 0 < a) (hu : a < 1) :
    Presentation a 5 ∧
    (wood a = ⋃ i, ⋃ j, ⋃ k : Fin 3,
      ⋃ (_ : keep i.val j.val k.val = true), cell a i j k) ∧
    (frontier (wood a) = ⋃ f : Face, ⋃ (_ : shell f = true), tile a f) ∧
    (faces.filter shell).length = 72 ∧ (faces.filter solid).length = 96 ∧
    holes shell = 10 ∧ holes solid = 5 := by
  refine ⟨⟨Ball.cover a,Ball.ball ha hu,sphereBoundary ha hu,surface ha,attach a,
    rectangle ha,on_spheres a,?_,(fun _ _ h => separate ha h),
    (fun _ _ h _ hx hy => exhaustive ha h hx hy),connected,counts⟩,
    solidCells ha hu,surfaceTiles ha hu,enumeration.2.2.1,enumeration.2.2.2,numbers⟩
  intro e
  ext x
  rw [frontier,(Skin.closed a).closure_eq]
  constructor
  · rintro ⟨hx,_,hn⟩
    exact ⟨hx,fun h => hn ((puncture ha hx).mpr h)⟩
  · rintro ⟨hx,hn⟩
    exact ⟨hx,(mem_block.mp hx.1).1,fun h => hn ((puncture ha hx).mp h)⟩

end Arche.Lessons.Astra.ClaimsHomology1.Drilled

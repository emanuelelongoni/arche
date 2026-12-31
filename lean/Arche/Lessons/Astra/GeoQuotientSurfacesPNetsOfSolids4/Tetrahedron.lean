import Mathlib

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids4.Tetrahedron
open MeasureTheory Set Real
noncomputable section

/-- Coordinates in the order middle, edge, corner tip, corner inner,
face tip, face inner. -/
structure Net where
  middle : ℕ
  edge : ℕ
  corner : ℕ
  cornerInner : ℕ
  face : ℕ
  faceInner : ℕ

/-- Three-chains (c), clearing denominators before evaluating in ℕ. -/
def arm (d e n m v : ℕ) : Prop :=
  2 * n * v = m * d + 2 * (n - m) * e

def orders (d e c f : ℕ) (v : Net) : Prop :=
  2 * v.middle = d ∧ arm d e 2 1 v.edge ∧
  arm d c 3 1 v.corner ∧ arm d c 3 2 v.cornerInner ∧
  arm d f 3 1 v.face ∧ arm d f 3 2 v.faceInner

/-- The six equations of balance on the (2,3,3) graph. -/
def balance (v s : Net) : Prop :=
  2 * v.middle = v.edge + v.cornerInner + v.faceInner + s.middle ∧
  2 * v.edge = v.middle + s.edge ∧
  2 * v.corner = v.cornerInner + s.corner ∧
  2 * v.cornerInner = v.corner + v.middle + s.cornerInner ∧
  2 * v.face = v.faceInner + s.face ∧
  2 * v.faceInner = v.face + v.middle + s.faceInner

example : orders 8 0 1 1 ⟨4,2,2,3,2,3⟩ ∧ balance ⟨4,2,2,3,2,3⟩ ⟨0,0,1,0,1,0⟩ := by
  norm_num [orders, arm, balance]

example : orders 12 0 0 0 ⟨6,3,2,4,2,4⟩ ∧ balance ⟨6,3,2,4,2,4⟩ ⟨1,0,0,0,0,0⟩ := by
  norm_num [orders, arm, balance]

theorem certificate :
    (∀ v s : Net, orders 8 0 1 1 v → balance v s →
      v = ⟨4,2,2,3,2,3⟩ ∧ s = ⟨0,0,1,0,1,0⟩) ∧
    (∀ (d : ℕ) (v s : Net), 0 < d → orders d 0 0 0 v → balance v s →
      12 ∣ d ∧ 0 < s.middle ∧ 12 * s.middle = d ∧
      s = ⟨d / 12,0,0,0,0,0⟩ ∧ v = ⟨d / 2,d / 4,d / 6,d / 3,d / 6,d / 3⟩) := by
  constructor
  · rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ hv hs
    simp only [orders, arm, balance, Net.mk.injEq] at *
    omega
  · rintro d ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ hd hv hs
    simp only [orders, arm, balance, Net.mk.injEq] at *
    omega

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids4.Tetrahedron

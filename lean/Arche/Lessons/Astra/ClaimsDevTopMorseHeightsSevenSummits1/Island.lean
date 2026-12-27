import Arche.Lessons.Morse.TorusHeights
import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Island
open Arche.Lessons.Morse Arche.Lessons.Morse.HeightsSurface
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components (Vertex)
open Finset Set

theorem certificate {V : Type} [Finite V] [LinearOrder V] {K : Complex V}
    (surf : IsSurface K) (h : V → ℝ)
    (inj : ∀ v w, {v} ∈ K.faces → {w} ∈ K.faces → h v = h w → v = w)
    (e : (Nat.card (Face K 1) : ℤ) - Nat.card (Face K 2) + Nat.card (Face K 3) = 2)
    (s k : ℕ) (pe : {v : Vertex K | Peak K h v.val}.ncard = s)
    (pi : {v : Vertex K | Pit K h v.val}.ncard = k + 1) :
    (∑ᶠ v : Vertex K, (passes K h v.val : ℤ)) = (s : ℤ) + k - 1 := by
  have count := ((heights K h inj).2 surf).2.2
  rw [pi,pe,SurfaceMatching.chiThree (TorusHeights.dim surf),e] at count
  omega
end Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Island

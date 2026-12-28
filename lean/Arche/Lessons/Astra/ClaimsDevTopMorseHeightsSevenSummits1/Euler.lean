import Arche.Lessons.Morse.SurfaceMatching
import Arche.Lessons.Surfaces.Polyhedra

open Arche.Lessons.Surfaces.ConvexSurface
open Arche.Lessons.Surfaces.Polyhedra
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Morse.Paths (chi)
open Arche.Lessons.Morse.SurfaceMatching (chiThree)
namespace Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Euler

variable {V : Type} [Finite V] {P : Set Space} {K : Geometry.SimplicialComplex ℝ Space}
  {A : Complex V}

private lemma mapped (v : V ↪ Space)
    (faces : ∀ t : Finset Space, t ∈ K.faces ↔ ∃ u ∈ A.faces, u.Nonempty ∧ u.map v = t)
    (n : ℕ) (hn : 0 < n) :
    Nat.card (Face A n) = Nat.card {s : Finset Space // s ∈ K.faces ∧ s.card = n} := by
  let f : Face A n → {s : Finset Space // s ∈ K.faces ∧ s.card = n} :=
    fun s => ⟨s.val.map v, (faces _).mpr ⟨_,s.property.1,
      Finset.card_pos.mp (s.property.2.symm ▸ hn),rfl⟩, (Finset.card_map _).trans s.property.2⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro x y h
    exact Subtype.ext (Finset.map_injective v (congrArg Subtype.val h))
  · rintro ⟨s,hs,cs⟩
    obtain ⟨u,hu,_,rfl⟩ := (faces s).mp hs
    exact ⟨⟨u,hu,by simpa using cs⟩,rfl⟩

private lemma vertices :
    Nat.card (Corner K) = Nat.card {s : Finset Space // s ∈ K.faces ∧ s.card = 1} := by
  let f : Corner K → {s : Finset Space // s ∈ K.faces ∧ s.card = 1} :=
    fun x => ⟨{x.val},x.property,Finset.card_singleton _⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro x y h
    exact Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))
  · rintro ⟨s,hs,cs⟩
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp cs
    exact ⟨⟨x,hs⟩,rfl⟩

theorem count (s : Surface P K) (v : V ↪ Space)
    (faces : ∀ t : Finset Space, t ∈ K.faces ↔ ∃ u ∈ A.faces, u.Nonempty ∧ u.map v = t) :
    chi A = 2 := by
  classical
  have dim (u : Finset V) (hu : u ∈ A.faces) : u.card ≤ 3 := by
    rcases u.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨t,_,sub,ct⟩ := s.triangles _ ((faces _).mpr ⟨_,hu,ne,rfl⟩)
    simpa [ct] using Finset.card_le_card sub
  obtain ⟨_,_,_,_,_,_,eq,_⟩ := polyhedra.2 P K s
  rw [chiThree dim, mapped v faces 1 (by decide), ← vertices, mapped v faces 2 (by decide),
    mapped v faces 3 (by decide)]
  change (Nat.card (Corner K) : ℤ) - Nat.card (Side K) + Nat.card (Tri K) = 2
  simp only [Nat.card_eq_fintype_card]
  exact_mod_cast eq

end Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Euler

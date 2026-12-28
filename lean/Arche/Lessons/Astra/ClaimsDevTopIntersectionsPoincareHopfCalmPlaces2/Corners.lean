import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Horizontal
import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.OneCorner
import Arche.Lessons.VectorFields.PoincareHopf

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Corners
open Arche.Lessons.VectorFields.Surfaces Arche.Lessons.VectorFields.PoincareHopf

variable {ι : Type*} [Fintype ι]

def possible (M : Surface ι) : Prop :=
  ∃ f : M.Field, (∃ r, M.Small r) ∧ ∀ r, M.Small r → ∀ P, M.ind f r P = 0

theorem excluded (M : Surface ι) [Fintype M.Corner]
    (h : (Fintype.card M.Corner : ℝ) - M.edges + Fintype.card ι = 2 ∨
      (Fintype.card M.Corner : ℝ) - M.edges + Fintype.card ι = -2) :
    ¬ possible M := by
  rintro ⟨f,⟨r,hr⟩,hz⟩
  have e := ind_sum f hr
  rw [Finset.sum_eq_zero (fun P _ => hz r hr P)] at e
  rcases h with h|h <;> linarith

/-- All six vertices represent the same point, so the total index
is already the index at that point. -/
theorem allowed (M : Surface Bool) [Unique M.Corner] (f : M.Field) : possible M := by
  classical
  let : Fintype M.Corner := Fintype.ofSubsingleton default
  refine ⟨f,(poincareHopf f).1,?_⟩
  intro r hr P
  have e := edges_faces (M := M)
  have he : M.edges = 3 := by norm_num at e; omega
  have h := ind_sum f hr
  rw [Fintype.sum_unique, Fintype.card_unique, he] at h
  rw [Subsingleton.elim P default,h]
  norm_num

/-- Opposite sides translated (torus) or the vertical pair reflected (Klein bottle). -/
lemma square (b : Bool) : possible (Flat.flat b) := by
  let : Unique (Flat.flat b).Corner := OneCorner.single b
  exact allowed _ (Horizontal.field b)

/-- Euler characteristics 2 and −2 are the sphere and genus-two inputs. -/
theorem certificate :
    (∀ (M : Surface ι) [Fintype M.Corner],
      ((Fintype.card M.Corner : ℝ) - M.edges + Fintype.card ι = 2 ∨
       (Fintype.card M.Corner : ℝ) - M.edges + Fintype.card ι = -2) → ¬ possible M) ∧
    possible (Flat.flat false) ∧ possible (Flat.flat true) :=
  ⟨fun M _ => excluded M, square false, square true⟩

end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Corners

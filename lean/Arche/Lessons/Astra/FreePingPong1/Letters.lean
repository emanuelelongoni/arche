import Arche.Lessons.Astra.FreePingPong1.Elements
import Arche.Lessons.GroupProofs.FreeWords1.Shared

namespace Arche.Lessons.Astra.FreePingPong1.Letters
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.BasisCriterion

variable {I G Ω : Type*} [Group G] [MulAction G Ω]

lemma reverse (g : G) (A B : Set Ω) :
    (∀ x, x ∉ B → g • x ∈ A) ↔ (∀ x, x ∉ A → g⁻¹ • x ∈ B) := by
  constructor
  · intro h x hx
    by_contra e
    exact hx (by simpa using h _ e)
  · intro h x hx
    by_contra e
    exact hx (by simpa using h _ e)

theorem certificate (a : I → G) (D : I × Bool → Set Ω)
    (disj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (p : Ω) (out : ∀ i, p ∉ D i)
    (step : ∀ i x, x ∉ D (i,false) → a i • x ∈ D (i,true)) :
    (∀ i, (∀ x, x ∉ D (i,false) → a i • x ∈ D (i,true)) ↔
      (∀ x, x ∉ D (i,true) → (a i)⁻¹ • x ∈ D (i,false))) ∧ Elements.Free a := by
  have move (y : I × Bool) (x : Ω) (hx : x ∉ D (bar y)) :
      (if y.2 then a y.1 else (a y.1)⁻¹) • x ∈ D y := by
    rcases y with ⟨i,_|_⟩
    · exact (reverse (a i) (D (i,true)) (D (i,false))).mp (step i) x hx
    · exact step i x hx
  have land (y : I × Bool) (l : List (I × Bool)) (h : FreeGroup.IsReduced (y :: l)) :
      value a (y :: l) • p ∈ D y := by
    induction l generalizing y with
    | nil => simpa [value] using move y p (out _)
    | cons z l ih =>
      obtain ⟨hc,hr⟩ := FreeGroup.isReduced_cons_cons.mp h
      have hx := ih z hr
      have ne := (compatible_iff _ _).mp hc
      have miss : value a (z :: l) • p ∉ D (bar y) := Set.disjoint_left.mp (disj _ _ ne) hx
      rw [show value a (y :: z :: l) =
          (if y.2 then a y.1 else (a y.1)⁻¹) * value a (z :: l) by
            simp only [value,List.map_cons,List.prod_cons],mul_smul]
      exact move y _ miss
  refine ⟨fun i => reverse _ _ _, Elements.conclusions a ((injective_iff a).mpr ?_)⟩
  rintro (_|⟨y,l⟩) h ne e
  · exact ne rfl
  have hx := land y l h
  rw [e,one_smul] at hx
  exact out y hx

end Arche.Lessons.Astra.FreePingPong1.Letters

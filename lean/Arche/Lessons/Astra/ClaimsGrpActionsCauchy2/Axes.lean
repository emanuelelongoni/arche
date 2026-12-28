import Arche.Lessons.Catalogue.Actions.SolidRotationOrders
namespace Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Axes
open Set
noncomputable section
open Matrix Arche.Lessons.Catalogue.Actions.SolidRotationOrders
open Arche.Lessons.Linear.RotationGroupsOfSolids
local notation "V" => (Fin 3 → ℝ)
local notation "S" => specialOrthogonalGroup (Fin 3) ℝ

private lemma axisOrder {A : Set (Set V)} {p : ℕ} (hp : p.Prime)
    (size : ∀ a ∈ A, IsCyclic (turnsAbout (Rot dod) a) ∧ Nat.card (turnsAbout (Rot dod) a) = p)
    {g : S} (hg : g ∈ turns (Rot dod) A) : orderOf g = p := by
  obtain ⟨hne,a,ha,h⟩ := hg
  have r := orderOf_dvd_natCard (⟨g,h⟩ : turnsAbout (Rot dod) a)
  rw [(size a ha).2, ← Subgroup.orderOf_coe] at r
  exact (Nat.dvd_prime hp |>.mp r).resolve_left (mt orderOf_eq_one_iff.mp hne)

theorem certificate :
    Nat.card (Rot dod) = 60 ∧
    ∀ g : S, g ∈ Rot dod →
      (orderOf g = 2 ↔ g ∈ turns (Rot dod) (edgeAxes dod)) ∧
      (orderOf g = 3 ↔ g ∈ turns (Rot dod) (vertexAxes dod)) ∧
      (orderOf g = 5 ↔ g ∈ turns (Rot dod) (faceAxes dod)) := by
  refine ⟨rotationGroupOrders.1.2.2.2.1, ?_⟩
  obtain ⟨_,f,v,e,_,all⟩ := rotationGroupOrders.2.2
  intro g hg
  have t2 := axisOrder (g := g) Nat.prime_two e
  have t3 := axisOrder (g := g) Nat.prime_three v
  have t5 := axisOrder (g := g) (by decide : Nat.Prime 5) f
  have cases : g = 1 ∨ (g ∈ turns (Rot dod) (faceAxes dod) ∨
      g ∈ turns (Rot dod) (vertexAxes dod)) ∨ g ∈ turns (Rot dod) (edgeAxes dod) := by
    by_cases h : g = 1
    · exact Or.inl h
    have t : g ∈ (Rot dod : Set S) \ {1} := ⟨hg,h⟩
    rw [← all] at t
    exact Or.inr t
  have h : g = 1 → orderOf g = 1 := fun r => r ▸ orderOf_one
  grind only
end
end Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.Axes

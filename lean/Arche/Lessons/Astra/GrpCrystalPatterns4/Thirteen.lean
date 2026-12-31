import Arche.Lessons.Astra.GrpCrystalPatterns4.Conjugacy

noncomputable section

namespace Arche.Lessons.Astra.GrpCrystalPatterns4.Thirteen

open Arche.Lessons.Crystals Bieberbach PlaneGroups
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared Catalogue
open Arche.Lessons.Astra.GrpCrystalPatterns4 Matrices Frames Patterns Conjugacy
open Arche.Lessons.Astra.GrpCrystalPatterns4.Splits

abbrev FiniteSubgroups := {G : Subgroup GLZ // Finite G}
abbrev SplitKinds := {k : Kind // splitKind k = true}

def matrixConjugacy : Setoid FiniteSubgroups where
  r G H := Conjugate G.val H.val
  iseqv := ⟨fun G => conjugate_refl G.val, conjugate_symm, conjugate_trans⟩

private theorem realization (G : FiniteSubgroups) :
    ∃ Γ : Group2, IsCrystallographic Γ ∧ Nonempty (Pattern G.val Γ) := by
  let : Finite G.val := G.property
  exact from_matrices G.val

private def groupFor (G : FiniteSubgroups) : Group2 := (realization G).choose

private theorem groupFor_crystal (G : FiniteSubgroups) : IsCrystallographic (groupFor G) :=
  (realization G).choose_spec.1

private def groupFor_pattern (G : FiniteSubgroups) : Pattern G.val (groupFor G) :=
  (realization G).choose_spec.2.some

private theorem group_alternatives (G : FiniteSubgroups) :
    ∃ k : SplitKinds, Iso (groupFor G) k.val.group := by
  have P := groupFor_pattern G
  obtain ⟨k, hk, hi⟩ := (count.2 _ (groupFor_crystal G)).mp ⟨P.centre,P.lift⟩
  exact ⟨⟨k,hk⟩,hi⟩

def label (G : FiniteSubgroups) : SplitKinds := (group_alternatives G).choose

private theorem label_spec (G : FiniteSubgroups) : Iso (groupFor G) (label G).val.group :=
  (group_alternatives G).choose_spec

private theorem label_iff (G H : FiniteSubgroups) :
    label G = label H ↔ Conjugate G.val H.val := by
  constructor
  · intro h
    apply iso_conjugate (groupFor_pattern G) (groupFor_pattern H)
      (groupFor_crystal G) (groupFor_crystal H)
    exact iso_trans (label_spec G) (iso_symm (h.symm ▸ label_spec H))
  · intro h
    apply Subtype.ext
    apply distinct (label G).property (label H).property
    exact iso_trans (iso_symm (label_spec G))
      (iso_trans (conjugate_iso (groupFor_pattern G) (groupFor_pattern H) h) (label_spec H))

def classifyConjugacy : Quotient matrixConjugacy → SplitKinds :=
  Quotient.lift label fun G H h => (label_iff G H).mpr h

theorem classify_bijective : Function.Bijective classifyConjugacy := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ G =>
      induction b using Quotient.inductionOn with
      | _ H =>
        intro h
        exact Quotient.sound ((label_iff G H).mp h)
  · intro k
    obtain ⟨G, hG, ⟨P⟩⟩ := from_pattern (crystal k.val) ((models k.val).mpr k.property)
    let g : FiniteSubgroups := ⟨G,hG⟩
    refine ⟨Quotient.mk _ g, Subtype.ext ?_⟩
    apply distinct (label g).property k.property
    exact iso_trans (iso_symm (label_spec g))
      (conjugate_iso (groupFor_pattern g) P (conjugate_refl G))

theorem p1_every_point (z : ℂ) :
    ∀ A ∈ pointGroup (Kind.pos .p1).group, ∃ g ∈ (Kind.pos .p1).group, lin g = A ∧ g z = z := by
  intro A h
  change A ∈ pointGroup (Base .square 1) at h
  rw [Positive.base_point (.plain .square)] at h
  exact ⟨1, one_mem _, (map_one lin).trans (Rows.one_case h).symm, rfl⟩

theorem thirteen_solution :
    Nat.card (Quotient matrixConjugacy) = 13 ∧
    (∀ G : Subgroup GLZ, Finite G →
      ∃ Γ : Group2, IsCrystallographic Γ ∧ ∃ P : Pattern G Γ, P.centre = 0 ∧
        (∀ g : Motion, g ∈ Γ ↔ lin g ∈ pointGroup Γ ∧ g 0 ∈ coords P.frame)) ∧
    (∀ Γ : Group2, IsCrystallographic Γ → (HasFullLift Γ ↔
      ∃ k : Kind, splitKind k = true ∧ Iso Γ k.group) ∧
      (HasFullLift Γ → ∃ G : Subgroup GLZ, Finite G ∧ Nonempty (Pattern G Γ))) ∧
    (∀ (G H : Subgroup GLZ) (Γ Δ : Group2), IsCrystallographic Γ → IsCrystallographic Δ →
      Pattern G Γ → Pattern H Δ → (Iso Γ Δ ↔ Conjugate G H)) := by
  refine ⟨?_, fun G hG => from_matrices_at_zero G, fun Γ hΓ => ⟨count.2 Γ hΓ, from_pattern hΓ⟩,
    fun G H Γ Δ hΓ hΔ P Q => ⟨iso_conjugate P Q hΓ hΔ, conjugate_iso P Q⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective classifyConjugacy classify_bijective), Nat.card_eq_fintype_card]
  exact count.1

end Arche.Lessons.Astra.GrpCrystalPatterns4.Thirteen

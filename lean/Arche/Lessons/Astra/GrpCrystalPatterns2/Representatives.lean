import Arche.Lessons.Astra.GrpCrystalPatterns2.Normal
import Arche.Lessons.Astra.GrpCrystalPatterns2.Average

/-! Finitely many affine images and a choice of actual crystallographic representatives.
Only images which really occur are used to choose representatives. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Representatives

open Arche.Lessons.Crystals.Bieberbach Frames Shared Arche.Lessons.Astra.GrpCrystalPatterns2.Normal Codes
open scoped Classical
noncomputable section

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Γ Δ : Subgroup (V ≃ᵃⁱ[ℝ] V)}
variable [FiniteDimensional ℝ V] {n : ℕ}

def possibilities (S : Set (Subgroup (IntGL n))) :=
  ⋃ H ∈ S, Set.range (decode H)

lemma finite_possibilities {S : Set (Subgroup (IntGL n))} (cat : Catalogue S) :
    (possibilities S).Finite := by
  apply cat.1.biUnion
  intro H h
  have := (sizes H (cat.2.1 H h).1).1
  exact Set.finite_range _

lemma bound (H : Subgroup (IntGL n)) (h : Finite H) :
    (Set.range (decode H)).ncard ≤ (Nat.card H ^ n) ^ Nat.card H := by
  obtain ⟨fin,_,card⟩ := sizes H h
  rw [← card, ← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ)).trans (Set.ncard_le_card _)

abbrev Crystal (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V) // IsCrystallographic Γ}

theorem finite_reps (hn : Module.finrank ℝ V = n)
    {S : Set (Subgroup (IntGL n))} (cat : Catalogue S) :
    ∃ R : Set (Subgroup (V ≃ᵃⁱ[ℝ] V)), R.Finite ∧
      (∀ Γ ∈ R, IsCrystallographic Γ) ∧
      ∀ Γ, IsCrystallographic Γ →
        ∃ Δ ∈ R, Nonempty (Γ ≃* Δ) ∧ AffineConjugate Γ Δ := by
  have one (G : Crystal V) : ∃ e : V ≃ Vec n, image e G.val ∈ possibilities S := by
    obtain ⟨H,m,E,s,c,_,_,_,hc⟩ := normal_form hn G.property cat
    exact ⟨chart E.F s, Set.mem_iUnion₂.mpr ⟨H,m,c,hc.symm⟩⟩
  choose e he using one
  let f (G : Crystal V) := image (e G) G.val
  have small : (Set.range f).Finite :=
    (finite_possibilities cat).subset (by rintro _ ⟨g,rfl⟩; exact he g)
  obtain ⟨t,_,ft,et⟩ := small.exists_subset_finite_image_eq
    (f := f) (s := Set.univ) (by rw [Set.image_univ])
  refine ⟨Subtype.val '' t, ft.image _, ?_, ?_⟩
  · rintro _ ⟨G,_,rfl⟩; exact G.property
  intro Γ h
  let G : Crystal V := ⟨Γ,h⟩
  have m : f G ∈ f '' t := et.symm ▸ Set.mem_range_self G
  obtain ⟨D,d,eq⟩ := m
  have iso : Nonempty (Γ ≃* D.val) := iso_of_image (e := e G) (f := e D) eq.symm
  exact ⟨_,⟨D,d,rfl⟩,iso,(Average.affine_iff h D.property).mp iso⟩

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Representatives

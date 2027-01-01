import Arche.Lessons.Astra.GrpCrystalPatterns1.Lines
import Arche.Lessons.Astra.GrpCrystalPatterns1.Fundamental
import Arche.Lessons.Astra.GrpCrystalPatterns1.Bands

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Folding
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Catalogue Rectangles Bands
open Arche.Lessons.Astra.GrpCrystalPatterns1.Papers

variable {Γ Δ : Group2}

/-- The two exceptions in the marks table. -/
theorem equal_marks (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) (w : marks Γ = marks Δ) :
    Iso Γ Δ ∨ (Iso Γ p1 ∧ Iso Δ pg) ∨ (Iso Γ pg ∧ Iso Δ p1) := by
  obtain ⟨s,e⟩ := Catalogue.classify h
  obtain ⟨t,f⟩ := Catalogue.classify k
  have a : table s = table t := by
    rw [← Table.compute,← Table.compute,← (Transfer.invariant h (crystal s) e).1,
      ← (Transfer.invariant k (crystal t) f).1,w]
  rcases Table.compare_rows s t (congrArg Table.sample a) with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (iso_trans e (iso_symm f))
  · exact Or.inr (.inl ⟨e,f⟩)
  · exact Or.inr (.inr ⟨e,f⟩)

lemma clash (h : IsCrystallographic Γ) (k : IsCrystallographic Δ)
    (a : Iso Γ p1) (b : Iso Δ pg) (e : Paper Γ ≃ₜ Paper Δ) : False := by
  obtain ⟨p⟩ := (Transfer.invariant h (crystal_plane false) a).2
  obtain ⟨q⟩ := (Transfer.invariant k facts_pg.1 b).2
  exact Fundamental.distinct ⟨(p.symm.trans e).trans q⟩

theorem criterion (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) :
    Iso Γ Δ ↔ marks Γ = marks Δ ∧ Nonempty (Paper Γ ≃ₜ Paper Δ) := by
  refine ⟨Transfer.invariant h k,?_⟩
  rintro ⟨w,⟨e⟩⟩
  rcases equal_marks h k w with i|⟨a,b⟩|⟨a,b⟩
  · exact i
  · exact (clash h k a b e).elim
  · exact (clash k h b a e.symm).elim

/-- This also applies to the pair of handle and twist counts, or to
any topological invariant distinguishing the two exceptional surfaces. -/
theorem with_invariant {A : Type*} (I : Group2 → A)
    (inv : ∀ Γ Δ, Nonempty (Paper Γ ≃ₜ Paper Δ) → I Γ = I Δ) (sep : I p1 ≠ I pg)
    (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) :
    Iso Γ Δ ↔ marks Γ = marks Δ ∧ I Γ = I Δ := by
  constructor
  · intro j
    obtain ⟨m,e⟩ := Transfer.invariant h k j
    exact ⟨m,inv Γ Δ e⟩
  · rintro ⟨m,w⟩
    rcases equal_marks h k m with i|⟨a,b⟩|⟨a,b⟩
    · exact i
    · have l := inv Γ p1 (Transfer.invariant h (crystal_plane false) a).2
      have r := inv Δ pg (Transfer.invariant k facts_pg.1 b).2
      exact False.elim (sep (l.symm.trans (w.trans r)))
    · have l := inv Δ p1 (Transfer.invariant k (crystal_plane false) b).2
      have r := inv Γ pg (Transfer.invariant h facts_pg.1 a).2
      exact False.elim (sep (l.symm.trans (w.symm.trans r)))

lemma same_empty : marks p1 = marks pg :=
  (Table.compute (.pos .p1)).trans (Table.compute .pg).symm

lemma surfaces :
    Nonempty (Paper p1 ≃ₜ Torus) ∧ Nonempty (Paper pg ≃ₜ KleinBottle) ∧
    Nonempty (KleinBottle ≃ₜ DoubleBand) ∧ ¬Nonempty (Paper p1 ≃ₜ Paper pg) := by
  obtain ⟨q⟩ := Gluing.shape true
  obtain ⟨v⟩ := two_crosscaps
  exact ⟨Gluing.shape false,⟨q⟩,⟨q.symm.trans v⟩,Fundamental.distinct⟩

/-- All orbit lists are given by multiplicity in Data, with explicit lists
and border counts in Catalogue.table. Torus and KleinBottle are rectangle
quotients. DoubleBand glues two Möbius bands along their boundaries. -/
theorem certificate :
    (∀ Γ Δ : Group2, IsCrystallographic Γ → IsCrystallographic Δ →
      (Iso Γ Δ ↔ marks Γ = marks Δ ∧ Nonempty (Paper Γ ≃ₜ Paper Δ)) ∧
      (marks Γ = marks Δ → Iso Γ Δ ∨
        (Iso Γ p1 ∧ Iso Δ pg) ∨ (Iso Γ pg ∧ Iso Δ p1))) ∧
    (marks p1 = marks pg ∧ Nonempty (Paper p1 ≃ₜ Torus) ∧
      Nonempty (Paper pg ≃ₜ KleinBottle) ∧ Nonempty (KleinBottle ≃ₜ DoubleBand) ∧
      ¬Nonempty (Paper p1 ≃ₜ Paper pg)) ∧
    (Fintype.card Kind = 17 ∧ ∀ t : Kind, IsCrystallographic t.group ∧ marks t.group = table t) ∧
    (∀ Γ : Group2, IsCrystallographic Γ →
      (∃ t : Kind, Iso Γ t.group) ∧
      {u | ∃ z, Centre Γ z ∧ fold Γ z = u}.Finite ∧ Finite (Border Γ)) ∧
    (∀ I : Group2 → ℕ × ℕ, (∀ Γ Δ, Nonempty (Paper Γ ≃ₜ Paper Δ) → I Γ = I Δ) →
      I p1 ≠ I pg → ∀ Γ Δ : Group2, IsCrystallographic Γ → IsCrystallographic Δ →
        (Iso Γ Δ ↔ marks Γ = marks Δ ∧ I Γ = I Δ)) := by
  exact ⟨fun _ _ h k => ⟨criterion h k,equal_marks h k⟩,⟨same_empty,surfaces⟩,
    ⟨by decide,fun t => ⟨crystal t,Table.compute t⟩⟩,
    fun _ h => ⟨Catalogue.classify h,Lines.finite h⟩,
    fun I inv sep _ _ => with_invariant I inv sep⟩

end Arche.Lessons.Astra.GrpCrystalPatterns1.Folding

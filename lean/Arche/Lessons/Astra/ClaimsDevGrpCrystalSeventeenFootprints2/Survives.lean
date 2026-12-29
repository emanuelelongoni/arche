import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Nets
import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Features

namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Survives
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Shared
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations
open scoped ComplexConjugate Classical
open Complex (I I_mul_I I_ne_zero)
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Features
open Arche.Lessons.Astra.GrpCrystalPatterns1


variable {Γ Δ : Group2}

lemma preserves (h : IsCrystallographic Γ) (k : IsCrystallographic Δ) (φ : Γ ≃* Δ) :
    (mirror Γ → mirror Δ) ∧ (quarter Γ → quarter Δ) ∧ (bareGlide Γ → bareGlide Δ) := by
  obtain ⟨E⟩ := Linear.extension h k φ
  obtain ⟨v,w⟩ := Affine.average h E
  let f : ℂ ≃ ℂ := E.F.toEquiv.trans (Equiv.addRight v)
  have eqv (g : Γ) (z : ℂ) : f ((g:Motion) z) = (φ g:Motion) (f z) := by
    change E.F ((g:Motion) z) + v = (φ g:Motion) (E.F z + v)
    rw [apply_eq (g:Motion) z,apply_eq (φ g:Motion) (E.F z + v),map_add,map_add,E.acts]
    conv_lhs => rw [w g,Affine.Df]
    abel
  have fixes (g : Γ) (z : ℂ) : (φ g:Motion) (f z) = f z ↔ (g:Motion) z = z := by
    rw [← eqv,f.injective.eq_iff]
  have preservesAxis (g : Γ) (d : dt (lin (g:Motion)) = -1) (z : ℂ) :
      f z ∈ axis (φ g:Motion) ↔ z ∈ axis (g:Motion) := by
    rw [midpoint ((E.sign g).trans d),midpoint d,← eqv,← eqv]
    have affine (x y : ℂ) : f x + f y = E.F (x+y) + (v+v) := by
      change (E.F x + v) + (E.F y + v) = _
      rw [map_add]; abel
    rw [affine,affine,add_left_inj,E.F.injective.eq_iff]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨g,d,z,hz⟩
    exact ⟨φ g,(E.sign g).trans d,f z,(fixes g z).mpr hz⟩
  · rintro ⟨g,⟨z,hz⟩,q⟩
    refine ⟨φ g,⟨f z,(fixes g z).mpr hz⟩,(quarter_linear _).mpr ?_⟩
    intro x
    obtain ⟨y,rfl⟩ := E.F.surjective x
    rw [← E.acts,← E.acts,(quarter_linear _).mp q,map_neg]
  · rintro ⟨g,d,free,none⟩
    refine ⟨φ g,(E.sign g).trans d,?_,?_⟩
    · intro y
      obtain ⟨x,rfl⟩ := f.surjective y
      exact fun e => free x ((fixes _ _).mp e)
    · rintro ⟨s,e,⟨y,hy⟩,spec⟩
      obtain ⟨r,rfl⟩ := φ.surjective s
      obtain ⟨x,rfl⟩ := f.surjective y
      exact none ⟨r,(E.sign r).symm.trans e,⟨x,(fixes _ _).mp hy⟩,
        fun z => (fixes r z).symm.trans ((spec (f z)).trans (preservesAxis g d z))⟩

/-- The three implications and separate counterexamples to the other two. -/
theorem certificate :
    (∀ Γ Δ : Group2, IsCrystallographic Γ → IsCrystallographic Δ → Iso Γ Δ →
      (mirror Γ → mirror Δ) ∧ (quarter Γ → quarter Δ) ∧ (bareGlide Γ → bareGlide Δ)) ∧
    (∃ Γ Δ : Group2, IsCrystallographic Γ ∧ IsCrystallographic Δ ∧ Iso Γ Δ ∧
      shortestLength (lattice Γ) 1 ∧ ¬shortestLength (lattice Δ) 1) ∧
    (∃ Γ Δ : Group2, IsCrystallographic Γ ∧ IsCrystallographic Δ ∧ Iso Γ Δ ∧
      (lattice Γ : Set ℂ) = net 1 1 ∧ (lattice Δ : Set ℂ) = net 4 1 ∧
      perpendicularShortest (lattice Γ) ∧ ¬perpendicularShortest (lattice Δ) ∧
      ∀ z, shortest (lattice Δ) z → z = I ∨ z = -I) :=
  ⟨fun _ _ h k ⟨φ⟩ => preserves h k φ,Nets.lengths_change,Nets.angles_change⟩
end
end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Survives

import Arche.Lessons.Astra.NtClassOneTheLastOne1.Invariant
import Arche.Lessons.Astra.NtClassOneTheLastOne1.Representation
import Arche.Lessons.Astra.NtClassOneTheLastOne1.Cusp
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.NumberTheory.ModularForms.LevelOne.SingularModuli

namespace Arche.Lessons.Astra.NtClassOneTheLastOne1.Lattice
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtClassOneTheLastOne1.Shared
open PeriodPair TauCeti.ModularForm Arche.Lessons.Astra.NtClassOneTheLastOne1.Representation

variable {p : ℕ}

lemma basis (h : PrimeData p) (x : ℂ) : x ∈ (tau p h).periodPair.lattice ↔ x ∈ ints p := by
  rw [PeriodPair.mem_lattice, UpperHalfPlane.periodPair_ω₁,UpperHalfPlane.periodPair_ω₂,coeffs h]
  change (∃ m n : ℤ, (m:ℂ)*om p + (n:ℂ)*1 = x) ↔ _
  constructor
  · rintro ⟨m,n,rfl⟩
    exact ⟨n,m,by ring⟩
  · rintro ⟨m,n,rfl⟩
    exact ⟨n,m,by ring⟩

lemma standard (h : PrimeData p) : Scaled p 1 (tau p h).periodPair := by
  refine ⟨one_ne_zero, fun z => ?_⟩
  rw [basis h]
  simp

lemma scaled_invariant (h : PrimeData p) {M : PeriodPair} {c : ℂ} (s : Scaled p c M) :
    invariant M = invariant (tau p h).periodPair := by
  let d : ℂˣ := Units.mk0 c s.nonzero
  have he : M.lattice = (d • (tau p h).periodPair).lattice := by
    ext z
    rw [s.lattice,PeriodPair.mem_lattice_smul_iff]
    simp only [basis h, d, Units.val_mk0]
    exact exists_congr fun x => and_congr_right (fun _ => eq_comm)
  rw [invariant, invariant, ← PeriodPair.weierstrassCurve_j, ← PeriodPair.weierstrassCurve_j]
  exact PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul he

lemma j_lattice (h : PrimeData p) : invariant (tau p h).periodPair = j (tau p h) := by
  rw [invariant,← PeriodPair.weierstrassCurve_j,UpperHalfPlane.weierstrassCurve_j_periodPair]

lemma integral (h : PrimeData p) : IsIntegral ℤ (j (tau p h)) := by
  apply isIntegral_j_of_quadratic (a := 1) (b := -1) (c := ↑((p+1)/4 : ℕ)) (by decide)
  rw [show (↑(tau p h) : ℂ) = om p from rfl, Int.cast_one, Int.cast_neg,Int.cast_one,
    Int.cast_natCast, om_sq h]
  ring

theorem whole (h : PrimeData p) [IsPrincipalIdealRing (ints p)] :
    ∃ n : ℤ, j (tau p h) = (n:ℂ) := by
  apply Invariant.integer (integral h)
  rw [← j_lattice]
  refine Invariant.rational h (standard h) (rational_multiples _) ?_
    (fun _ _ hn => exists_g₂_g₃_eq hn) (fun _ _ hs => scaled_invariant h hs)
  rw [← PeriodPair.weierstrassCurve_Δ]
  exact PeriodPair.weierstrassCurve_Δ_ne_zero _

/-- Choose g₂=g₃ rational and realize this pair on a scaling of O. -/
theorem normalized_lattice (h : PrimeData p) {n : ℤ} (hj : j (tau p h) = (n:ℂ)) :
    ∃ (L : PeriodPair) (c : ℂ), Scaled p c L ∧ L.g₂ ≠ 0 ∧ L.g₃ ≠ 0 ∧ invariant L = (n:ℂ) ∧
      ∀ σ : Sym, σ L.g₂ = L.g₂ ∧ σ L.g₃ = L.g₃ := by
  obtain ⟨ha,hd,hj',hf⟩ := Invariant.normalize (Cusp.bound h hj)
  obtain ⟨L,h₂,h₃⟩ := exists_g₂_g₃_eq hd
  have he : invariant L = (n:ℂ) := by rw [invariant,h₂,h₃];exact hj'
  have he' : (tau p h).periodPair.weierstrassCurve.j = L.weierstrassCurve.j := by
    rw [UpperHalfPlane.weierstrassCurve_j_periodPair,hj,PeriodPair.weierstrassCurve_j]
    exact he.symm
  obtain ⟨d,hL⟩ := homothetic_def.mp (weierstrassCurve_j_eq_iff.mp he')
  refine ⟨L,d,⟨d.ne_zero,fun z => ?_⟩,by rwa [h₂],by rwa [h₃],he,?_⟩
  · rw [hL,PeriodPair.mem_lattice_smul_iff]
    simp only [basis h]
    exact exists_congr fun x => and_congr_right (fun _ => eq_comm)
  · intro σ
    rw [h₂,h₃]
    exact ⟨hf σ,hf σ⟩
end
end Arche.Lessons.Astra.NtClassOneTheLastOne1.Lattice


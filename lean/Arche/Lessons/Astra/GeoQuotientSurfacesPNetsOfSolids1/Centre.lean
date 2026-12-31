import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Directions
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.MatrixGroup
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Centre
open Arche.Lessons.Invariants.KleinGroup (Pt SL)
open Arche.Lessons.Linear SU2CoversSO3
open Poles Canonical Directions Topology Set
noncomputable section

variable (G : Subgroup Q) [Finite G] {J : Type} (D : Insert.Corners (Base G) (Space G) J)
  (ho : D.o = (orbit G).o) (hq : D.q = (orbit G).q)

lemma fibres (p r : Pt) : q (orbit G) D ho hq p = q (orbit G) D ho hq r ↔
    p ∈ OrbitForms.points (MatrixGroup.group G) r := by
  rw [eq_comm,Subtype.ext_iff,MatrixGroup.points_iff]
  change (orbit G).ρ (Frame.make 0 r.rep) = (orbit G).ρ (Frame.make 0 p.rep) ↔ _
  rw [(orbit G).orbit]
  refine exists_congr fun g => ?_
  change Frame.changeBasis (Station.rot g.val) _ = _ ↔ _
  rw [Frame.changeBasis_make _ _ _ r.rep_ne_zero,axis_eq _ _ _ p.rep_ne_zero,p.mk_rep]


def Line (ho : D.o = (orbit G).o) (hq : D.q = (orbit G).q) (minus : (-1 : Q) ∈ G) : Prop :=
  ∃ ψ : D.sphere ≃ₜ OnePoint ℂ, IsEmbedding (D.paramCentre ψ) ∧
    range (D.paramCentre ψ) = D.central ∧
    (N G = 1 → ∀ p, ψ (q (orbit G) D ho hq p) = slope p) ∧
    ∀ h : 2 ≤ N G, ∃ a b : Pt, a ∉ OrbitForms.points (MatrixGroup.group G) b ∧
      ∀ p, ψ (q (orbit G) D ho hq p) = Pencil.ratio (MatrixGroup.poles G minus h) a b p

lemma line (minus : (-1 : Q) ∈ G) : Line G D ho hq minus := by
  have : CompactSpace D.sphere :=
    isCompact_iff_compactSpace.mp (D.proper.isCompact_preimage isCompact_singleton)
  have eq := fibres G D ho hq
  have qt := Directions.quot (orbit G) D ho hq
  by_cases h : 2 ≤ N G
  · let b := Directions.line (0 : ℂ)
    have : Infinite Pt := Infinite.of_injective (fun t : ℂ => Directions.line t) (by
      intro x y e
      simpa [Directions.slope_line] using congrArg Directions.slope e)
    obtain ⟨a,ha⟩ := (OrbitForms.points (MatrixGroup.group G) b).finite_toSet.exists_notMem
    obtain ⟨ψ,e⟩ := Pencil.pencil (MatrixGroup.poles G minus h) a b ha _ eq qt
    exact ⟨ψ,(D.centre_embedding ψ).1,(D.centre_embedding ψ).2.1,
      fun h' => by omega, fun _ => ⟨a,b,ha,e⟩⟩
  have pos : 0 < N G := Nat.card_pos
  have h1 : N G = 1 := by omega
  obtain ⟨ψ,e⟩ := Directions.plain _ (fun p r he =>
    (MatrixGroup.trivial G h1 p r).mp ((eq p r).mp he)) qt
  exact ⟨ψ,(D.centre_embedding ψ).1,(D.centre_embedding ψ).2.1,
    fun _ => e,fun hh => (h hh).elim⟩
end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Centre

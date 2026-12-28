import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.MatrixGroup

noncomputable section
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Partition
open Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1 Poles MatrixGroup
open Arche.Lessons.Linear SU2CoversSO3 PolesOfRotationGroup
open Arche.Lessons.Invariants.KleinGroup (Pt SL)
open scoped Classical
attribute [local instance] PoleCountingEquation.poleAction PoleCountingEquation.orbitEnum
set_option maxHeartbeats 800000
variable {G : Subgroup Q} [Finite G]

/-- Keep the three orbits distinct even if a depth occurs twice. -/
lemma indices {k : ℕ} (row : ordered G = [2,3,k]) :
    ∃ a b c : Orbs G, depth G a = 2 ∧ depth G b = 3 ∧ depth G c = k ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ i, i = a ∨ i = b ∨ i = c := by
  have e : Finset.univ.val.map (depth G) = 2 ::ₘ 3 ::ₘ k ::ₘ 0 := by
    rw [← Multiset.sort_eq (Finset.univ.val.map (depth G)) (· ≤ ·),show (Finset.univ.val.map (depth G)).sort (· ≤ ·) = _ from row]
    rfl
  obtain ⟨a,_,ha,e⟩ := (Multiset.map_eq_cons _ _ _ _).mpr e
  obtain ⟨b,hb',hb,e⟩ := (Multiset.map_eq_cons _ _ _ _).mpr e
  obtain ⟨c,hc',hc,e⟩ := (Multiset.map_eq_cons _ _ _ _).mpr e
  simp only [← Finset.erase_val,Finset.mem_val,Finset.mem_erase] at hb' hc' e
  refine ⟨a,b,c,ha,hb,hc,Ne.symm hb'.1,Ne.symm hc'.2.1,Ne.symm hc'.1,?_⟩
  intro i
  by_contra! hn
  have hi : i ∈ ((Finset.univ.erase a).erase b).erase c := by simp [hn.1,hn.2.1,hn.2.2]
  have z := Multiset.card_map (depth G) (((Finset.univ.erase a).erase b).erase c).val
  rw [e,Multiset.card_zero] at z
  exact (Finset.card_pos.mpr ⟨i,hi⟩).ne z

def rep (i : Orbs G) := dir.symm (axis G i.out)

lemma rep_orbit (i : Orbs G) (p : P G) :
    dir.symm (axis G p) ∈ OrbitForms.points (group G) (rep i) ↔
      Quotient.mk (MulAction.orbitRel (R G) (P G)) p = i := by
  rw [← own,transported,OrbitForms.mem_points,MulAction.mem_orbit_iff,(equiv G).surjective.exists]
  constructor
  · rintro ⟨g,e⟩
    refine ⟨g.val,g.property,?_⟩
    have he := congrArg dir e
    rwa [← dir_action,rep,dir.apply_symm_apply,dir.apply_symm_apply] at he
  · rintro ⟨g,hg,e⟩
    refine ⟨⟨g,hg⟩,dir.injective ?_⟩
    rw [← dir_action,rep,dir.apply_symm_apply,dir.apply_symm_apply]
    exact e

lemma sep {i j : Orbs G} (h : i ≠ j) : rep i ∉ OrbitForms.points (group G) (rep j) :=
  fun e => h ((Quotient.out_eq i).symm.trans ((rep_orbit j i.out).mp e))

lemma locate (p : Pt) (hp : 2 ≤ n G (dir p)) :
    ∃ i : Orbs G, p ∈ OrbitForms.points (group G) (rep i) ∧ n G (dir p) = depth G i := by
  have h : (dir p).val ∈ PolesOfRotationGroup.poles (R G) :=
    ((polesOfRotationGroup (R G)).2.2.2.1 _ (dir p).property).2.2.1.mpr hp
  let q : P G := ⟨_,h⟩
  let i : Orbs G := Quotient.mk _ q
  have e : axis G q = dir p := rfl
  refine ⟨i,?_,?_⟩
  · simpa only [e,dir.symm_apply_apply] using (rep_orbit i q).mpr rfl
  · rw [← e]
    exact (invariant G i.out q ((own G i q).mpr rfl)).symm

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Partition

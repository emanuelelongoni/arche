import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Station
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.OrbitForms

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.MatrixGroup
open Arche.Lessons.Linear SU2CoversSO3 PolesOfRotationGroup
open Arche.Lessons.Invariants.KleinGroup (Pt SL)
open Poles Station
noncomputable section

def hom : Q →* SL where
  toFun q := ⟨psi q.val,by rw [psi_det,norm_one]; simp⟩
  map_one' := Subtype.ext psi_one
  map_mul' q r := Subtype.ext (psi_mul q.val r.val)

lemma inj : Function.Injective hom :=
  fun _ _ h => Subtype.ext (psi_inj (congrArg (fun m : SL => m.val) h))

variable (G : Subgroup Q)
def group : Subgroup SL := G.map hom
def equiv : G ≃* group G := G.equivMapOfInjective hom inj

lemma smul_mk (g : G) (v : W) (hv : v ≠ 0) :
    equiv G g • Projectivization.mk ℂ v hv =
      Projectivization.mk ℂ (rot g.val v) ((map_ne_zero_iff _ (rot g.val).injective).mpr hv) :=
  Projectivization.smul_mk _ _

lemma smul_rep (g : G) (r : Pt) :
    equiv G g • r = Projectivization.mk ℂ (rot g.val r.rep)
      ((map_ne_zero_iff _ (rot g.val).injective).mpr r.rep_ne_zero) := by
  rw [← smul_mk _ _ _ r.rep_ne_zero, r.mk_rep]

variable [Finite G]
instance finiteGroup : Finite (group G) := Finite.of_surjective _ (equiv G).surjective

lemma points_iff (p r : Pt) :
    p ∈ OrbitForms.points (group G) r ↔ ∃ g : G,
      Projectivization.mk ℂ (rot g.val r.rep)
        ((map_ne_zero_iff _ (rot g.val).injective).mpr r.rep_ne_zero) = p := by
  rw [OrbitForms.mem_points,MulAction.mem_orbit_iff,(equiv G).surjective.exists]
  exact exists_congr fun g => by rw [smul_rep]

lemma points_mk_iff (u v : W) (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk ℂ u hu ∈ OrbitForms.points (group G) (Projectivization.mk ℂ v hv) ↔
      ∃ g : G, Projectivization.mk ℂ (rot g.val v)
        ((map_ne_zero_iff _ (rot g.val).injective).mpr hv) = Projectivization.mk ℂ u hu := by
  rw [OrbitForms.mem_points,MulAction.mem_orbit_iff,(equiv G).surjective.exists]
  exact exists_congr fun g => by rw [smul_mk]

def dir : Pt ≃ Axis :=
  (Projectivization.equivSubmodule ℂ W).trans (Equiv.ofBijective point poles_bij).symm

lemma direction (p : Pt) : eig (dir p) = p.submodule := by
  exact congrArg (fun L : CP => L.val)
    ((Equiv.ofBijective point poles_bij).apply_symm_apply ((Projectivization.equivSubmodule ℂ W) p))

omit [Finite G] in
lemma dir_action (g : G) (p : Pt) : image g.val (dir p) = dir (equiv G g • p) := by
  apply (move_iff _ _ _).mpr
  intro v
  rw [direction,direction,smul_rep,Projectivization.submodule_mk,p.submodule_eq,
    Submodule.mem_span_singleton,Submodule.mem_span_singleton]
  change (∃ a : ℂ, a • rot g.val p.rep = rot g.val v) ↔ _
  exact exists_congr fun a => by rw [← map_smul,(rot g.val).injective.eq_iff]

open MulAction

lemma stab_card (p : Pt) (minus : (-1 : Q) ∈ G) :
    Nat.card (stabilizer (group G) p) = 2 * n G (dir p) := by
  rw [← size G minus]
  let f : station G (dir p) → stabilizer (group G) p := fun g =>
    ⟨equiv G ⟨g.val,g.property.1⟩,by
      rw [mem_stabilizer_iff, ← dir.injective.eq_iff, ← dir_action]
      exact ((station_mem G _ _).mp g.property).2⟩
  apply Eq.symm
  apply Nat.card_congr
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    exact Subtype.ext (congrArg (fun c : G => c.val) ((equiv G).injective
      (congrArg (fun c : stabilizer (group G) p => c.val) h)))
  · rintro ⟨g,hg⟩
    obtain ⟨q,rfl⟩ := (equiv G).surjective g
    refine ⟨⟨q.val,(station_mem G _ _).mpr ⟨q.property,?_⟩⟩,rfl⟩
    rw [dir_action,mem_stabilizer_iff.mp hg]

lemma orbit_size (minus : (-1 : Q) ∈ G) (p : Pt) :
    (OrbitForms.points (group G) p).card * n G (dir p) = N G := by
  have t := Nat.card_congr (orbitProdStabilizerEquivGroup (group G) p)
  rw [Nat.card_prod,stab_card G p minus,← Nat.card_congr (equiv G).toEquiv,twice G minus] at t
  rw [OrbitForms.card_points]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [mul_left_comm]
  exact t

lemma trivial (h : N G = 1) (p r : Pt) :
    p ∈ OrbitForms.points (group G) r ↔ p = r := by
  rw [OrbitForms.mem_points,MulAction.mem_orbit_iff,(equiv G).surjective.exists]
  constructor
  · rintro ⟨g,rfl⟩
    have : Subsingleton (R G) := Finite.card_le_one_iff_subsingleton.mp h.le
    have e : pi g.val = 1 := congrArg (fun q : R G => q.val)
      (Subsingleton.elim (⟨pi g.val,g.val,g.property,rfl⟩ : R G) 1)
    apply dir.injective
    rw [← dir_action]
    apply Subtype.ext
    change (pi g.val).val.mulVec _ = _
    rw [e]
    exact Matrix.one_mulVec _
  · rintro rfl
    exact ⟨1,by simp⟩

attribute [local instance] PoleCountingEquation.finitePoles

lemma finite_poles : {p : Pt | 2 ≤ n G (dir p)}.Finite := by
  apply (Set.finite_range (fun q : P G => dir.symm (axis G q))).subset
  intro p hp
  have h : (dir p).val ∈ poles (R G) :=
    ((polesOfRotationGroup (R G)).2.2.2.1 _ (dir p).property).2.2.1.mpr hp
  exact ⟨⟨_,h⟩,dir.symm_apply_apply p⟩

lemma all_powers (minus : (-1 : Q) ∈ G) (h : 2 ≤ N G) (q : G) :
    ∃ (x : Axis), 2 ≤ n G x ∧ ∃ m : ℕ, gen G x ^ m = q.val := by
  have ne : ordered G ≠ [] := by
    intro e
    have row := solve G minus h
    simp [PoleCountingEquation.Row,e] at row
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨o,rfl⟩ := (mem_ordered G k).mp hk
  by_cases h₁ : q.val = 1
  · exact ⟨_,two G o.out,0,by rw [pow_zero,h₁]⟩
  by_cases h₂ : q.val = -1
  · exact ⟨_,two G o.out,_,(genHalf G _ (two G o.out)).trans h₂.symm⟩
  obtain ⟨p,m,_,_,e⟩ := represent G minus q.val q.property h₁ h₂
  exact ⟨_,two G p,m,e⟩

/-- The projective data used by the orbit pencil, with the positive half-angle generator. -/
def poles (minus : (-1 : Q) ∈ G) (h : 2 ≤ N G) : OrbitForms.Poles (group G) (N G) where
  positive := h
  n p := n G (dir p)
  poles := finite_poles G
  size := orbit_size G minus
  gen p := if hp : 2 ≤ n G (dir p) then
    equiv G ⟨gen G (dir p),belongs G minus _ hp⟩ else 1
  turn p hp := by
    rw [dite_eq_left hp]
    have hm : p.rep ∈ eig (dir p) := by
      rw [direction,p.submodule_eq]
      exact Submodule.mem_span_singleton_self _
    have he := Poles.split (dir p) (Real.pi / n G (dir p)) _ hm
    rw [Complex.ofReal_div,Complex.ofReal_natCast,div_mul_eq_mul_div] at he
    exact he
  powers g := by
    obtain ⟨q,rfl⟩ := (equiv G).surjective g
    obtain ⟨x,hx,m,e⟩ := all_powers G minus h q
    refine ⟨dir.symm x,by simpa using hx,m,?_⟩
    have hx' : 2 ≤ n G (dir (dir.symm x)) := by simpa using hx
    rw [dite_eq_left hx', ← map_pow]
    apply congrArg (equiv G)
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    simpa using e

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.MatrixGroup

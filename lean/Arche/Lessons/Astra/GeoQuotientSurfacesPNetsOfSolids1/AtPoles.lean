import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Frame
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Station
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Neighborhoods

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.AtPoles

open Arche.Lessons.Linear SU2CoversSO3 PolesOfRotationGroup
open Poles Station Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Frame Neighborhoods FiniteOrbit
open scoped Quaternion
attribute [local instance] PoleCountingEquation.poleAction PoleCountingEquation.orbitEnum

lemma atNorth (v : W) (hv : v ≠ 0) : make 0 v = x 0 ↔ v ∈ eig north := by
  rw [north_iff]
  by_cases h : v 0 ≠ 0
  · rw [make_x _ _ h,x_open.injective.eq_iff]
    simp [Prod.ext_iff,div_eq_zero_iff,h]
  rw [make_y _ _ ((Frame.nonzero hv).resolve_left h),not_ne_iff.mp h,zero_div]
  exact iff_of_false (y_ne_x_zero _ _) ((Frame.nonzero hv).resolve_left h)

lemma north_chart (q : Q) (v : W) (hv : v ≠ 0) :
    make 0 v = changeBasis (rot q) (x 0) ↔ v ∈ eig (image q north) := by
  rw [← (changeBasis (rot q)).symm.injective.eq_iff,Homeomorph.symm_apply_apply,
    changeBasis_symm,changeBasis_make _ _ _ hv,
    atNorth _ ((map_ne_zero_iff _ (rot q).symm.injective).mpr hv),← moves q]
  rw [show (psi q.val).mulVec ((rot q).symm v) = v from (rot q).apply_symm_apply _]

lemma axis_move (q u v : Q) :
    changeBasis (rot q) (changeBasis (rot u) (x 0)) = changeBasis (rot v) (x 0) ↔
      image q (image u north) = image v north := by
  let w := rot q (frame u 1 0)
  have he : changeBasis (rot q) (changeBasis (rot u) (x 0)) = make 0 w := by
    change changeBasis _ (act _ (x _)) = _
    rw [act_x,changeBasis_make _ _ _ ((map_ne_zero_iff _ (rot u).injective).mpr
      (fun h => one_ne_zero (congrFun h 0)))]
    rfl
  have hw : w ≠ 0 := (map_ne_zero_iff _ (rot q).injective).mpr
    ((map_ne_zero_iff _ (rot u).injective).mpr fun h => one_ne_zero (congrFun h 0))
  have hm : w ∈ eig (image q (image u north)) := (moves _ _ _).mpr (Station.first u)
  rw [he,north_chart _ _ hw]
  refine ⟨fun h => ?_,fun h => h ▸ hm⟩
  have e := faithful hw ((in_eig.mp hm).trans (in_eig.mp h).symm)
  exact Subtype.ext (by simpa only [part_vec] using congrArg part e)

lemma move {u q : Q} {d i : ℕ} (h : Acts (atBasis u q) d i) (p : Atlas.P) :
    changeBasis (rot q) (changeBasis (rot u) (x p)) =
    changeBasis (rot u) (x (Cyclic.eta d ^ i * p.1,(Cyclic.eta d ^ i)⁻¹ * p.2)) := by
  apply (changeBasis (rot u)).symm.injective
  rw [Homeomorph.symm_apply_apply,changeBasis_symm,changeBasis_comp,changeBasis_comp]
  change act (atBasis u q) (x p) = _
  rw [act_x,make_x _ _ (h p.1 p.2).1,(h p.1 p.2).2]

variable (G : Subgroup Q) [Finite G] {B T : Type} [TopologicalSpace B] [TopologicalSpace T]
  (O : Orbit G B T) (action : ∀ g : G, O.a g = changeBasis (rot g.val))

def basis (j : Orbs G) : Q := (all_axes (axis G j.out)).choose
lemma direction (j : Orbs G) : image (basis G j) north = axis G j.out :=
  (all_axes (axis G j.out)).choose_spec

def view (j : Orbs G) (p : Atlas.P) := changeBasis (rot (basis G j)) (x p)

include action in
theorem frames (minus : (-1 : Q) ∈ G) :
    Frames O (depth G) (view G) := by
  refine ⟨fun j => two G j.out,fun j => (changeBasis (rot (basis G j))).isOpenEmbedding.comp
    x_open,fun j => blow_changeBasis_x _,?_,?_⟩
  · intro j k e
    obtain ⟨g,hg⟩ := (O.orbit _ _).mp e
    unfold view at hg
    rw [action,axis_move,direction,direction] at hg
    exact ((own G j k.out).mp ((transported G j.out k.out).mpr ⟨g,g.property,hg⟩)).symm.trans
      (Quotient.out_eq _)
  intro j p r
  obtain ⟨forward,back⟩ := all_powers G minus (axis G j.out) (two G j.out)
    (basis G j) (direction G j)
  constructor
  · rintro ⟨g,hg,he⟩
    unfold view at hg he
    rw [action,axis_move,direction] at hg
    obtain ⟨i,hi,ha⟩ := forward g.val ((station_mem G _ _).mpr ⟨g.property,hg⟩)
    rw [action,move ha] at he
    exact ⟨i,hi,(x_open.injective ((changeBasis _).injective he)).symm⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨g,hg,ha⟩ := back i hi
  obtain ⟨mem,fix⟩ := (station_mem G g _).mp hg
  refine ⟨⟨g,mem⟩,?_,?_⟩
  · unfold view
    rw [action,axis_move,direction]
    exact fix
  rw [action]
  exact move ha p

lemma trivial_action (q : Q) (h : q = 1 ∨ q = -1) (z : L) :
    changeBasis (rot q) z = z := by
  obtain ⟨w,v,hv,rfl⟩ := all_make z
  rw [changeBasis_make _ _ _ hv]
  rcases (Station.free q v hv).mpr h with he|he
  · rw [he]
  rw [he,← neg_one_smul ℂ v, make_scale _ _ _ (by simp)]
  simp

lemma action_free (q : Q) (w : ℂ) (v : W) (hv : v ≠ 0)
    (h : changeBasis (rot q) (make w v) = make w v) (hw : w ≠ 0) : q = 1 ∨ q = -1 := by
  have e := congrArg (fun z : L => Atlas.proj 2 z.val) h
  rw [changeBasis_make _ _ _ hv,proj_make _ _ ((map_ne_zero_iff _ (rot q).injective).mpr hv),
    proj_make _ _ hv] at e
  simp only [Prod.mk.injEq,mul_assoc,mul_right_inj' hw] at e
  have he : Cyclic.project 2 (v 0,v 1) = Cyclic.project 2 (rot q v 0,rot q v 1) := by
    exact Subtype.ext (Prod.ext e.1.symm (Prod.ext e.2.1.symm e.2.2.symm))
  obtain ⟨i,hi,eq⟩ := (Cyclic.fibres 2 (by decide) _ _).mpr he
  have η : Cyclic.eta 2 = -1 := by
    unfold Cyclic.eta
    rw [show (2:ℂ)*Real.pi*Complex.I/(↑(2:ℕ) : ℂ) = Real.pi*Complex.I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  apply (Station.free q v hv).mp
  interval_cases i
  · simp only [pow_zero,inv_one,one_mul,Prod.mk.injEq] at eq
    exact Or.inl (by funext j; fin_cases j; exact eq.1; exact eq.2)
  · simp only [η,pow_one,inv_neg,inv_one,neg_one_mul,Prod.mk.injEq] at eq
    exact Or.inr (by funext j; fin_cases j; exact eq.1; exact eq.2)

lemma direction_exists (v : W) (hv : v ≠ 0) :
    ∃ u : Q, make 0 v = changeBasis (rot u) (x 0) := by
  obtain ⟨q,t,ht,hq⟩ := lift_vector v hv
  refine ⟨q,(north_chart q v hv).mpr ?_⟩
  have h := (moves q north Poles.e).mpr ((north_iff _).mpr rfl)
  rw [hq, in_eig, Matrix.mulVec_smul, smul_comm Complex.I t] at h
  exact in_eig.mpr ((smul_right_injective W ht) h)

include action in
lemma regular_free (D : Insert.Corners B T (Orbs G))
    (hr : (D.U none : Set B) = (Set.range (fun j => O.ρ (view G j 0)))ᶜ)
    (z : L) (hz : O.ρ z ∈ D.U none) (g : G) (hg : O.a g z = z) :
    ∀ y, O.a g y = y := by
  rw [action] at hg ⊢
  obtain ⟨w,v,hv,rfl⟩ := all_make z
  by_cases hw : w ≠ 0
  · exact trivial_action _ (action_free _ _ _ hv hg hw)
  obtain rfl := not_ne_iff.mp hw
  obtain ⟨u,hu⟩ := direction_exists v hv
  rw [hu,axis_move] at hg
  by_cases e : g.val = 1 ∨ g.val = -1
  · exact trivial_action _ e
  have hp := (pole_equiv G (image u north)).mpr
    ⟨g,g.property,(not_or.mp e).1,(not_or.mp e).2,hg⟩
  let p : Poles.P G := ⟨_,hp⟩
  let j : Orbs G := Quotient.mk _ p
  obtain ⟨k,hk,h⟩ := (transported G j.out p).mp ((own G j p).mpr rfl)
  have he : O.ρ (view G j 0) = O.ρ (make 0 v) := by
    refine (O.orbit _ _).mpr ⟨⟨k,hk⟩,?_⟩
    rw [action,hu,view,axis_move,direction]
    exact h
  have hn : O.ρ (make 0 v) ∈ (D.U none : Set B) := hz
  rw [hr] at hn
  exact (hn ⟨j,he⟩).elim

include action in
theorem certificate [T2Space B] (minus : (-1 : Q) ∈ G) :
    ∃ D : Insert.Corners B T (Orbs G), D.n = depth G ∧ D.o = O.o ∧ D.q = O.q ∧
      Frames O D.n (view G) ∧
      (∀ z, O.ρ z ∈ D.U none → ∀ g, O.a g z = z → ∀ y, O.a g y = y) ∧
      (∀ g, ∃ e, O.a g = changeBasis e) ∧
      (∀ j, ∃ e, view G j = changeBasis e ∘ x) ∧
      (∀ j (y : D.U (some j)), ∃ p, y.val = O.ρ (view G j p) ∧
        D.d j y = Cyclic.invariants (D.n j) p) ∧
      ∀ j, ∀ᶠ p in nhds (0 : Atlas.P), ∃ y : D.U (some j),
        y.val = O.ρ (view G j p) ∧ D.d j y = Cyclic.invariants (D.n j) p := by
  have H := frames G O action minus
  obtain ⟨D,hn,ho,hq,hr,hd,he⟩ := corners O (depth G) (view G) H
  refine ⟨D,hn,ho,hq,by rwa [hn],regular_free G O action D hr,
    fun g => ⟨_,action g⟩,fun j => ⟨rot (basis G j),rfl⟩,?_,?_⟩
  · rw [hn]; exact hd
  rw [hn]; exact he

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.AtPoles


import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Canonical
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Resolution
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Directions
open Arche.Lessons.Invariants.KleinGroup (Pt SL)
open Topology Set Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Frame FiniteOrbit
open Pencil (V₀)
open scoped Topology
noncomputable section

lemma axis_eq (u v : Frame.V) (hu : u ≠ 0) (hv : v ≠ 0) :
    Frame.make 0 u = Frame.make 0 v ↔ Projectivization.mk ℂ u hu = Projectivization.mk ℂ v hv := by
  rw [Frame.make_eq_iff _ _ _ _ hu hv,Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a,_,e,_⟩; exact ⟨a,e.symm⟩
  · rintro ⟨a,e⟩
    exact ⟨a,by intro h; simp [h,hu,eq_comm] at e,e.symm,zero_mul _⟩

lemma cont : Continuous (fun x : V₀ => Frame.make 0 x.val) := by
  rw [continuous_iff_continuousAt]
  intro u
  have c (i : Fin 2) : Continuous (fun v : V₀ => v.val i) :=
    (continuous_apply i).comp continuous_subtypeVal
  rcases Frame.nonzero u.property with h|h
  · apply ContinuousAt.congr (f := fun v : V₀ => Frame.x (0,v.val 1 / v.val 0))
    · exact x_open.continuous.continuousAt.comp (continuousAt_const.prodMk
        ((c 1).continuousAt.div (c 0).continuousAt h))
    filter_upwards [(c 0).continuousAt.eventually_ne h] with v hv
    simp [make_x _ _ hv]
  · apply ContinuousAt.congr (f := fun v : V₀ => Frame.y (0,v.val 0 / v.val 1))
    · exact y_open.continuous.continuousAt.comp (continuousAt_const.prodMk
        ((c 0).continuousAt.div (c 1).continuousAt h))
    filter_upwards [(c 1).continuousAt.eventually_ne h] with v hv
    simp [make_y _ _ hv]

variable {G B T J : Type} [TopologicalSpace B] [TopologicalSpace T]
  (O : Orbit G B T) (D : Insert.Corners B T J) (ho : D.o = O.o) (hq : D.q = O.q)
def q (ho : D.o = O.o) (hq : D.q = O.q) (p : Pt) : D.sphere :=
  ⟨O.ρ (Frame.make 0 p.rep),by
    change D.q _ = D.o
    rw [hq,ho,O.zero,Frame.blow_make_zero _ _ p.rep_ne_zero]⟩

lemma mk (x : V₀) : (q O D ho hq (Projectivization.mk ℂ x.val x.property)).val =
    O.ρ (Frame.make 0 x.val) := by
  apply congrArg O.ρ
  exact (axis_eq _ _ (Projectivization.rep_ne_zero _) x.property).mpr (Projectivization.mk_rep _)

lemma quot [T2Space B] :
    IsQuotientMap (fun x : V₀ => q O D ho hq (Projectivization.mk ℂ x.val x.property)) := by
  let f := fun x : V₀ => q O D ho hq (Projectivization.mk ℂ x.val x.property)
  have cf : Continuous f := by
    rw [continuous_induced_rng]
    change Continuous (fun x : V₀ => (q O D ho hq (Projectivization.mk ℂ x.val x.property)).val)
    simp_rw [mk O D ho hq]
    exact O.top.continuous.comp cont
  let S := Metric.sphere (0 : Frame.V) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let i : S → V₀ := fun u => ⟨u.val,by
    have h : ‖u.val‖ = 1 := by simp [S,Metric.mem_sphere]
    exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)⟩
  have ci : Continuous i := continuous_subtypeVal.subtype_mk _
  have sur : Function.Surjective (f ∘ i) := by
    rintro ⟨b,hb⟩
    obtain ⟨z,rfl⟩ := O.top.surjective b
    obtain ⟨w,u,hu,rfl⟩ := Frame.all_make z
    change D.q _ = D.o at hb
    rw [hq,ho,O.zero,Frame.blow_make_zero _ _ hu] at hb
    subst w
    let v : S := ⟨(↑‖u‖ : ℂ)⁻¹ • u,by
      unfold S
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]⟩
    refine ⟨v,Subtype.ext ?_⟩
    change (q O D ho hq (Projectivization.mk ℂ (i v).val (i v).property)).val = O.ρ _
    rw [mk]
    apply congrArg O.ρ
    exact (axis_eq _ _ (i v).property hu).mpr
      ((Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨(↑‖u‖ : ℂ)⁻¹,rfl⟩)
  have qt := (cf.comp ci).isClosedMap.isQuotientMap (cf.comp ci) sur
  refine ⟨⟨?_⟩,Function.Surjective.of_comp sur⟩
  exact TopologicalSpace.ext (funext fun U => propext  ⟨fun h => h.preimage cf,fun h => qt.isOpen_preimage.mp (h.preimage ci)⟩)

open OnePoint
def slope (p : Pt) := Pencil.frac (p.rep 1) (p.rep 0)

lemma slope_mk (v : Frame.V) (hv : v ≠ 0) :
    slope (Projectivization.mk ℂ v hv) = Pencil.frac (v 1) (v 0) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  unfold slope
  rw [← ha]
  change Pencil.frac ((a:ℂ)*v 1) ((a:ℂ)*v 0) = _
  simp [Pencil.frac,a.ne_zero,mul_div_mul_left]

def line : OnePoint ℂ → Pt
  | ∞ => Projectivization.mk ℂ ![0,1] (by simp)
  | (t : ℂ) => Projectivization.mk ℂ ![1,t] (by simp)

lemma slope_line (t : OnePoint ℂ) : slope (line t) = t := by
  cases t <;> simp [line,slope_mk,Pencil.frac]

lemma line_slope (p : Pt) : line (slope p) = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [slope_mk]
    by_cases h : v 0 = 0
    · simp only [Pencil.frac,h,↓reduceIte,line]
      rw [eq_comm,Projectivization.mk_eq_mk_iff']
      exact ⟨v 1,by funext i; fin_cases i <;> simp [h]⟩
    simp only [Pencil.frac,h,↓reduceIte,line]
    rw [eq_comm,Projectivization.mk_eq_mk_iff']
    exact ⟨v 0,by funext i; fin_cases i <;> simp [h,mul_div_cancel₀]⟩

lemma plain {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f : Pt → Y)
    (inj : Function.Injective f)
    (qt : IsQuotientMap (fun x : V₀ => f (Projectivization.mk ℂ x.val x.property))) :
    ∃ ψ : Y ≃ₜ OnePoint ℂ, ∀ p, ψ (f p) = slope p := by
  have sur : Function.Surjective f := fun y => by
    obtain ⟨x,h⟩ := qt.surjective y
    exact ⟨_,h⟩
  let e := (Equiv.ofBijective f ⟨inj,sur⟩).symm.trans
    (⟨slope,line,line_slope,slope_line⟩ : Pt ≃ OnePoint ℂ)
  have val (p : Pt) : e (f p) = slope p := by
    exact congrArg slope ((Equiv.ofBijective f ⟨inj,sur⟩).symm_apply_apply p)
  have ct : Continuous e := by
    rw [qt.continuous_iff]
    simp only [Function.comp_def,val,slope_mk]
    apply continuous_iff_continuousAt.mpr
    intro x
    exact Pencil.frac_cont ((continuous_apply 1).comp continuous_subtypeVal)
      ((continuous_apply 0).comp continuous_subtypeVal) x fun h =>
        (Frame.nonzero x.property).resolve_left (not_not.mpr h)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) ct,val⟩
end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Directions

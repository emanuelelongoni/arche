import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Centre
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Parameter
open Arche.Lessons.Linear SU2CoversSO3
open Arche.Lessons.RiemannSurfaces.Shared
open Arche.Lessons.Invariants.KleinGroup (Pt)
open Poles Canonical Directions Topology Set Pencil MvPolynomial
open scoped Topology
noncomputable section

lemma fractions {f : ℂ → OnePoint ℂ} {a b : ℂ → ℂ}
    (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (nz : b 0 = 0 → a 0 ≠ 0) (eq : ∀ᶠ t in 𝓝 0, f t = frac (a t) (b t)) :
    ∃ c ∈ Charts (OnePoint ℂ), f 0 ∈ c.source ∧ AnalyticAt ℂ (fun t => c (f t)) 0 := by
  by_cases h : b 0 = 0
  · refine ⟨infChart,infChart_mem,by simp [eq.self_of_nhds,frac,h],?_⟩
    apply (hb.div ha (nz h)).congr
    filter_upwards [eq,ha.continuousAt.eventually_ne (nz h)] with t ht hne
    simp only [ht,frac_inv hne,infChart_apply,
      Arche.Lessons.RiemannSurfaces.Shared.flip_flip,finChart_coe,Pi.div_apply]
  refine ⟨finChart,finChart_mem,by simp [eq.self_of_nhds,frac,h],?_⟩
  apply (ha.div hb h).congr
  filter_upwards [eq,hb.continuousAt.eventually_ne h] with t ht hne
  simp [ht,frac,hne]

variable (G : Subgroup Q) [Finite G] {J : Type} (D : Insert.Corners (Base G) (Space G) J)

def Lifted (ψ : D.sphere ≃ₜ OnePoint ℂ) : Prop :=
  ∀ (f : ℂ → D.sphere) (u v : Frame.V), u ≠ 0 →
    (∀ᶠ t : ℂ in 𝓝 0, (f t).val = (orbit G).ρ (Frame.make 0 (u + t • v))) →
    ∃ c ∈ Charts (OnePoint ℂ), ψ (f 0) ∈ c.source ∧ AnalyticAt ℂ (fun t => c (ψ (f t))) 0

lemma lifted (ho : D.o = (orbit G).o) (hq : D.q = (orbit G).q)
    (minus : (-1 : Q) ∈ G) :
    ∃ ψ : D.sphere ≃ₜ OnePoint ℂ, Lifted G D ψ := by
  obtain ⟨ψ,_,_,plain,ratio⟩ := Centre.line G D ho hq minus
  refine ⟨ψ,?_⟩
  intro f u v hu eq
  have ev : ∀ᶠ t in 𝓝 (0:ℂ), ∃ h : u + t • v ≠ 0,
      f t = q (orbit G) D ho hq (Projectivization.mk ℂ (u + t • v) h) := by
    have ct : Continuous (fun t : ℂ => u + t • v) := by fun_prop
    filter_upwards [eq,ct.continuousAt.eventually_ne (show u + (0:ℂ) • v ≠ 0 by simpa)] with t ht hn
    exact ⟨hn,Subtype.ext (ht.trans (Directions.mk _ D ho hq ⟨_,hn⟩).symm)⟩

  by_cases h : 2 ≤ N G
  · obtain ⟨a,b,hab,e⟩ := ratio h
    let P := MatrixGroup.poles G minus h
    apply fractions (f := fun t => ψ (f t)) (eval_analytic (OrbitForms.high P a) u v) (eval_analytic (OrbitForms.high P b) u v)
    · let p := Projectivization.mk ℂ u hu
      have no := Pencil.no_base P a b hab p
      unfold p at no
      rw [Arche.Lessons.Invariants.KleinForms.zero_mk (OrbitForms.high_degree P b) hu,
        ne_eq,Arche.Lessons.Invariants.KleinForms.zero_mk (OrbitForms.high_degree P a) hu] at no
      simpa using no
    filter_upwards [ev] with t ht
    obtain ⟨ht,e'⟩ := ht
    rw [e',e,ratio_mk]
  have pos : 0 < N G := Nat.card_pos
  have he := plain (by omega)
  have an (i : Fin 2) : AnalyticAt ℂ (fun t : ℂ => (u + t • v) i) 0 :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  apply fractions (f := fun t => ψ (f t)) (an 1) (an 0)
  · simp only [zero_smul,add_zero]
    exact fun hh => (Frame.nonzero hu).resolve_left (not_not.mpr hh)
  filter_upwards [ev] with t ht
  obtain ⟨ht,e'⟩ := ht
  rw [e',he,slope_mk]

def axis (u : Q) (t : ℂ) := Frame.changeBasis (Station.rot u) (Frame.x (0,t))

lemma analytic {ψ : D.sphere ≃ₜ OnePoint ℂ} (hψ : Lifted G D ψ)
    (f : ℂ → D.sphere) (cf : ContinuousAt f 0) (u : Q) (n : ℕ) (hn : 0 < n)
    (ev : ∀ᶠ t : ℂ in 𝓝 0, (f (t^n)).val = (orbit G).ρ (axis u t)) :
    ∃ c ∈ Charts (OnePoint ℂ), ψ (f 0) ∈ c.source ∧ AnalyticAt ℂ (fun t => c (ψ (f t))) 0 := by
  have eq : ∀ᶠ t : ℂ in 𝓝 0, (f (t^n)).val =
      (orbit G).ρ (Frame.make 0 (Station.frame u 1 0 + t • Station.frame u 0 1)) := by
    filter_upwards [ev] with t ht
    rw [ht,axis]
    change (orbit G).ρ (Frame.act _ _) = _
    rw [Frame.act_x,Station.frame,Station.frame,← map_smul,← map_add]
    have he : ![(1 : ℂ),0] + t • ![0,1] = ![1,t] := by
      funext i; fin_cases i <;> simp
    rw [he]
  have nz : Station.frame u 1 0 ≠ 0 :=
    (map_ne_zero_iff _ (Station.rot u).injective).mpr (by simp)
  obtain ⟨c,hc,hs,ha⟩ := hψ (fun t => f (t^n)) _ _ nz eq
  rw [zero_pow hn.ne'] at hs
  refine ⟨c,hc,hs,Pencil.descent hn ?_ ha⟩
  exact (c.continuousAt hs).comp (f := ψ ∘ f) (ψ.continuous.continuousAt.comp cf)

lemma regular (ho : D.o = (orbit G).o) (hq : D.q = (orbit G).q)
    (free : ∀ z, (orbit G).ρ z ∈ D.U none → ∀ g, (orbit G).a g z = z → ∀ y, (orbit G).a g y = y)
    (x : D.sphere) (hx : x.val ∈ D.U none) :
    ∃ (u : Q) (f : ℂ → D.sphere), f 0 = x ∧ ContinuousAt f 0 ∧
      (∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn f U) ∧ ∀ t, (f t).val = (orbit G).ρ (axis u t) := by
  obtain ⟨z,hz⟩ := (orbit G).top.surjective x.val
  obtain ⟨w,v,hv,rfl⟩ := Frame.all_make z
  have h0 : D.q x.val = D.o := x.property
  rw [← hz,hq,ho,FiniteOrbit.Orbit.zero,Frame.blow_make_zero _ _ hv] at h0
  subst w
  obtain ⟨u,hu⟩ := AtPoles.direction_exists v hv
  rw [hu] at hz
  let f : ℂ → D.sphere := fun t => ⟨(orbit G).ρ (axis u t),by
    change D.q _ = D.o
    rw [ho,hq,FiniteOrbit.Orbit.zero,axis,Frame.blow_changeBasis_x]⟩
  have ct : Continuous (axis u) := (Frame.changeBasis _).continuous.comp
    (Frame.x_open.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨u,f,Subtype.ext hz,(((orbit G).top.continuous.comp ct).subtype_mk _).continuousAt,?_,fun _ => rfl⟩
  obtain ⟨W,hw,ne⟩ := Neighborhoods.shrink (axis u 0) (orbit G).a
  refine ⟨_,(W.isOpen.preimage ct).mem_nhds hw,?_⟩
  intro a ha b hb he
  obtain ⟨g,hg⟩ := ((orbit G).orbit (axis u a) (axis u b)).mp (congrArg Subtype.val he)
  have fix := ne g _ ha (hg.symm ▸ (show axis u b ∈ W from hb))
  have h : axis u a = axis u b := (free _ (hz.symm ▸ hx) g fix _).symm.trans hg
  exact congrArg Prod.snd (Frame.x_open.injective ((Frame.changeBasis _).injective h))
end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Parameter

import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Parameter
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Axes
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Germ
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.MiddleCurve
open Arche.Lessons.Linear SU2CoversSO3
open Arche.Lessons.RiemannSurfaces.Shared
open Poles Canonical Topology Set Filter
noncomputable section

variable (G : Subgroup Q) [Finite G] (D : Insert.Corners (Base G) (Space G) (Orbs G))

def Biholo (ψ : D.sphere ≃ₜ OnePoint ℂ) (f : ℂ → D.sphere) :=
  ∃ c ∈ Charts (OnePoint ℂ), ψ (f 0) ∈ c.source ∧
    let F := fun t => c (ψ (f t))
    AnalyticAt ℂ F 0 ∧ deriv F 0 ≠ 0 ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g (F 0) ∧
      (∀ᶠ w in 𝓝 0, g (F w) = w) ∧ (∀ᶠ t in 𝓝 (F 0), F (g t) = t)

lemma localIso {ψ : D.sphere ≃ₜ OnePoint ℂ} (hψ : Parameter.Lifted G D ψ)
    (f : ℂ → D.sphere) (cf : ContinuousAt f 0) (inj : ∃ U ∈ 𝓝 (0 : ℂ), InjOn f U)
    (u : Q) (n : ℕ) (hn : 0 < n)
    (ev : ∀ᶠ t : ℂ in 𝓝 0, (f (t^n)).val = (orbit G).ρ (Parameter.axis u t)) :
    Biholo G D ψ f := by
  obtain ⟨c,hc,hs,ha⟩ := Parameter.analytic G D hψ f cf u n hn ev
  refine ⟨c,hc,hs,ha,Germ.inverse _ _ ha ?_⟩
  obtain ⟨U,hu,hi⟩ := inj
  have ct : ContinuousAt (ψ ∘ f) 0 := ψ.continuous.continuousAt.comp cf
  exact ⟨_,inter_mem hu (ct (c.open_source.mem_nhds hs)),
    fun _ hx _ hy eq => hi hx.1 hy.1 (ψ.injective (c.injOn hx.2 hy.2 eq))⟩

def Line : Prop :=
  ∃ ψ : D.sphere ≃ₜ OnePoint ℂ, IsEmbedding (D.paramCentre ψ) ∧
    range (D.paramCentre ψ) = D.central ∧
    (∀ x : D.sphere, x.val ∈ D.U none →
      ∃ (u : Q) (f : ℂ → D.sphere), f 0 = x ∧ Biholo G D ψ f ∧
        ∀ t, (f t).val = (orbit G).ρ (Parameter.axis u t)) ∧
    ∀ j, ∃ f : ℂ → D.sphere, Biholo G D ψ f ∧
      (∀ᶠ t : ℂ in 𝓝 0, (f (t^D.n j)).val = (orbit G).ρ (AtPoles.view G j (0,t))) ∧
      ∀ᶠ t : ℂ in 𝓝 0, ∃ h : (0,t) ∈ D.plane j 0,
        (D.centreHomeo.symm (f t)).val = D.chartMap j 0 ⟨(0,t),h⟩

theorem certificate (minus : (-1 : Q) ∈ G) (ho : D.o = (orbit G).o) (hq : D.q = (orbit G).q)
    (free : ∀ z, (orbit G).ρ z ∈ D.U none → ∀ g, (orbit G).a g z = z → ∀ y, (orbit G).a g y = y)
    (near : ∀ j, ∀ᶠ p in 𝓝 (0 : Atlas.P), ∃ y : D.U (some j),
        y.val = (orbit G).ρ (AtPoles.view G j p) ∧ D.d j y = Cyclic.invariants (D.n j) p) :
    Line G D := by
  obtain ⟨ψ,hψ⟩ := Parameter.lifted G D ho hq minus
  refine ⟨ψ,(D.centre_embedding ψ).1,(D.centre_embedding ψ).2.1,?_,?_⟩
  · intro x hx
    obtain ⟨u,f,e,cf,inj,eq⟩ := Parameter.regular G D ho hq free x hx
    exact ⟨u,f,e,localIso G D hψ f cf inj u 1 one_pos
      (Eventually.of_forall fun t => by rw [pow_one,eq]),eq⟩
  intro j
  obtain ⟨f,cf,inj,eq,he⟩ := Axes.certificate G D j (near j)
  exact ⟨f,localIso G D hψ f cf inj (AtPoles.basis G j) (D.n j)
    (lt_of_lt_of_le (by decide : 0 < 2) (D.hn j)) eq,eq,he⟩
end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.MiddleCurve

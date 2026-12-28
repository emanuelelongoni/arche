import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.AtPoles
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Canonical

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Axes
open Arche.Lessons.Linear SU2CoversSO3
open Atlas Poles Canonical Topology Set Filter
noncomputable section

variable (G : Subgroup Q) [Finite G] (D : Insert.Corners (Base G) (Space G) (Orbs G))
  (j : Orbs G)

/-- In the first chart the middle curve is a = 0 and b is its parameter. -/
theorem certificate
    (near : ∀ᶠ p in 𝓝 (0 : Atlas.P), ∃ y : D.U (some j),
        y.val = (orbit G).ρ (AtPoles.view G j p) ∧ D.d j y = Cyclic.invariants (D.n j) p) :
    ∃ f : ℂ → D.sphere, ContinuousAt f 0 ∧
      (∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn f U) ∧
      (∀ᶠ t : ℂ in 𝓝 0, (f (t^D.n j)).val = (orbit G).ρ (AtPoles.view G j (0,t))) ∧
      (∀ᶠ t : ℂ in 𝓝 0, ∃ h : (0,t) ∈ D.plane j 0,
        (D.centreHomeo.symm (f t)).val = D.chartMap j 0 ⟨(0,t),h⟩) := by
  classical
  have hn := D.hn j
  let U := {t : ℂ | (0,t) ∈ D.plane j 0}
  have op : IsOpen U := (D.open_plane j (by omega : 0 < D.n j)).preimage
    (continuous_const.prodMk continuous_id)
  have hz : (0 : ℂ) ∈ U := by
    refine ⟨⟨0,by omega,_,rfl⟩,?_⟩
    rw [Set.mem_preimage,(Divisors.ends hn).2.2.1]
    exact D.corner j
  let a : U → D.plane j 0 := fun t => ⟨(0,t.val),t.property⟩
  let c : U → D.central := fun t => ⟨D.chartMap j 0 (a t),
    (D.central_iff j _).mpr (by rw [(Divisors.ends hn).1]; exact ⟨t.val,rfl⟩)⟩
  let h : U → D.sphere := D.centreHomeo ∘ c
  have ca : Continuous a :=
    (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  have ch : Continuous h := D.centreHomeo.continuous.comp
    (((D.open_chart j 0).continuous.comp ca).subtype_mk _)
  let f : ℂ → D.sphere := fun t => if ht : t ∈ U then h ⟨t,ht⟩ else h ⟨0,hz⟩
  have eq (t : ℂ) (ht : t ∈ U) : f t = h ⟨t,ht⟩ := dite_eq_left ht
  have cont : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ch.congr fun t => (eq t.val t.property).symm
  refine ⟨f,cont.continuousAt (op.mem_nhds hz),⟨U,op.mem_nhds hz,?_⟩,?_,?_⟩
  · intro s hs t ht e
    rw [eq s hs,eq t ht] at e
    have hc := D.centreHomeo.injective e
    have ha := (D.open_chart j 0).injective (congrArg Subtype.val hc)
    exact congrArg (fun z : D.plane j 0 => z.val.2) ha
  · have c₁ : Tendsto (fun t : ℂ => ((0,t) : Atlas.P)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have c₂ : Tendsto (fun t : ℂ => t^D.n j) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow (by omega : D.n j ≠ 0)] using!
        (continuousAt_id (x := (0 : ℂ))).pow (D.n j) |>.tendsto
    filter_upwards [c₁.eventually near,c₂.eventually (op.eventually_mem hz)] with t ht ht'
    obtain ⟨y,ey,dy⟩ := ht
    rw [eq _ ht',← ey]
    let z : D.localY j := ⟨patch 0 (0,t^D.n j),ht'⟩
    change (D.f (some j) z).val = y.val
    apply congrArg Subtype.val
    apply (D.chart j).injective
    rw [D.df,dy]
    change proj _ (patch 0 (0,t^D.n j)) = _
    rw [(Divisors.ends hn).2.2.1]
    simp [Cyclic.invariants,zero_pow (by omega : D.n j ≠ 0)]
  filter_upwards [op.eventually_mem hz] with t ht
  refine ⟨ht,?_⟩
  rw [eq t ht]
  exact congrArg Subtype.val (D.centreHomeo.symm_apply_apply (c ⟨t,ht⟩))

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Axes

import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Shared
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Degree
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Separate
import Arche.Lessons.RiemannSurfaces.AlgebraicTrace

namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Branches
noncomputable section
open Filter Polynomial
open Arche.Lessons.RiemannSurfaces.Shared Arche.Lessons.RiemannSurfaces.Functions
open Arche.Lessons.RiemannSurfaces.Degree Arche.Lessons.RiemannSurfaces.AlgebraicTrace
open scoped Topology Manifold ContDiff
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

def germHom {s : ℂ} (t : ℂ → X) (ht : Tendsto t (𝓝[≠] s) cofinite) :
    Shared.M X →+* Degree.atPoint s where
  toFun g := g.val.compTendsto t ht
  map_one' := rfl
  map_zero' := rfl
  map_mul' := by rintro ⟨_,g,hg,rfl⟩ ⟨_,h,hh,rfl⟩; rfl
  map_add' := by rintro ⟨_,g,hg,rfl⟩ ⟨_,h,hh,rfl⟩; rfl

variable [IsManifold 𝓘(ℂ) ω X] [T2Space X] [ConnectedSpace X] [CompactSpace X] [Infinite X]

theorem certificate (f : X → OnePoint ℂ) (hf : Holo f) (hn : ¬ ∃ q, ∀ x, f x = q)
    {d : ℕ} (hd : IsDegree f d)
    (hsep : ∀ x y : X, x ≠ y → ∃ g : X → OnePoint ℂ, Holo g ∧ g x ≠ g y)
    (ht : Tendsto (toC ∘ f) cofinite cofinite) :
    letI := (Shared.pull (toC ∘ f) (mero_toC hf) ht).toAlgebra
    (∀ x : Shared.M X, ∃ p : (RatFunc ℂ)[X], p.Monic ∧ p.natDegree = d ∧ aeval x p = 0) →
    FiniteDimensional (RatFunc ℂ) (Shared.M X) ∧ Module.finrank (RatFunc ℂ) (Shared.M X) = d := by
  classical
  let := (Shared.pull (toC ∘ f) (mero_toC hf) ht).toAlgebra
  intro ann
  obtain ⟨s,hs⟩ := ((bad_finite hf hn (h := fun _ => 0) (fun _ => MeromorphicAt.const 0 _)).image
    (toC ∘ f)).exists_notMem
  have reg (x : X) (hx : f x = ↑s) : ram f x = 1 := by
    by_contra h
    exact hs ⟨x,fun k => h k.1,by simp [hx]⟩
  obtain ⟨fi,sum⟩ := hd (↑s)
  have hc : Nat.card ↥(f ⁻¹' {↑s}) = d := by
    rw [← sum, finsum_mem_eq_finite_toFinset_sum _ fi, Nat.card_coe_set_eq,
      Set.ncard_eq_toFinset_card _ fi, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun x hx => (reg x (fi.mem_toFinset.mp hx)).symm
  let : Finite ↥(f ⁻¹' {↑s}) := fi
  let r := (Finite.equivFinOfCardEq hc).symm
  let u : Fin d → X := fun i => (r i).val
  obtain ⟨g,hg,c,inj⟩ := Separate.certificate u (Subtype.val_injective.comp r.injective) hsep
  obtain ⟨σ,h1,h2⟩ := sections hf hn reg
  let t : Fin d → ℂ → X := fun i y => σ (r i) ↑y
  have ts (i) : t i s = u i := (h1 _).1
  have tcont (i) : ContinuousAt (t i) s :=
    (h1 (r i)).2.continuousAt.comp OnePoint.continuous_coe.continuousAt
  have sec (i) : (toC ∘ f) ∘ t i =ᶠ[𝓝[≠] s] id := by
    have hc : Tendsto (fun y : ℂ => (y : OnePoint ℂ)) (𝓝[≠] s) (𝓝 ↑s) :=
      OnePoint.continuous_coe.continuousAt.mono_left nhdsWithin_le_nhds
    filter_upwards [hc.eventually h2] with y hy
    have e : f (t i y) = ↑y := (hy.2 _).mpr ⟨r i,rfl⟩
    simp [e]
  have tc (i) : Tendsto (t i) (𝓝[≠] s) cofinite := by
    have e : Tendsto ((toC ∘ f) ∘ t i) (𝓝[≠] s) cofinite :=
      (tendsto_id.mono_right (nhdsNE_le_cofinite s)).congr' (sec i).symm
    exact (show map (t i) (𝓝[≠] s) ≤ comap (toC ∘ f) cofinite by
      rw [← map_le_iff_le_comap, Filter.map_map]; exact e).trans (comap_cofinite_le _)
  let b : Fin d → Degree.Branch (Shared.M X) s := fun i => {
    germ := germHom (t i) (tc i)
    base := fun q => by
      change Germ.ofFun (Shared.value (toC ∘ f) q ∘ t i) = Germ.ofFun (Degree.value q)
      apply Germ.coe_eq.mpr
      filter_upwards [sec i] with y hy
      exact congrArg (fun z => RatFunc.eval (RingHom.id ℂ) z q) hy }
  have cont (i) : ContinuousAt (g ∘ t i) s :=
    (show ContinuousAt g (t i s) by rw [ts]; exact (c i).continuousAt).comp (tcont i)
  have hinj : Function.Injective (fun i => (g ∘ t i) s) := by
    simpa only [Function.comp_apply, ts] using (show Function.Injective (fun i => g (u i)) from inj)
  obtain ⟨finite,eq,_⟩ := Degree.degree (g := Shared.mk g hg) ann b (fun i => g ∘ t i)
    (fun _ => rfl) cont hinj
  exact ⟨finite,eq⟩

end
end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Branches

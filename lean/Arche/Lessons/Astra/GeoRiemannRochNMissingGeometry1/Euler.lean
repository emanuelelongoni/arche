import Arche.Lessons.GeoRiemannRoch.RiemannRoch
import Arche.Lessons.RiemannSurfaces.RiemannHurwitz
namespace Arche.Lessons.Astra.GeoRiemannRochNMissingGeometry1.Euler
open Filter Topology Module
open scoped Manifold ContDiff
open Arche.Lessons.GeoRiemannRoch.Shared Arche.Lessons.GeoRiemannRoch.Lift
open Arche.Lessons.GeoRiemannRoch.Mero Arche.Lessons.GeoRiemannRoch.Finite
open Arche.Lessons.GeoRiemannRoch.Poles Arche.Lessons.GeoRiemannRoch.RiemannRoch
open Arche.Lessons.RiemannSurfaces Arche.Lessons.RiemannSurfaces.Forms
open Arche.Lessons.RiemannSurfaces.RiemannHurwitzTriangles

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

lemma toSphere : ∃ h : X → OnePoint ℂ, Shared.Holo h ∧ ¬ ∃ q, ∀ x, h x = q := by
  classical
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  obtain ⟨f,hf,m,o⟩ := (principal_parts X).2.2.1 p
  have mer : Functions.Mero f := by
    intro x
    by_cases e : x = p
    · subst x
      exact m
    have hx : (ph x).1.symm (pt x) ∉ ({p} : Finset X) := by
      simpa [ph, pt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using e
    have an : AnalyticAt ℂ (f ∘ (ph x).1.symm) (pt x) := by
      apply DifferentiableOn.analyticAt (s := (ph x).1.target ∩
        (ph x).1.symm ⁻¹' ({p}ᶜ : Set X))
      · exact fun z hz => (hf _ _ hz.1 (by simpa using hz.2)).differentiableWithinAt
      exact inter_mem ((ph x).1.open_target.mem_nhds (pt_mem x))
        (((ph x).1.continuousAt_symm (pt_mem x)) (isOpen_compl_singleton.mem_nhds
          (show (ph x).1.symm (pt x) ∈ ({p}ᶜ : Set X) by simpa using hx)))
    exact an.meromorphicAt
  obtain ⟨h, hol, ⟨y,hy⟩, -, pole, -⟩ := EgSphereTorus.fill mer
  refine ⟨h, hol, ?_⟩
  rintro ⟨q,hq⟩
  exact hy ((hq y).trans ((hq p).symm.trans ((pole p).mpr o)))

/-- The tangent-space and Laurent-coefficient conventions give the same divisor degree. -/
lemma compareDegree (w : Form X) (hw : Canonical.Nonzero w) :
    Canonical.deg w = 2 * (finrank ℂ (Ω X) : ℤ) - 2 := by
  let s := fun e : Chart X => coef w e.1
  have mem (e : Chart X) : e.1 ∈ Shared.Charts X :=
    StructureGroupoid.subset_maximalAtlas _ e.2
  have raw : Raw 1 s := by
    constructor
    · intro e z hz
      have m := (mero_iff w (mem e) (e.1.map_target hz)).mp (hw.1 _)
      rw [e.1.right_inv hz] at m
      exact m
    intro e e' z hz
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((ov_open e e').mem_nhds hz)] with u hu
    obtain ⟨h1,h2⟩ := mem_ov.mp hu
    rw [zpow_one, mul_comm]
    exact coef_change w (mem e) (mem e') h1 h2
  have eq (x : X) : ord (nf s) x = ford w x :=
    meromorphicOrderAt_congr (nf_near raw (pt_mem x))
  have ne : nf s ≠ 0 := by
    obtain ⟨x,hx⟩ := hw.2
    intro h
    apply hx
    rw [← eq, h, ord, meromorphicOrderAt_eq_top_iff]
    simp
  have hm := nf_mem raw
  rw [← ((riemann_roch X).2.1 _ hm ne).1]
  have val (x : X) : (ford w x).untop₀ = dv (nf s) x := by
    rw [← eq, dv_spec hm ne]
    rfl
  unfold Canonical.deg deg Finsupp.sum
  simp_rw [val]
  exact finsum_eq_sum_of_support_subset _ fun x hx => Finsupp.mem_support_iff.mpr hx

theorem certificate (X : Type*) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] :
    ∃ t : Triangulation X, t.χ = 2 - 2 * (finrank ℂ (Ω X) : ℤ) := by
  obtain ⟨f,hf,hn⟩ := toSphere (X := X)
  obtain ⟨⟨t⟩, -, -⟩ := (RiemannHurwitz.riemann_hurwitz.{0,0,_}.2 X).2 f hf hn
  obtain ⟨⟨w,hw⟩,e⟩ := RiemannHurwitz.canonical_euler hf hn t
  refine ⟨t, ?_⟩
  have h := compareDegree w hw
  rw [e w hw] at h
  omega
end Arche.Lessons.Astra.GeoRiemannRochNMissingGeometry1.Euler

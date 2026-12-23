import Arche.Lessons.RiemannSurfaces.RiemannHurwitzInvariance
import Arche.Lessons.RiemannSurfaces.RiemannHurwitzSphere
import Arche.Lessons.RiemannSurfaces.Canonical

/-! The Riemann–Hurwitz formula: `geo.riemann-surfaces.riemann-hurwitz.proof`. -/

namespace Arche.Lessons.RiemannSurfaces.RiemannHurwitz
noncomputable section
open Set Filter Topology
open Shared Arche.Lessons.RiemannSurfaces.Degree Forms Canonical RiemannHurwitzTriangles RiemannHurwitzCount
  RiemannHurwitzInvariance RiemannHurwitzSphere
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false

/-- The surface `X` has the genus `g`: it can be divided into triangles, and `χ = 2 - 2 g` for
each division. -/
def IsGenus (X : Type*) [TopologicalSpace X] (g : ℕ) : Prop :=
  Nonempty (Triangulation X) ∧ ∀ 𝒯 : Triangulation X, 𝒯.χ = 2 - 2 * g

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

lemma ramified_finite {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] {f : X → Y} (hf : Holo f)
    (hn : ¬ ∃ q, ∀ x, f x = q) : {p | ram f p ≠ 1}.Finite := Functions.finite_of_near fun p => by
  filter_upwards [ram_near hf (ram_pos hf hn p).ne'] with x hx
  exact not_not.mpr hx

/-- Step 3: a map of degree `d` to the sphere gives a division into triangles with the Euler number
`2 d - ∑ (e_p - 1)`. -/
lemma from_sphere {h : X → OnePoint ℂ} (hh : Holo h) (hn : ¬ ∃ q, ∀ x, h x = q) {d : ℕ}
    (hd : IsDegree h d) : ∃ 𝒯 : Triangulation X, 𝒯.χ = 2 * d - ∑ᶠ p, ((ram h p : ℤ) - 1) := by
  obtain ⟨𝒯, h2, sub⟩ := prescribed ((ramified_finite hh hn).image h)
  obtain ⟨𝒯', -, -, -, -, e⟩ := formula hh hn hd 𝒯 fun p hp => sub ⟨p, ne_of_gt hp, rfl⟩
  exact ⟨𝒯', by rw [e, h2]; ring⟩

/-- Step 3: the degree of the forms is `-χ`. -/
lemma canonical_euler {h : X → OnePoint ℂ} (hh : Holo h) (hn : ¬ ∃ q, ∀ x, h x = q)
    (𝒯 : Triangulation X) : (∃ w : Form X, Nonzero w) ∧ ∀ w : Form X, Nonzero w → deg w = -𝒯.χ := by
  obtain ⟨-, -, d, -, hd⟩ := stepTwo hh hn
  have k := stepThree hh hd sphere.1
  refine ⟨⟨_, k.1⟩, fun w hw => ?_⟩
  obtain ⟨𝒯', e⟩ := from_sphere hh hn hd
  rw [stepOne hw k.1, k.2.2, sphere.2, invariant 𝒯 𝒯', e]
  ring

/-- `geo.riemann-surfaces.riemann-hurwitz.proof`. For a holomorphic map `f : X → Y` of degree
`d ≥ 1` and a division of `Y` into triangles whose vertices contain the images of the ramified
points, the preimages of the triangles divide `X` into triangles, `d` over each, and
`χ(X) = d χ(Y) - ∑ (e_p - 1)`. The Euler number does not depend on the division, and if `X` has the
genus `g` and a nonconstant meromorphic function, then `X` has nonzero meromorphic forms, and their
degree is `2 g - 2`. -/
theorem riemann_hurwitz :
    (∀ (X Y : Type*) [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
      [CompactSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] (f : X → Y) (d : ℕ), Holo f →
      1 ≤ d → IsDegree f d → ∀ 𝒯 : Triangulation Y, (∀ p, 1 < ram f p → f p ∈ 𝒯.verts) →
        {p | ram f p ≠ 1}.Finite ∧
        ∃ (𝒯' : Triangulation X) (π : 𝒯'.T → 𝒯.T), (∀ t x, f (𝒯'.φ t x) = 𝒯.φ (π t) x) ∧
          (∀ t, Nat.card (π ⁻¹' {t}) = d) ∧
          (∀ t, f ⁻¹' (range (𝒯.φ t)) = ⋃ t' ∈ π ⁻¹' {t}, range (𝒯'.φ t')) ∧
          𝒯'.χ = d * 𝒯.χ - ∑ᶠ p, ((ram f p : ℤ) - 1)) ∧
    ∀ (X : Type*) [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X],
      (∀ 𝒯 𝒯' : Triangulation X, 𝒯.χ = 𝒯'.χ) ∧
      ∀ h : X → OnePoint ℂ, Holo h → (¬ ∃ q, ∀ x, h x = q) →
        Nonempty (Triangulation X) ∧ (∃ w : Form X, Nonzero w) ∧
        ∀ (𝒯 : Triangulation X) (g : ℕ), 𝒯.χ = 2 - 2 * g →
          ∀ w : Form X, Nonzero w → deg w = 2 * g - 2 := by
  constructor
  · intro X Y _ _ _ _ _ _ _ _ _ _ _ _ f d hf _ hd 𝒯 hv
    have hn := not_constant hd
    exact ⟨ramified_finite hf hn, formula hf hn hd 𝒯 hv⟩
  · intro X _ _ _ _ _ _
    refine ⟨invariant, fun h hh hn => ?_⟩
    obtain ⟨-, -, d, -, hd⟩ := stepTwo hh hn
    obtain ⟨𝒯, -⟩ := from_sphere hh hn hd
    refine ⟨⟨𝒯⟩, (canonical_euler hh hn 𝒯).1, fun 𝒯 g hg w hw => ?_⟩
    rw [(canonical_euler hh hn 𝒯).2 w hw, hg]; ring

end
end Arche.Lessons.RiemannSurfaces.RiemannHurwitz

import Arche.Lessons.RiemannSurfaces.HyperellipticOdd
import Arche.Lessons.RiemannSurfaces.HyperellipticCubic

/-! Certificate for `x.geo.riemann-surfaces.hyperelliptic.solution`. -/

namespace Arche.Lessons.RiemannSurfaces.Hyperelliptic
noncomputable section
open Set Polynomial
open Shared Arche.Lessons.RiemannSurfaces.Degree AlgebraicModel AlgebraicKummer RiemannHurwitz
  HyperellipticGenus EgSphereTorus
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false

section
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {x y : X → OnePoint ℂ} {P : ℂ[X]}

/-- The surface is homeomorphic to the curve of a polynomial of odd degree. -/
lemma to_curve (h : Good P) (M : Model (kum 2 P) x y) : ∃ R : ℂ[X], Good R ∧
    R.natDegree = 2 * ((P.natDegree - 1) / 2) + 1 ∧ Nonempty (X ≃ₜ HyperellipticCurve.curve R) := by
  have h1 := h.1
  rcases Nat.even_or_odd' P.natDegree with ⟨k, hk | hk⟩
  · obtain ⟨R, u, v, gR, dR, M'⟩ := HyperellipticOdd.to_odd h hk M
    exact ⟨R, gR, by omega, HyperellipticCurve.homeo gR M' ⟨k - 1, by omega⟩⟩
  · exact ⟨P, h, by omega, HyperellipticCurve.homeo h M ⟨k, hk⟩⟩

lemma genus_homeo {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) {a b : ℕ} (hX : IsGenus X a)
    (hY : IsGenus Y b) : a = b := by
  obtain ⟨⟨𝒯⟩, k⟩ := hX
  have := RiemannHurwitzSphere.transport_χ 𝒯 e
  rw [k, hY.2] at this
  omega

/-- Two such surfaces are homeomorphic exactly if they have the same genus. -/
theorem same {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ConnectedSpace X'] [CompactSpace X']
    [ChartedSpace ℂ X'] [IsManifold 𝓘(ℂ) ω X'] {x' y' : X' → OnePoint ℂ} {P' : ℂ[X]} (h : Good P)
    (M : Model (kum 2 P) x y) (h' : Good P') (M' : Model (kum 2 P') x' y') :
    Nonempty (X ≃ₜ X') ↔ (P.natDegree - 1) / 2 = (P'.natDegree - 1) / 2 := by
  constructor
  · rintro ⟨e⟩
    exact genus_homeo e (genus h M) (genus h' M')
  · intro e
    obtain ⟨R, gR, dR, ⟨f⟩⟩ := to_curve h M
    obtain ⟨R', gR', dR', ⟨f'⟩⟩ := to_curve h' M'
    obtain ⟨g⟩ := HyperellipticCurve.curves gR gR' (by omega)
    exact ⟨(f.trans g).trans f'.symm⟩

end

/-- Certificate for `x.geo.riemann-surfaces.hyperelliptic.solution`. Let `P` have the degree
`m ≥ 1` and `m` different zeros. The equation `y ^ 2 = P(x)` is irreducible and has a compact
Riemann surface; on each such surface `x` has the degree `2`, it is ramified exactly over the zeros
of `P` and, for odd `m`, over `∞`, with one point each; the genus is `(m - 1) / 2` for odd and
`(m - 2) / 2` for even `m`; the surface is homeomorphic to the sphere exactly for `m = 1, 2` and to
a torus exactly for `m = 3, 4`. -/
theorem hyperelliptic (P : ℂ[X]) (m : ℕ) (hm : 1 ≤ m) (dP : P.natDegree = m)
    (zP : {a : ℂ | P.eval a = 0}.ncard = m) :
    Irreducible (X ^ 2 - C P : ℂ[X][X]) ∧
    (∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) ω X)
      (_ : T2Space X) (_ : ConnectedSpace X) (_ : CompactSpace X) (x y : X → OnePoint ℂ),
      Model (Polynomial.X ^ 2 - C P) x y) ∧
    ∀ (X : Type*) [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (x y : X → OnePoint ℂ),
      Model (Polynomial.X ^ 2 - C P) x y →
        (IsDegree x 2 ∧ ∀ q : OnePoint ℂ,
          (((∃ a : ℂ, P.eval a = 0 ∧ q = a) ∨ (q = OnePoint.infty ∧ Odd m)) →
            ∃ p, x ⁻¹' {q} = {p} ∧ ram x p = 2) ∧
          (¬ ((∃ a : ℂ, P.eval a = 0 ∧ q = a) ∨ (q = OnePoint.infty ∧ Odd m)) →
            ∀ p, x p = q → ram x p = 1)) ∧
        (Odd m → IsGenus X ((m - 1) / 2)) ∧ (Even m → IsGenus X ((m - 2) / 2)) ∧
        (Nonempty (X ≃ₜ OnePoint ℂ) ↔ m = 1 ∨ m = 2) ∧
        ∀ L : PeriodPair, Nonempty (X ≃ₜ Tor L.lattice) ↔ m = 3 ∨ m = 4 := by
  have P0 : P ≠ 0 := by rintro rfl; simp at dP; omega
  have h : Good P := ⟨by omega, by
    rw [dP, ← zP, ← ncard_coe_finset]
    congr 1; ext a; simp [P0]⟩
  have irr : Irreducible (X ^ 2 - C P : ℂ[X][X]) := h.irreducible
  refine ⟨irr, exists_model _ irr (by
    rw [show (X ^ 2 - C P : ℂ[X][X]) = kum 2 P from rfl, kum_degree]; norm_num), ?_⟩
  intro X _ _ _ _ _ _ x y M
  obtain ⟨-, hd, one, inf, other⟩ := stepOne h M
  have g := genus h M
  rw [dP] at g inf other
  refine ⟨⟨hd, fun q => ⟨?_, ?_⟩⟩, fun _ => g, fun ev => ?_, ?_, fun L => ?_⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨rfl, od⟩)
    exacts [one a ha, inf od]
  · rintro hq p rfl
    rw [not_or] at hq
    exact other p hq.1 fun hi => Nat.not_odd_iff_even.mp fun od => hq.2 ⟨hi, od⟩
  · obtain ⟨k, hk⟩ := ev
    rwa [show (m - 2) / 2 = (m - 1) / 2 by omega]
  · obtain ⟨u, v, M'⟩ := HyperellipticTorus.sphere
    rw [same h M HyperellipticTorus.good_X M', dP, natDegree_X]
    omega
  · obtain ⟨g', u, v, M'⟩ := HyperellipticCubic.torus L
    rw [same h M g' M', dP, HyperellipticTorus.cubic_degree]
    omega

end
end Arche.Lessons.RiemannSurfaces.Hyperelliptic

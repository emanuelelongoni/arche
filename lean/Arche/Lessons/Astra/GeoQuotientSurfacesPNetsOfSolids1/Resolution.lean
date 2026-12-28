import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.AtPoles
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Orders
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Regular

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Resolution

open Arche.Lessons.Linear SU2CoversSO3 PolesOfRotationGroup
open Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Insert
open Poles Station AtPoles FiniteOrbit ThreeChains Topology Set
open scoped Quaternion
attribute [local instance] PoleCountingEquation.poleAction PoleCountingEquation.orbitEnum

variable (G : Subgroup Q) [Finite G] {B T : Type} [TopologicalSpace B] [TopologicalSpace T]

/-- Arm lengths are recorded including the middle knot. -/
def shape (k : ℕ) : Prop :=
  (N G = 1 → ordered G = [] ∧ k = 1) ∧
  (2 ≤ N G → PoleCountingEquation.Row (N G) (ordered G)) ∧
  (IsCyclic G → k = Nat.card G - 1 ∧ (ordered G = [] ∨ ordered G = [N G,N G])) ∧
  (∀ n, 2 ≤ n → ordered G = [2,2,n] → k = n+2) ∧
  (ordered G = [2,3,3] → k = 6) ∧
  (ordered G = [2,3,4] → k = 7) ∧
  (ordered G = [2,3,5] → k = 8)

lemma diagrams (minus : (-1 : Q) ∈ G) :
    shape G ((∑ j : Orbs G, (depth G j - 1)) + 1) := by
  have count : ((ordered G).map fun i => i - 1).sum = ∑ j : Orbs G, (depth G j - 1) := by
    rw [← Multiset.sum_coe,← Multiset.map_coe,ordered,Multiset.sort_eq,Multiset.map_map]
    rfl
  rw [← count]
  refine ⟨fun h => ⟨trivial_case G h,by simp [trivial_case G h]⟩,
    solve G minus,?_,?_,?_,?_,?_⟩
  · intro cyclic
    let : CommGroup G := IsCyclic.commGroup
    have card : Nat.card G = Nat.card (ConjClasses G) := Nat.card_congr ConjClasses.mkEquiv
    rw [class_card G minus,← count] at card
    have size : Nat.card G = 2 * N G := twice G minus
    refine ⟨by omega,?_⟩
    have pos : 0 < N G := Nat.card_pos
    by_cases h : N G = 1
    · exact Or.inl (trivial_case G h)
    rcases solve G minus (by omega) with eq|⟨n,hn,eq,e⟩|⟨eq,e⟩|⟨eq,e⟩|⟨eq,e⟩
    · exact Or.inr eq
    all_goals rw [eq] at card; simp at card; omega
  · intro n hn h; rw [h]; simp; omega
  all_goals intro h; rw [h]; rfl

variable (O : Orbit G B T) [T2Space B] [LocallyCompactSpace B] [T2Space T]
  (D : Corners B T (Orbs G))


def Surface : Prop :=
  ∃ R : Set D.Regular, T2Space D.X ∧
    (∀ x : D.X, ∃ U u, D.Included R U u ∧ x ∈ range u) ∧
    (∀ U u, D.Included R U u → IsOpen U ∧ IsOpenEmbedding u) ∧
    (∀ U u, D.Included R U u → ∀ V v, D.Included R V v → Change u v)

def Projection : Prop :=
  IsProperMap D.resolve ∧ Function.Surjective D.resolve ∧
  (∀ x y, D.resolve x ≠ D.o → D.resolve x = D.resolve y → x = y) ∧
  ∀ x : D.X, D.resolve x = D.o ↔ x ∈ D.central ∨
    ∃ j m, 0 < m ∧ m < D.n j ∧ x ∈ D.branch j m

def Net : Prop :=
  shape G (Fintype.card D.knots) ∧
  (∀ j k, k+1 < D.n j → Divisors.Line (D.n j) k ∧ ∃ t : OnePoint ℂ → D.localY j,
    (∀ u, (t u).val = Divisors.point (k+1) u) ∧ IsEmbedding (D.inc j ∘ t) ∧
      D.strand j (k+1) = range (D.inc j ∘ t)) ∧
  (∀ j i, i+1 < D.n j → ∀ p : D.plane j i,
    (D.chartMap j i p ∈ D.strand j i ↔ p.val.1 = 0) ∧
    (D.chartMap j i p ∈ D.strand j (i+1) ↔ p.val.2 = 0)) ∧
  (∀ j m l r, 0 < m → m < l → l < r → r ≤ D.n j →
    D.branch j m ∩ D.branch j l ∩ D.branch j r = ∅) ∧
  ∀ j,
    (∃ z : D.localY j, z.val = Atlas.patch 0 (0,0) ∧
      D.central ∩ D.branch j (D.n j - 1) = {D.inc j z}) ∧
    (∀ m, 0 < m → m+1 < D.n j → ∃ z : D.localY j,
      z.val = Atlas.patch (D.n j - (m+1)) (0,0) ∧
      D.branch j (m+1) ∩ D.branch j m = {D.inc j z}) ∧
    (∀ m, m+1 < D.n j → 0 < m → Disjoint D.central (D.branch j m)) ∧
    (∀ m l, 0 < m → m+1 < l → l < D.n j → Disjoint (D.branch j l) (D.branch j m)) ∧
    (∀ j' m l, j ≠ j' → m < D.n j → l < D.n j' → Disjoint (D.branch j m) (D.branch j' l))

omit [T2Space T] in
lemma net (minus : (-1 : Q) ∈ G) (hn : D.n = depth G) : Net G D := by
  refine ⟨?_,D.arm_line,fun j _ hi p => D.crossing_axes j hi p.val p.property,
    fun j _ _ _ => D.no_triple j,D.net⟩
  rw [D.count,hn]
  exact diagrams G minus

/-- Local orders for arbitrary finite monomial supports, including the case
where the divided blow-up has no cyclic corners. -/
def Orders : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : T → ℂ) (c : ι → ℂ) (a b : ι → ℕ),
    Function.Injective (fun i => (a i,b i)) → (∀ i, c i ≠ 0) →
    (∀ x y, expansion c a b (-x,-y) = expansion c a b (x,y)) →
    (∀ i, 2 * half a b i = a i + b i) ∧
    (∀ x t, expansion c (half a b) b (x^2,t) = expansion c a b (x,x*t)) ∧
    (∀ l, (∀ i, a l + b l ≤ a i + b i) → ∀ t,
      IsGreatest {r | DivAt (expansion c (half a b) b) t r} ((a l+b l)/2)) ∧
    (∀ e : Frame.V ≃ₗ[ℂ] Frame.V,
      (∀ x t : ℂ, F (O.σ (blow (Frame.changeBasis e (Frame.x (x^2,t))))) =
        expansion c a b (x,x*t)) →
      ∀ p : Atlas.P, ∀ h : O.ρ (Frame.changeBasis e (Frame.x p)) ∈ D.U none,
        let z := D.glue.inc none ⟨O.ρ (Frame.changeBasis e (Frame.x p)),h⟩
        (z ∈ D.central ↔ p.1 = 0) ∧ F (D.resolve z) = expansion c (half a b) b p) ∧
    ∀ j, (∀ x t : ℂ, F (O.σ (blow (view G j (x^2,t)))) = expansion c a b (x,x*t)) →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ (2*D.n j) →
    (∀ x y, expansion c a b (ζ*x,ζ⁻¹*y) = expansion c a b (x,y)) →
    ∀ m, 0 < m → m < D.n j →
    (∀ p : D.plane j (D.n j - m - 1),
      (D.chartMap j (D.n j - m - 1) p ∈ D.branch j m ↔ p.val.2 = 0) ∧
      F (D.resolve (D.chartMap j (D.n j - m - 1) p)) =
        localLift (D.n j) m c a b p.val.swap) ∧
    (∀ i, 2*D.n j*arm (D.n j) m a b i = m*a i + (2*D.n j-m)*b i) ∧
    (∀ l, (∀ i, m*a l + (2*D.n j-m)*b l ≤ m*a i + (2*D.n j-m)*b i) → ∀ q,
      IsGreatest {r | DivAt (localLift (D.n j) m c a b) q r} (arm (D.n j) m a b l)) ∧
    (∀ d, (∀ i, a i + b i = d) → ∀ l, (∀ i, b l ≤ b i) →
      let e := Polynomial.rootMultiplicity 0
        (∑ i, Polynomial.C (c i) * Polynomial.X ^ b i)
      (arm (D.n j) m a b l : ℚ) = e + m * ((d : ℚ) - 2*e)/(2*D.n j) ∧
      ∀ q, IsGreatest {r | DivAt (localLift (D.n j) m c a b) q r} (arm (D.n j) m a b l))


lemma orders (ho : D.o = O.o) (hq : D.q = O.q)
    (chart : ∀ j (y : D.U (some j)), ∃ p, y.val = O.ρ (view G j p) ∧
        D.d j y = Cyclic.invariants (D.n j) p) : Orders G O D := by
  intro ι _ F c a b inj nz hs
  obtain ⟨_,e,ord⟩ := ThreeChains.middle inj nz hs
  refine ⟨ThreeChains.sign inj nz hs,e,ord,?_,?_⟩
  · intro r hr p h
    let y := Frame.changeBasis r (Frame.x p)
    let z := D.glue.inc none ⟨O.ρ y,h⟩
    have eq : D.resolve z = O.σ (blow y) := by
      change D.q (O.ρ y) = _
      rw [hq,O.eq]
    constructor
    · have h0 : D.resolve z = D.o ↔ p.1 = 0 := by
        change D.q (O.ρ y) = _ ↔ _
        rw [hq,ho,O.zero]
        exact Frame.blow_changeBasis_x r p
      exact ⟨fun hz => h0.mp hz.1,fun hp => D.regular_central (h0.mpr hp) h⟩
    change F (D.resolve z) = _
    rw [eq]
    obtain ⟨s,t⟩ := p
    obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq s (show 0 < 2 by decide)
    exact (hr x t).trans (e x t).symm
  intro j exp ζ hζ hp m hm0 hm
  exact (Orders.certificate O (view G) D j (chart j) hq F exp inj nz hs hζ hp hm0 hm).2.2.2

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Resolution


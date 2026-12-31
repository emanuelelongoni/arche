import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Neighborhoods
set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Orders
open Atlas Cyclic FiniteOrbit Topology Set TopologicalSpace

variable {B Q J G : Type} [TopologicalSpace B] [TopologicalSpace Q] [T2Space B]
variable (O : Orbit G B Q) (view : J → P → L)

open ThreeChains
variable {ι : Type} [Fintype ι] [LocallyCompactSpace B]

lemma pullback (D : Insert.Corners B Q J) (j : J) {m : ℕ} (hm : m < D.n j)
    (F : Q → ℂ) {c : ι → ℂ} {a b : ι → ℕ}
    (inj : Function.Injective fun i => (a i,b i)) (nz : ∀ i, c i ≠ 0)
    (hs : ∀ x y, expansion c a b (-x,-y) = expansion c a b (x,y))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2*D.n j))
    (hp : ∀ x y, expansion c a b (ζ*x,ζ⁻¹*y) = expansion c a b (x,y))
    (base : ∀ y : D.U (some j), ∃ x t : ℂ, D.d j y = invariants (D.n j) (x^2,t) ∧
      F (D.q y.val) = expansion c a b (x,x*t))
    (p : D.plane j (D.n j - m - 1)) :
    F (D.resolve (D.chartMap j (D.n j - m - 1) p)) =
      localLift (D.n j) m c a b p.val.swap := by
  let k := D.n j - m - 1
  let z : D.localY j := ⟨patch k p.val,p.property⟩
  have hn := D.hn j
  have hk : k < D.n j := by unfold k; omega
  obtain ⟨x,t,hx,he⟩ := base (D.f (some j) z)
  have e : proj (D.n j) (patch k p.val) = invariants (D.n j) (x^2,t) :=
    (D.df j z).symm.trans hx
  obtain ⟨mid, eq, _⟩ := middle inj nz hs
  have cyc : ∀ i, half a b i ≡ b i [MOD D.n j] := by
    apply cyclic (by omega) (hζ.pow (by omega) rfl) mid nz
    intro s u
    obtain ⟨r,rfl⟩ := IsAlgClosed.exists_pow_nat_eq s (show 0 < 2 by decide)
    rw [← mul_pow,eq,eq,← hp r (r*u),(pole_chart (by omega) hζ (r,u)).2.2]
  change F (D.q (D.f (some j) z).val) = _
  rw [he,← eq]
  apply Finset.sum_congr rfl
  intro i _
  have hab := Nat.modEq_iff_dvd.mp (cyc i).symm
  have ha := Lift.mono_eq hn hk hab p.val (x^2,t) e
  have h₁ : Cyclic.order (D.n j) k (half a b i) (b i) = arm (D.n j) (m+1) a b i := by
    unfold Cyclic.order arm weight
    rw [show D.n j - k = m+1 by unfold k; omega,show D.n j - (m+1) = k by unfold k; omega]
  have h₂ : Cyclic.order (D.n j) (k+1) (half a b i) (b i) = arm (D.n j) m a b i := by
    unfold Cyclic.order arm weight
    rw [show D.n j - (k+1) = m by unfold k; omega,show D.n j - m = k+1 by unfold k; omega]
  rw [h₁,h₂] at ha
  unfold mono at ha
  rw [mul_assoc,← ha,mul_comm (p.val.1 ^ _),← mul_assoc]
  rfl

omit [T2Space B] [LocallyCompactSpace B] in
lemma base_formula (D : Insert.Corners B Q J) (j : J)
    (chart : ∀ y : D.U (some j), ∃ p, y.val = O.ρ (view j p) ∧
      D.d j y = invariants (D.n j) p)
    (F : Q → ℂ) (c : ι → ℂ) (a b : ι → ℕ) (hq : D.q = O.q)
    (exp : ∀ x t : ℂ, F (O.σ (blow (view j (x^2,t)))) = expansion c a b (x,x*t))
    (y : D.U (some j)) : ∃ x t : ℂ, D.d j y = invariants (D.n j) (x^2,t) ∧
      F (D.q y.val) = expansion c a b (x,x*t) := by
  obtain ⟨⟨w,t⟩,hw,he⟩ := chart y
  obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0 < 2 by decide)
  exact ⟨x,t,he,by rw [hq,hw,O.eq,exp]⟩

/-- The order on the inserted line uses the switched chart (b,a), putting
the equation of that line in the first coordinate. Equality is on the whole
chart, including the crossing points. -/
theorem certificate (D : Insert.Corners B Q J) (j : J)
    (chart : ∀ y : D.U (some j), ∃ p, y.val = O.ρ (view j p) ∧
      D.d j y = invariants (D.n j) p)
    (hq : D.q = O.q) (F : Q → ℂ) {c : ι → ℂ} {a b : ι → ℕ}
    (exp : ∀ x t : ℂ, F (O.σ (blow (view j (x^2,t)))) = expansion c a b (x,x*t))
    (inj : Function.Injective fun i => (a i,b i)) (nz : ∀ i, c i ≠ 0)
    (hs : ∀ x y, expansion c a b (-x,-y) = expansion c a b (x,y))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2*D.n j))
    (hp : ∀ x y, expansion c a b (ζ*x,ζ⁻¹*y) = expansion c a b (x,y))
    {m : ℕ} (hm0 : 0 < m) (hm : m < D.n j) :
    (∀ i, 2 * half a b i = a i + b i) ∧
    (∀ x t, F (O.σ (blow (view j (x^2,t)))) = expansion c (half a b) b (x^2,t)) ∧
    (∀ l, (∀ i, a l + b l ≤ a i + b i) → ∀ t,
      IsGreatest {r | DivAt (expansion c (half a b) b) t r} ((a l+b l)/2)) ∧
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
      ∀ q, IsGreatest {r | DivAt (localLift (D.n j) m c a b) q r} (arm (D.n j) m a b l)) := by
  obtain ⟨_,eq,ord⟩ := middle inj nz hs
  refine ⟨sign inj nz hs,fun x t => (exp x t).trans (eq x t).symm,ord,?_,
    (local_order inj nz hs hm hζ hp).2⟩
  intro p
  refine ⟨?_,pullback D j hm F inj nz hs hζ hp (base_formula O view D j chart F c a b hq exp) p⟩
  have axes := (D.crossing_axes j (i := D.n j - m - 1) (by omega) p.val p.property).2
  rw [show D.n j - m - 1 + 1 = D.n j - m by omega] at axes
  exact axes

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Orders


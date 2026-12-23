import Arche.Lessons.RiemannSurfaces.Sphere

/-!
The function `z` on the sphere is meromorphic and not constant. The closing remarks of the atom
are proved as well.
-/

open Set Filter Metric Function
open scoped Topology Manifold ContDiff

noncomputable section
namespace Arche.Lessons.RiemannSurfaces.FalseConstant
open Shared Functions Degree Iso EgSphereTorus Sphere
set_option linter.unusedSectionVars false

/-- Near `∞` the function `z` is `1 / w`, so it has a simple pole. -/
lemma pole : (∀ w : ℂ, w ≠ 0 → toC (infChart.symm w) = 1 / w) ∧ MeroAt toC inf ∧
    ord toC inf = (-1 : ℤ) := by
  have e (w : ℂ) (hw : w ≠ 0) : toC (infChart.symm w) = 1 / w := by
    rw [infChart_symm, flip_coe hw, toC_coe, one_div]
  have m : MeromorphicAt (fun w => toC (infChart.symm w)) (infChart inf) := by
    rw [infChart_infty]
    refine (MeromorphicAt.id (0 : ℂ)).inv.congr ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [e w hw, one_div]; rfl
  refine ⟨e, (meroAt_iff infChart_mem (by simp)).mpr m, ?_⟩
  rw [ord_eq infChart_mem (by simp), meromorphicOrderAt_eq_int_iff m, infChart_infty]
  refine ⟨fun _ => 1, analyticAt_const, one_ne_zero, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [e w hw]; simp

/-- The function `z` is meromorphic on the sphere, with `∞` as its only pole. -/
lemma coordinate : IsMeromorphic {inf} toC := by
  refine ⟨fun x h => ?_, fun x hx => ?_, fun p hp => ?_⟩
  · exact Set.Infinite.of_accPt h (finite_singleton _)
  · exact zeroPart (F := id) contMDiffAt_id hx
  · rw [mem_singleton_iff.mp hp]
    exact ⟨pole.2.1, by rw [pole.2.2]; exact_mod_cast neg_one_lt_zero⟩

/-- The claim: on a compact Riemann surface every meromorphic function is constant. -/
def Claim : Prop := ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X] (P : Set X) (f : X → ℂ),
  IsMeromorphic P f → ∃ c, ∀ x ∉ P, f x = c

lemma not_claim : ¬ Claim := by
  intro h
  obtain ⟨c, hc⟩ := h (OnePoint ℂ) {inf} toC coordinate
  have h0 := hc ((0 : ℂ) : S) (by simp)
  have h1 := hc ((1 : ℂ) : S) (by simp)
  rw [toC_coe] at h0 h1
  exact zero_ne_one (h0.trans h1.symm)

/-- Every automorphism of the sphere has a fixed point. -/
lemma fixedPoint {F : S → S} (h : IsIso F) : ∃ x, F x = x := by
  obtain ⟨a, b, c, d, hdet, rfl⟩ := iso_mob h
  by_cases hc : c = 0
  · exact ⟨inf, by simp [mob, hc]⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim c (d - a) (-b)) two_pos
  obtain ⟨z, hz⟩ := exists_quadratic_eq_zero hc ⟨s, by rw [← hs]; ring⟩
  have ne : c * z + d ≠ 0 := by
    intro e
    have e1 : a * z + b = 0 := by linear_combination z * e - hz
    exact hdet (by linear_combination a * e - c * e1)
  refine ⟨z, ?_⟩
  simp only [mob, OnePoint.elim_some, ite_eq_right ne]
  congr 1; rw [div_eq_iff ne]; linear_combination -hz

/-- On a torus a function that is not constant has at least two poles, counted with orders. -/
lemma torusPoles (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] {F : Tor Λ → S}
    (hF : Holo F) (hn : ¬ ∃ q, ∀ x, F x = q) :
    2 ≤ ∑ᶠ p ∈ F ⁻¹' {inf}, -(ord (toC ∘ F) p).untop₀ := by
  obtain ⟨-, -, d, hd1, hd⟩ := stepTwo hF hn
  rw [(zerosPoles hF hn hd).2]
  by_contra hlt
  obtain rfl : d = 1 := by omega
  have iF := of_degree_one hF hn hd
  -- a translation without fixed points
  obtain ⟨r, hr, inj⟩ := small Λ
  let t : ℂ := (r / 2 : ℝ)
  have ht : t ∉ Λ := by
    intro ht
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
    have h1 : t ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    have := inj 0 h0 h1 (proj_eq.mpr (by simpa using ht))
    have : (r / 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp this.symm
    linarith
  let T : Tor Λ → Tor Λ := fun x => x + proj Λ t
  have iT : IsIso T := by
    refine ⟨holo_of_plane ?_, (Equiv.addRight (proj Λ t)).bijective⟩
    exact proj_holo.comp ((contDiff_id.add contDiff_const : ContDiff ℂ ω fun z => z + t).contMDiff)
  have iG := IsIso.comp iF (IsIso.comp iT (inverse iF))
  obtain ⟨y, hy⟩ := fixedPoint iG
  obtain ⟨x, rfl⟩ := iF.2.2 y
  have hx : (Equiv.ofBijective F iF.2).symm (F x) = x := (Equiv.ofBijective F iF.2).symm_apply_apply x
  simp only [comp_apply, hx] at hy
  have := iF.2.1 hy
  have h0 : proj Λ t = proj Λ 0 := by
    have : proj Λ t = 0 := by simpa [T] using this
    rw [this]; rfl
  exact ht (by simpa using Λ.neg_mem (proj_eq.mp h0))

/-- A compact surface with a function that has a single simple pole is isomorphic to the sphere. -/
lemma onePole {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [T2Space X] [ConnectedSpace X] [CompactSpace X] {F : X → S} (hF : Holo F)
    (hne : ∃ x, F x ≠ inf) {p : X} (hp : F ⁻¹' {inf} = {p})
    (ho : ord (toC ∘ F) p = (-1 : ℤ)) : IsIso F := by
  have hi : F p = inf := by
    have : p ∈ F ⁻¹' {inf} := hp ▸ rfl
    exact this
  have hn : ¬ ∃ q, ∀ x, F x = q := by
    rintro ⟨q, h⟩
    obtain ⟨x, hx⟩ := hne
    exact hx ((h x).trans ((h p).symm.trans hi))
  obtain ⟨-, -, d, -, hd⟩ := stepTwo hF hn
  have r1 : ram F p = 1 := by
    rw [ord_infty (hF p) hi (ram_pos hF hn p).ne'] at ho
    have : -(ram F p : ℤ) = -1 := by exact_mod_cast ho
    omega
  have := (hd inf).2
  rw [hp, finsum_mem_singleton, r1] at this
  exact of_degree_one hF hn (this ▸ hd)

/-- geo.riemann-surfaces.false-constant.witness. The claim is false, by the function `z` on the
sphere; and the statements under "What is true". -/
theorem refuted :
    ¬ Claim ∧
    (IsMeromorphic {inf} toC ∧ (∀ w : ℂ, w ≠ 0 → toC (infChart.symm w) = 1 / w) ∧
      ord toC inf = (-1 : ℤ)) ∧
    (∀ (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
      [T2Space X] [ConnectedSpace X] [CompactSpace X],
      (∀ h : X → ℂ, Holo h → ∃ c, ∀ x, h x = c) ∧
      ∀ F : X → S, Holo F → (∃ x, F x ≠ inf) → ∀ p, F ⁻¹' {inf} = {p} →
        ord (toC ∘ F) p = (-1 : ℤ) → IsIso F) ∧
    ∀ (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (F : Tor Λ → S), Holo F →
      (¬ ∃ q, ∀ x, F x = q) → 2 ≤ ∑ᶠ p ∈ F ⁻¹' {inf}, -(ord (toC ∘ F) p).untop₀ :=
  ⟨not_claim, ⟨coordinate, pole.1, pole.2.2⟩,
    fun _ _ _ _ _ _ _ => ⟨fun _ => constant, fun _ hF hne _ => onePole hF hne⟩,
    fun Λ _ _ _ => torusPoles Λ⟩

end Arche.Lessons.RiemannSurfaces.FalseConstant

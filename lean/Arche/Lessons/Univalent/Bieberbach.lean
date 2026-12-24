import Arche.Lessons.Univalent.Operations
import Arche.Lessons.Univalent.Area

/-! ana.univalent.bieberbach-two: the second coefficient. -/

open Set Metric Filter Topology Complex
noncomputable section
namespace Arche.Lessons.Univalent.Bieberbach

open Arche.Lessons.Univalent.Defs Arche.Lessons.Univalent.Operations

variable {f g : ℂ → ℂ}

/-- The reciprocal of a member of `S` without a term in `z²`:
`1/g(z) = 1/z - a₃ z + ⋯`. -/
lemma reciprocal (h : S g) (h2 : coeff g 2 = 0) : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ D ∧
    (∀ z ∈ D, z ≠ 0 → 1 / g z - 1/z = φ z) ∧ coeff φ 0 = 0 ∧ coeff φ 1 = - coeff g 3 := by
  obtain ⟨p, dp, ep, p0, cp⟩ := quotient h.diff
  obtain ⟨q, dq, eq, q0, cq⟩ := quotient dp
  obtain ⟨r, dr, er, r0, cr⟩ := quotient dq
  rw [h.one] at p0
  have q00 : q 0 = 0 := by rw [← Defs.coeff_zero q, cq, cp]; exact h2
  have r00 : r 0 = coeff g 3 := by rw [← Defs.coeff_zero r, cr, cq, cp]
  have eg (z) : g z = z * (1 + z^2 * r z) := by
    rw [ep z, eq z, er z, h.zero, p0, q00]; ring
  have un (z) (hz : z ∈ D) : 1 + z^2 * r z ≠ 0 := by
    intro e
    have : g z = 0 := by rw [eg, e, mul_zero]
    have z0 : z = 0 := by_contra fun nz => h.ne_zero hz nz this
    simp [z0] at e
  have dd : DifferentiableOn ℂ (fun z => 1 + z^2 * r z) D :=
    ((differentiableOn_id.pow 2).mul dr).const_add 1
  have dn : DifferentiableOn ℂ (fun z => -(z * r z)) D := (differentiableOn_id.mul dr).neg
  have dφ := dn.fun_div dd un
  refine ⟨_, dφ, fun z hz nz => ?_, by simp [Defs.coeff_zero], ?_⟩
  · have := un z hz
    rw [eg]
    field_simp
    ring
  · rw [Defs.coeff_one]
    have at0 := nhds_D zero_mem
    have H := ((hasDerivAt_id' (0:ℂ)).fun_mul (dr.differentiableAt at0).hasDerivAt).fun_neg.fun_div
      (dd.differentiableAt at0).hasDerivAt (un 0 zero_mem)
    rw [H.deriv]
    simp [r00]

/-- ana.univalent.bieberbach-two.proof. The bound for the second coefficient, and equality
exactly for the rotations of the Koebe function. -/
theorem bieberbachTwo (h : S f) : ‖coeff f 2‖ ≤ 2 ∧
    (‖coeff f 2‖ = 2 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ D, f z = z / (1 - c * z)^2) := by
  obtain ⟨g, hg, sq, -, g2, g3⟩ := root h
  obtain ⟨φ, dφ, eφ, φ0, φ1⟩ := reciprocal hg g2
  have inj : InjOn (fun z => 1 / g z) (D \ {0}) := fun x hx y hy e =>
    hg.inj hx.1 hy.1 (by simpa using e)
  obtain ⟨-, -, b1, ext⟩ := Area.area (g := fun z => 1 / g z) (b := coeff φ) inj
    fun z hz nz => by rw [eφ z hz nz]; exact hasSum dφ hz
  rw [φ1, g3, norm_neg, norm_div, Complex.norm_ofNat] at b1
  refine ⟨by linarith, fun eq => ?_, ?_⟩
  · -- the case of equality
    refine ⟨coeff f 2 / 2, by rw [norm_div, eq]; norm_num, fun w hw => ?_⟩
    have ext := ext (by rw [φ1, g3, norm_neg, norm_div, eq]; norm_num)
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
    have hz : z ∈ D := by
      rw [mem_D, norm_pow] at hw
      exact mem_D.mpr ((pow_lt_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp hw)
    rcases eq_or_ne z 0 with rfl | nz
    · simp [h.zero]
    have E := ext z hz nz
    rw [φ0, φ1, g3] at E
    have gn := hg.ne_zero hz nz
    have den : 1 - coeff f 2 / 2 * z^2 ≠ 0 := by
      intro e
      have : 1 / g z = 0 := by
        rw [E]; field_simp; linear_combination 2 * e
      simp [gn] at this
    have : g z = z / (1 - coeff f 2 / 2 * z^2) := by
      rw [eq_div_iff den]
      field_simp at E ⊢
      linear_combination -E
    rw [← sq z hz, this, div_pow]
  · rintro ⟨c, hc, e⟩
    have : coeff f = coeff (rot c) := coeff_congr e
    rw [this, rot_coeff hc.le, norm_mul, norm_pow, hc]
    simp

end Arche.Lessons.Univalent.Bieberbach

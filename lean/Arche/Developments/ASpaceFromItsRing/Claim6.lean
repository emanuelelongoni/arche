import Arche.Lessons.First.W6Points.Continuous
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ASpaceFromItsRing.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.points.functions.a-space-from-its-ring`, stated in the problem "Which points
do the polynomials see?". `Localization noZero` is the ring `A` of all fractions `p/s` of real polynomials, where `s` has
no zero in the interval, and `Localization.mk p s` is the fraction `p/s`. The compactness of the interval enters through
the certificate of the atom `ring.points.continuous`.
-/

open Set Polynomial

/-- The polynomials without a zero in the interval of all `t` with `0 ≤ t ≤ 1`. -/
def noZero : Submonoid ℝ[X] where
  carrier := {s | ∀ t ∈ Icc (0 : ℝ) 1, s.eval t ≠ 0}
  one_mem' := fun t _ => by simp
  mul_mem' := fun {p q} hp hq t ht => by
    rw [eval_mul]
    exact mul_ne_zero (hp t ht) (hq t ht)

/-- The value of a fraction at a point of the interval. -/
noncomputable def value (x : Icc (0 : ℝ) 1) : Localization noZero →+* ℝ :=
  IsLocalization.lift (M := noZero) (g := evalRingHom (x : ℝ)) fun s => isUnit_iff_ne_zero.2 (s.2 x x.2)

theorem value_mk (x : Icc (0 : ℝ) 1) (p : ℝ[X]) (s : noZero) :
    value x (Localization.mk p s) = p.eval (x : ℝ) / (s : ℝ[X]).eval (x : ℝ) := by
  rw [Localization.mk_eq_mk', value, IsLocalization.lift_mk'_spec, coe_evalRingHom]
  exact (mul_div_cancel₀ _ (s.2 x x.2)).symm

/-- The functions in a proper ideal of `A` have a common zero in the interval. -/
theorem common_zero (M : Ideal (Localization noZero)) (hM : M ≠ ⊤) :
    ∃ x : Icc (0 : ℝ) 1, ∀ z ∈ M, value x z = 0 := by
  classical
  by_contra no
  push Not at no
  -- the numerators of the fractions in `M`
  let J : Ideal ℝ[X] := M.comap (algebraMap ℝ[X] (Localization noZero))
  have num (x : Icc (0 : ℝ) 1) : ∃ p ∈ J, p.eval (x : ℝ) ≠ 0 := by
    obtain ⟨z, hz, ne⟩ := no x
    induction z using Localization.induction_on with
    | H y =>
      obtain ⟨p, s⟩ := y
      refine ⟨p, ?_, fun h => ne (by rw [value_mk, h, zero_div])⟩
      have e : algebraMap ℝ[X] (Localization noZero) p =
          algebraMap ℝ[X] (Localization noZero) s * Localization.mk p s := by
        rw [Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
      change algebraMap ℝ[X] (Localization noZero) p ∈ M
      rw [e]
      exact M.mul_mem_left _ hz
  let F (p : ℝ[X]) : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t => p.eval (t : ℝ), p.continuous.comp continuous_subtypeVal⟩
  obtain ⟨s, sub, none, -⟩ := Arche.Lessons.First.W6Points.Continuous.step1 (F '' J) fun x => by
    obtain ⟨p, hp, ne⟩ := num x
    exact ⟨F p, ⟨p, hp, rfl⟩, ne⟩
  choose! q hq using fun f (hf : f ∈ s) => sub hf
  have hJ : ∑ f ∈ s, q f ^ 2 ∈ J := J.sum_mem fun f hf => J.pow_mem_of_mem (hq f hf).1 2 two_pos
  have pos : ∑ f ∈ s, q f ^ 2 ∈ noZero := by
    intro t ht
    obtain ⟨f, hf, ne⟩ := none ⟨t, ht⟩
    have ne' : (q f).eval t ≠ 0 := by
      rw [← (hq f hf).2] at ne
      exact ne
    rw [eval_finsetSum]
    refine (Finset.sum_pos' (fun g _ => ?_) ⟨f, hf, ?_⟩).ne'
    · rw [eval_pow]; positivity
    · rw [eval_pow]; positivity
  exact hM (Ideal.eq_top_of_isUnit_mem M hJ (IsLocalization.map_units _ (⟨_, pos⟩ : noZero)))

theorem value_onto (x : Icc (0 : ℝ) 1) : Function.Surjective (value x) := fun r =>
  ⟨Localization.mk (C r) 1, by rw [value_mk]; simp⟩

/-- The claim `m6`. In the last part `v x` is the value of a fraction at `x`. Each maximal ideal of `A` belongs to
exactly one point `x` of the interval, and each point gives a maximal ideal. -/
theorem certificate :
    ((∀ t ∈ Icc (0 : ℝ) 1, (X - 2 : ℝ[X]).eval t ≠ 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, (X ^ 2 + 1 : ℝ[X]).eval t ≠ 0) ∧
      ¬ IsUnit (X - 2 : ℝ[X]) ∧ ¬ IsUnit (X ^ 2 + 1 : ℝ[X])) ∧
    (∃ P : Ideal ℝ[X], (∀ p, p ∈ P ↔ p.eval 2 = 0) ∧ P.IsMaximal ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ¬ ∀ p, p ∈ P ↔ p.eval x = 0) ∧
    (∃ P : Ideal ℝ[X], (∀ p, p ∈ P ↔ aeval Complex.I p = 0) ∧ P.IsMaximal ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ¬ ∀ p, p ∈ P ↔ p.eval x = 0) ∧
    ∃ v : Icc (0 : ℝ) 1 → Localization noZero →+* ℝ,
      (∀ x p s, v x (Localization.mk p s) = p.eval (x : ℝ) / (s : ℝ[X]).eval (x : ℝ)) ∧
      (∀ M : Ideal (Localization noZero), M.IsMaximal → ∃! x, ∀ z, z ∈ M ↔ v x z = 0) ∧
      ∀ x, ∃ M : Ideal (Localization noZero), M.IsMaximal ∧ ∀ z, z ∈ M ↔ v x z = 0 := by
  have e2 (t : ℝ) : (X - 2 : ℝ[X]).eval t = t - 2 := by simp
  have ei (t : ℝ) : (X ^ 2 + 1 : ℝ[X]).eval t = t ^ 2 + 1 := by simp
  have n2 : ∀ t ∈ Icc (0 : ℝ) 1, (X - 2 : ℝ[X]).eval t ≠ 0 := fun t ht => by
    rw [e2]
    linarith [ht.2]
  have ni : ∀ t ∈ Icc (0 : ℝ) 1, (X ^ 2 + 1 : ℝ[X]).eval t ≠ 0 := fun t _ => by
    rw [ei]
    positivity
  have i0 : aeval Complex.I (X ^ 2 + 1 : ℝ[X]) = 0 := by simp
  refine ⟨⟨n2, ni, fun h => ?_, fun h => ?_⟩, ⟨RingHom.ker (evalRingHom (2 : ℝ)), fun _ => Iff.rfl, ?_, ?_⟩,
    ⟨RingHom.ker (aeval Complex.I : ℝ[X] →ₐ[ℝ] ℂ).toRingHom, fun _ => Iff.rfl, ?_, ?_⟩,
    value, value_mk, fun M hM => ?_, fun x => ?_⟩
  · have := h.map (evalRingHom (2 : ℝ))
    rw [coe_evalRingHom, e2, sub_self] at this
    exact not_isUnit_zero this
  · have := h.map (aeval Complex.I : ℝ[X] →ₐ[ℝ] ℂ)
    rw [i0] at this
    exact not_isUnit_zero this
  · exact RingHom.ker_isMaximal_of_surjective _ fun r => ⟨C r, by simp⟩
  · exact fun x hx h => n2 x hx ((h _).1 (by rw [RingHom.mem_ker, coe_evalRingHom, e2, sub_self]))
  · refine RingHom.ker_isMaximal_of_surjective _ fun z => ⟨C z.re + C z.im * X, ?_⟩
    change aeval Complex.I (C z.re + C z.im * X) = z
    simp [Complex.re_add_im]
  · exact fun x hx h => ni x hx ((h _).1 i0)
  · obtain ⟨x, hx⟩ := common_zero M hM.ne_top
    have eq : M = RingHom.ker (value x) := hM.eq_of_le (RingHom.ker_ne_top _) hx
    refine ⟨x, fun z => by rw [eq]; exact Iff.rfl, fun y hy => ?_⟩
    have mem : Localization.mk (X - C (x : ℝ)) 1 ∈ M := by
      rw [eq, RingHom.mem_ker, value_mk]
      simp
    have := (hy _).1 mem
    rw [value_mk] at this
    exact Subtype.ext (sub_eq_zero.1 (by simpa using this))
  · exact ⟨RingHom.ker (value x), RingHom.ker_isMaximal_of_surjective _ (value_onto x), fun _ => Iff.rfl⟩

end Arche.Developments.ASpaceFromItsRing.Claim6

import Arche.Developments.SquareRoots.Claim6
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Sets.Opens

set_option autoImplicit false

namespace Arche.Developments.NearEachPoint.Claim2

open TopologicalSpace

/-!
Certificate for the claim `m2` of `dev.top.sheaves.sheaf.near-each-point`, stated in the section
"A property that looks harmless".
-/

/-- In the disc around `c` that ends at `0`, the quotient `w / c` has a positive real part. -/
theorem re_div_pos {c w : ℂ} (h : ‖w - c‖ < ‖c‖) : 0 < (w / c).re := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact absurd h (by simp)
  have h1 : ‖w / c - 1‖ < 1 := by
    rw [show w / c - 1 = (w - c) / c by field_simp, norm_div, div_lt_one (norm_pos_iff.2 hc)]
    exact h
  have h2 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)).1
  simp only [Complex.sub_re, Complex.one_re] at h2
  linarith

/-- A continuous function without zeros has the form `e^g` near each point. -/
theorem exists_local_log {U : Opens ℂ} {f : U → ℂ} (hf : Continuous f) (h0 : ∀ z, f z ≠ 0)
    (a : ℂ) (ha : a ∈ U) : ∃ (V : Opens ℂ) (_ : a ∈ V) (h : V ≤ U) (g : V → ℂ), Continuous g ∧
      ∀ z : V, f ⟨z.1, h z.2⟩ = Complex.exp (g z) := by
  let c := f ⟨a, ha⟩
  have hc : c ≠ 0 := h0 _
  have ho : IsOpen {x : U | ‖f x - c‖ < ‖c‖} :=
    isOpen_lt (hf.sub continuous_const).norm continuous_const
  have hV : Subtype.val '' {x : U | ‖f x - c‖ < ‖c‖} ⊆ (U : Set ℂ) := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  refine ⟨⟨Subtype.val '' {x : U | ‖f x - c‖ < ‖c‖}, U.2.isOpenMap_subtypeVal _ ho⟩,
    ⟨⟨a, ha⟩, ?_, rfl⟩, hV, fun z => Complex.log (f ⟨z.1, hV z.2⟩ / c) + Complex.log c, ?_, ?_⟩
  · change ‖c - c‖ < ‖c‖
    simpa using hc
  · refine Continuous.add (Continuous.clog ?_ ?_) continuous_const
    · exact (hf.comp (continuous_subtypeVal.subtype_mk _)).div_const c
    · rintro ⟨_, y, hy, rfl⟩
      exact Or.inl (re_div_pos hy)
  · intro z
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero (h0 _) hc), Complex.exp_log hc,
      div_mul_cancel₀ _ hc]

/-- The function `z` on the plane without `0` is not `e^g` with a continuous `g`. Otherwise
`e^{g/2}` would be a continuous choice of square roots on the circle. -/
theorem no_global_log :
    ¬∃ g : {z : ℂ // z ≠ 0} → ℂ, Continuous g ∧ ∀ z, z.1 = Complex.exp (g z) := by
  rintro ⟨g, hg, h⟩
  have hsq : ∀ x : Circle, Complex.exp (g ⟨x, x.coe_ne_zero⟩ / 2) ^ 2 = x := fun x => by
    rw [← Complex.exp_natCast_mul]
    refine Eq.trans ?_ (h ⟨x, x.coe_ne_zero⟩).symm
    congr 1
    push_cast
    ring
  have hn : ∀ x : Circle, ‖Complex.exp (g ⟨x, x.coe_ne_zero⟩ / 2)‖ = 1 := fun x => by
    have := congrArg norm (hsq x)
    rw [norm_pow, Circle.norm_coe] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  refine SquareRoots.Claim6.certificate ⟨fun x => ⟨Complex.exp (g ⟨x, x.coe_ne_zero⟩ / 2),
    mem_sphere_zero_iff_norm.2 (hn x)⟩, ?_, fun x => Circle.ext (hsq x)⟩
  refine Continuous.subtype_mk (Complex.continuous_exp.comp (Continuous.div_const ?_ 2)) _
  exact hg.comp ((Continuous.subtype_mk continuous_subtypeVal fun x : Circle => x.coe_ne_zero))

/-- The claim `m2`. -/
theorem certificate :
    -- continuous without zeros: near each point of the form `e^g` with a continuous `g`
    (∀ (U : Opens ℂ) (f : U → ℂ), Continuous f → (∀ z, f z ≠ 0) → ∀ a ∈ U,
      ∃ (V : Opens ℂ) (_ : a ∈ V) (h : V ≤ U) (g : V → ℂ), Continuous g ∧
        ∀ z : V, f ⟨z.1, h z.2⟩ = Complex.exp (g z)) ∧
    -- conversely `e^g` has no zeros
    (∀ (U : Opens ℂ) (g : U → ℂ) (z : U), Complex.exp (g z) ≠ 0) ∧
    -- `z` on the plane without `0` is not `e^g`
    (¬∃ g : {z : ℂ // z ≠ 0} → ℂ, Continuous g ∧ ∀ z, z.1 = Complex.exp (g z)) ∧
    -- the disc around `c` that ends at `0`: positive real part of `w / c`, and the angle between
    -- `w` and `c` is less than a quarter of a turn
    (∀ c w : ℂ, ‖w - c‖ < ‖c‖ → 0 < (w / c).re ∧ |(w / c).arg| < Real.pi / 2) :=
  ⟨fun _ _ hf h0 => exists_local_log hf h0, fun _ g z => Complex.exp_ne_zero (g z),
    no_global_log, fun _ _ h => ⟨re_div_pos h,
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_div_pos h))⟩⟩

end Arche.Developments.NearEachPoint.Claim2

import Arche.Lessons.Coverings.HomotopyLifting
import Arche.Lessons.Wavelets.ZakFrames

/-! A continuous Zak transform has a zero: `ana.wavelets.zak-zero.proof`. -/

open MeasureTheory Filter Real Set
open scoped Real Topology ComplexConjugate unitInterval

namespace Arche.Lessons.Wavelets.ZakZero

noncomputable section
open Arche.Lessons.Wavelets.Derivative Arche.Lessons.Wavelets.BalianLowBox
open Arche.Lessons.Wavelets.ZakIsometry Arche.Lessons.Wavelets.Zak
open Arche.Lessons.Wavelets.ZakFrames Arche.Lessons.Wavelets.Frames

/-- A continuous function on an interval whose values are integers is constant. -/
lemma integer_const {d : I → ℝ} (c : Continuous d) (h : ∀ x, ∃ n : ℤ, d x = n) (x y : I) :
    d x = d y := by
  choose n hn using h
  have cn : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    exact c.congr hn
  rw [hn, hn, cn.isConst_of_preconnectedSpace x y]

/-- Step 1, the angle: a continuous function without zeros on the square has a continuous angle.
Lift first along the side `ξ = 0`, then in the direction of `ξ`, which is the first coordinate. -/
lemma angle {F : ℝ × ℝ → ℂ} (hF : Continuous F) (h0 : ∀ x ξ : I, F (x, ξ) ≠ 0) :
    ∃ φ : I × I → ℝ, Continuous φ ∧
      ∀ ξ x : I, F (x, ξ) = ‖F (x, ξ)‖ * Complex.exp (2 * π * φ (ξ, x) * Complex.I) := by
  let u : C(I × I, Circle) := ⟨fun p => ⟨F (p.2, p.1) / ‖F (p.2, p.1)‖, by
      have := norm_ne_zero_iff.mpr (h0 p.2 p.1)
      refine mem_sphere_zero_iff_norm.mpr ?_
      rw [norm_div, Complex.norm_real, norm_norm, div_self this]⟩, by
    refine Continuous.subtype_mk (Continuous.div₀ (by fun_prop) (by fun_prop) fun p => ?_) _
    exact_mod_cast norm_ne_zero_iff.mpr (h0 p.2 p.1)⟩
  let γ : C(I, Circle) := ⟨fun x => u (0, x), by fun_prop⟩
  obtain ⟨e, he⟩ : ∃ e, Circle.exp e = γ 0 := ⟨_, Circle.exp_arg (γ 0)⟩
  obtain ⟨g, ⟨pg, _⟩, _⟩ := Coverings.HomotopyLifting.path Circle.isCoveringMap_exp γ e he
  obtain ⟨θ, ⟨pθ, _⟩, _⟩ := Coverings.HomotopyLifting.lift Circle.isCoveringMap_exp u g
    (fun x => congrFun pg x)
  refine ⟨fun p => θ p / (2 * π), by fun_prop, fun ξ x => ?_⟩
  have h := congrArg (Subtype.val) (congrFun pθ (ξ, x))
  have h : Complex.exp (θ (ξ, x) * Complex.I) = F (x, ξ) / ‖F (x, ξ)‖ := by
    rw [← Circle.coe_exp]; exact h
  have p : (‖F (x, ξ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (h0 x ξ)
  have q : (2 * π * ((θ (ξ, x) / (2 * π) : ℝ) : ℂ) * Complex.I) = θ (ξ, x) * Complex.I := by
    have := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp
  rw [q, h]; field_simp

lemma exp_int {a b : ℝ} (h : Complex.exp (2 * π * a * Complex.I) = Complex.exp (2 * π * b * Complex.I)) :
    ∃ n : ℤ, a - b = n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨n, ?_⟩
  have p := Complex.two_pi_I_ne_zero
  have : (2 * π * Complex.I) * ((a:ℂ) - b - n) = 0 := by linear_combination hn
  have := (mul_eq_zero.mp this).resolve_left p
  have : (a:ℂ) - b = n := by linear_combination this
  exact_mod_cast this

/-- Step 1, part (a). -/
theorem zero {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (h1 : ∀ x ξ : ℝ, F (x + 1, ξ) = Complex.exp (2 * π * Complex.I * ξ) * F (x, ξ))
    (h2 : ∀ x ξ : ℝ, F (x, ξ + 1) = F (x, ξ)) : ∃ p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, F p = 0 := by
  by_contra hn
  have h0 (x ξ : I) : F (x, ξ) ≠ 0 := fun h => hn ⟨(x, ξ), ⟨x.2, ξ.2⟩, h⟩
  obtain ⟨φ, cφ, hφ⟩ := angle hF h0
  have nz (x ξ : I) : (‖F (x, ξ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (h0 x ξ)
  -- opposite sides `ξ = 0` and `ξ = 1`
  have a (x : I) : ∃ n : ℤ, φ (1, x) - φ (0, x) = n := by
    apply exp_int
    have e : F (x, (1:I)) = F (x, (0:I)) := by simpa using h2 x 0
    have e1 := hφ 1 x
    rw [e, hφ 0 x] at e1
    have z := nz x 0
    rw [← hφ 0 x] at e1
    exact (mul_left_cancel₀ z ((hφ 0 x).symm.trans e1)).symm
  -- opposite sides `x = 0` and `x = 1`
  have b (ξ : I) : ∃ n : ℤ, φ (ξ, 1) - φ (ξ, 0) - ξ = n := by
    have e : F ((1:I), ξ) = Complex.exp (2 * π * Complex.I * (ξ:ℝ)) * F ((0:I), ξ) := by
      simpa using h1 0 ξ
    have ne : ‖F ((1:I), ξ)‖ = ‖F ((0:I), ξ)‖ := by
      have u : ‖Complex.exp (2 * π * Complex.I * (ξ:ℝ))‖ = 1 := by
        rw [show (2 * π * Complex.I * (ξ:ℝ) : ℂ) = ((2 * π * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [e, norm_mul, u, one_mul]
    have e1 := hφ ξ 1
    rw [ne] at e1
    have e2 := e1.symm.trans (e.trans (congrArg _ (hφ ξ 0)))
    have e3 : Complex.exp (2 * π * φ (ξ, 1) * Complex.I) =
        Complex.exp (2 * π * ((φ (ξ, 0) + ξ : ℝ) : ℂ) * Complex.I) := by
      apply mul_left_cancel₀ (nz 0 ξ)
      rw [e2, mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    obtain ⟨n, hn⟩ := exp_int e3
    exact ⟨n, by rw [← hn]; ring⟩
  have A := integer_const (d := fun x => φ (1, x) - φ (0, x)) (by fun_prop) a 0 1
  have B := integer_const (d := fun ξ => φ (ξ, 1) - φ (ξ, 0) - ξ) (by fun_prop) b 0 1
  simp only [Icc.coe_zero, Icc.coe_one] at A B
  linarith

/-- A neighbourhood of a point of the square meets the square in a set of positive measure. -/
lemma ae_open {U : Set (ℝ × ℝ)} (hU : IsOpen U) {p : ℝ × ℝ} (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    (pU : p ∈ U) : ¬ ∀ᵐ r ∂Q, r ∉ U := by
  intro h
  have c : p ∈ closure (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one]; exact hp
  have ne : (U ∩ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1).Nonempty := mem_closure_iff.mp c U hU pU
  have o : IsOpen (U ∩ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := hU.inter (isOpen_Ioo.prod isOpen_Ioo)
  have pos := o.measure_pos volume ne
  have z : Q U = 0 := by simpa using measure_eq_zero_iff_ae_notMem.mpr h
  rw [Q, Measure.restrict_apply hU.measurableSet] at z
  exact pos.ne' (measure_mono_null (inter_subset_inter_right _
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) z)

/-- If the continuous transform has a zero in the square, there is no lower bound. -/
lemma no_frame {g : ℝ → ℂ} {C : ℝ} (d : Decay g C) (hg : MemLp g 2 volume) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (z : zak g p = 0) (A B : ℝ) :
    ¬ IsFrame ℂ (vec hg) A B := by
  intro h
  have o : IsOpen {r | ‖zak g r‖^2 < A} := isOpen_lt ((zak_cont d).norm.pow 2) continuous_const
  refine ae_open o hp (show ‖zak g p‖^2 < A by rw [z]; simpa using h.pos) ?_
  have e : zak g =ᵐ[Q] ext hg := ae_restrict_of_ae (zak_ae d hg)
  filter_upwards [e, ext_Q hg, bounds_of hg h] with r h1 h2 h3 h4
  have h4 : ‖zak g r‖^2 < A := h4
  rw [h1, h2] at h4
  exact absurd h3.1 (not_le.mpr h4)

/-- The two rules hold everywhere by continuity. -/
lemma rules {g : ℝ → ℂ} {C : ℝ} (d : Decay g C) (hg : MemLp g 2 volume) (p : ℝ × ℝ) :
    zak g (p.1 + 1, p.2) = Complex.exp (2 * π * Complex.I * p.2) * zak g p ∧
    zak g (p.1, p.2 + 1) = zak g p := by
  have c := zak_cont d
  have ae := zak_ae d hg
  have mv (v : ℝ × ℝ) : ∀ᵐ r : ℝ × ℝ, zak g (r + v) = ext hg (r + v) :=
    (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) v).quasiMeasurePreserving.ae ae
  have r1 : (fun p : ℝ × ℝ => zak g (p.1 + 1, p.2)) =
      fun p => Complex.exp (2 * π * Complex.I * p.2) * zak g p := by
    refine (Continuous.ae_eq_iff_eq volume (by fun_prop) (by fun_prop)).mp ?_
    filter_upwards [ae, mv (1, 0), rule1 hg] with r h1 h2 h3
    have h2 : zak g (r.1 + 1, r.2) = ext hg (r.1 + 1, r.2) := by simpa [Prod.add_def] using h2
    rw [h2, h3, h1, w]; simp
  have r2 : (fun p : ℝ × ℝ => zak g (p.1, p.2 + 1)) = zak g := by
    refine (Continuous.ae_eq_iff_eq volume (by fun_prop) (by fun_prop)).mp ?_
    filter_upwards [ae, mv (0, 1), rule2 hg] with r h1 h2 h3
    have h2 : zak g (r.1, r.2 + 1) = ext hg (r.1, r.2 + 1) := by simpa [Prod.add_def] using h2
    rw [h2, h3, h1]
  exact ⟨congrFun r1 p, congrFun r2 p⟩

/-- ana.wavelets.zak-zero.proof. (a) A continuous function with the two rules has a zero in the
square; (b) the shifts of a continuous window that decays are not a frame, for any bounds. -/
theorem zakZero :
    (∀ F : ℝ × ℝ → ℂ, Continuous F →
      (∀ x ξ : ℝ, F (x + 1, ξ) = Complex.exp (2 * π * Complex.I * ξ) * F (x, ξ)) →
      (∀ x ξ : ℝ, F (x, ξ + 1) = F (x, ξ)) → ∃ p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, F p = 0) ∧
    ∀ (g : ℝ → ℂ) (C : ℝ), Continuous g → (∀ x, ‖g x‖ ≤ C * (1 + |x|)^(-2:ℤ)) →
      ∃ hg : MemLp g 2 volume, ∀ A B : ℝ, ¬ IsFrame ℂ (vec hg) A B := by
  refine ⟨fun F => zero, fun g C c d => ⟨Decay.memLp ⟨c, d⟩, fun A B => ?_⟩⟩
  have hg : MemLp g 2 volume := Decay.memLp ⟨c, d⟩
  obtain ⟨p, hp, z⟩ := zero (zak_cont ⟨c, d⟩) (fun x ξ => (rules ⟨c, d⟩ hg (x, ξ)).1)
    fun x ξ => (rules ⟨c, d⟩ hg (x, ξ)).2
  exact no_frame ⟨c, d⟩ hg hp z A B

end
end Arche.Lessons.Wavelets.ZakZero

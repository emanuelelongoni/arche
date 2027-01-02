import Arche.Lessons.Next.N10Roads.SharedB
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

/-! Certificate for `geo.roads.closing.proof`. -/

open Real MeasureTheory Set Filter Topology
noncomputable section
namespace Arche.Lessons.Next.N10Roads.Closing
open SharedB

variable {ϱ : ℝ → ℝ}

/-! ### Step 1 -/

theorem speed (c : Continuous ϱ) (pos : ∀ t, 0 < ϱ t) (θ : ℝ) : ‖deriv (road ϱ) θ‖ = ϱ θ := by
  rw [(hasDerivAt_road c θ).deriv, norm_smul, norm_T, mul_one, norm_eq_abs, abs_of_pos (pos θ)]

theorem direction_road (c : Continuous ϱ) (pos : ∀ t, 0 < ϱ t) (θ : ℝ) :
    direction (road ϱ) θ = T θ := by
  rw [direction, speed c pos, (hasDerivAt_road c θ).deriv, smul_smul,
    inv_mul_cancel₀ (pos θ).ne', one_smul]

theorem curvature_road (c : Continuous ϱ) (pos : ∀ t, 0 < ϱ t) (θ : ℝ) :
    curvature (road ϱ) θ = 1 / ϱ θ := by
  rw [curvature_eq (direction_road c pos) (hasDerivAt_id θ), speed c pos]

theorem length_road (c : Continuous ϱ) (pos : ∀ t, 0 < ϱ t) (a b : ℝ) :
    length (road ϱ) a b = ∫ t in a..b, ϱ t := by
  simp only [length, speed c pos]

/-! ### Step 2 -/

/-- `γ(θ + 2π) - γ(θ)` does not depend on `θ`. -/
theorem shift (c : Continuous ϱ) (per : Function.Periodic ϱ (2 * π)) (θ : ℝ) :
    road ϱ (θ + 2 * π) - road ϱ θ = road ϱ (2 * π) := by
  have d (x : ℝ) : HasDerivAt (fun x => road ϱ (x + 2 * π) - road ϱ x) 0 x := by
    refine (((hasDerivAt_road c (x + 2 * π)).comp_add_const x (2 * π)).sub
      (hasDerivAt_road c x)).congr_deriv ?_
    rw [per x, T_two_pi, sub_self]
  have := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) θ 0
  simpa [road_zero] using this

theorem periodic_iff (c : Continuous ϱ) (per : Function.Periodic ϱ (2 * π)) :
    Function.Periodic (road ϱ) (2 * π) ↔
      (∫ t in (0 : ℝ)..2 * π, ϱ t * cos t) = 0 ∧ (∫ t in (0 : ℝ)..2 * π, ϱ t * sin t) = 0 := by
  rw [← (road_re_im c _).1, ← (road_re_im c _).2]
  constructor
  · intro h
    have : road ϱ (2 * π) = 0 := by rw [← shift c per 0, h 0, sub_self]
    simp [this]
  · rintro ⟨h₁, h₂⟩ θ
    rw [← sub_eq_zero, shift c per]
    exact Complex.ext h₁ h₂

/-! ### Step 3 -/

/-- The height above the tangent at `θ₀` has the derivative `ϱ(θ) sin(θ - θ₀)`. -/
theorem height_deriv (c : Continuous ϱ) (θ₀ θ : ℝ) :
    HasDerivAt (fun x => dot (road ϱ x - road ϱ θ₀) (N θ₀)) (ϱ θ * sin (θ - θ₀)) θ := by
  refine (hasDerivAt_dot ((hasDerivAt_road c θ).sub_const _) (hasDerivAt_const θ (N θ₀))).congr_deriv
    ?_
  simp only [dot, T, N, Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.zero_re,
    Complex.zero_im, sin_sub]
  ring

theorem height_pos (c : Continuous ϱ) (pos : ∀ t, 0 < ϱ t)
    (cl : Function.Periodic (road ϱ) (2 * π)) {θ₀ θ : ℝ} (h₁ : θ₀ < θ) (h₂ : θ < θ₀ + 2 * π) :
    0 < dot (road ϱ θ - road ϱ θ₀) (N θ₀) := by
  let h : ℝ → ℝ := fun x => dot (road ϱ x - road ϱ θ₀) (N θ₀)
  have d (x : ℝ) : HasDerivAt h (ϱ x * sin (x - θ₀)) x := height_deriv c θ₀ x
  have ch : Continuous h := continuous_iff_continuousAt.2 fun x => (d x).continuousAt
  have hπ := pi_pos
  have up : StrictMonoOn h (Icc θ₀ (θ₀ + π)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ch.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(d x).deriv]
    exact mul_pos (pos x) (sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2]))
  have down : StrictAntiOn h (Icc (θ₀ + π) (θ₀ + 2 * π)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ch.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(d x).deriv, ← sin_sub_two_pi]
    exact mul_neg_of_pos_of_neg (pos x)
      (sin_neg_of_neg_of_neg_pi_lt (by linarith [hx.2]) (by linarith [hx.1]))
  have e₀ : h θ₀ = 0 := by simp [h, dot]
  have e₁ : h (θ₀ + 2 * π) = 0 := by simp [h, dot, cl θ₀]
  change 0 < h θ
  rcases le_total θ (θ₀ + π) with le | le
  · rw [← e₀]
    exact up ⟨le_rfl, by linarith⟩ ⟨h₁.le, le⟩ h₁
  · rw [← e₁]
    exact down ⟨le, h₂.le⟩ ⟨by linarith, le_rfl⟩ h₂

/-- The road lies on the left of its tangent at `θ₀` and meets it only at `γ(θ₀)`. -/
theorem left (c : Continuous ϱ) (pos : ∀ t, 0 < ϱ t)
    (cl : Function.Periodic (road ϱ) (2 * π)) (θ₀ θ : ℝ) :
    0 ≤ dot (road ϱ θ - road ϱ θ₀) (N θ₀) ∧
      (dot (road ϱ θ - road ϱ θ₀) (N θ₀) = 0 ↔ ∃ k : ℤ, θ = θ₀ + k * (2 * π)) := by
  obtain ⟨y, hy, k, e⟩ : ∃ y ∈ Ico θ₀ (θ₀ + 2 * π), ∃ k : ℤ, θ = y + k * (2 * π) :=
    ⟨toIcoMod two_pi_pos θ₀ θ, toIcoMod_mem_Ico _ _ _, toIcoDiv two_pi_pos θ₀ θ, by
      have := toIcoMod_add_toIcoDiv_zsmul two_pi_pos θ₀ θ
      rw [zsmul_eq_mul] at this
      exact this.symm⟩
  have er : road ϱ θ = road ϱ y := by rw [e]; exact cl.int_mul k y
  rcases hy.1.eq_or_lt with h | h
  · subst h
    exact ⟨by simp [er, dot], by simpa [er, dot] using ⟨k, e⟩⟩
  · have p := height_pos c pos cl h hy.2
    rw [← er] at p
    refine ⟨p.le, fun z => absurd z p.ne', ?_⟩
    rintro ⟨j, rfl⟩
    rw [cl.int_mul j θ₀] at p
    simp [dot] at p

theorem injective (c : Continuous ϱ) (pos : ∀ t, 0 < ϱ t)
    (cl : Function.Periodic (road ϱ) (2 * π)) (a : ℝ) : InjOn (road ϱ) (Ico a (a + 2 * π)) := by
  have key {x y : ℝ} (hx : x ∈ Ico a (a + 2 * π)) (hy : y ∈ Ico a (a + 2 * π)) (lt : x < y) :
      road ϱ x ≠ road ϱ y := fun e => by
    have p := height_pos c pos cl lt (by linarith [hx.1, hy.2])
    simp [← e, dot] at p
  intro x hx y hy e
  rcases lt_trichotomy x y with h | h | h
  · exact absurd e (key hx hy h)
  · exact h
  · exact absurd e.symm (key hy hx h)

/-! ### Step 4 -/

/-- A continuous angle of a differentiable direction is differentiable. -/
theorem angle_differentiable {u : ℝ → ℂ} {φ : ℝ → ℝ} (hu : Differentiable ℝ u)
    (cφ : Continuous φ) (h : ∀ t, u t = T (φ t)) : Differentiable ℝ φ := by
  intro t
  let g : ℝ → ℝ := fun x => dot (u x) (N (φ t))
  have dg : DifferentiableAt ℝ g t :=
    (hasDerivAt_dot (hu t).hasDerivAt (hasDerivAt_const t (N (φ t)))).differentiableAt
  have eg (x : ℝ) : g x = sin (φ x - φ t) := by
    simp only [g, h, dot, T, N, sin_sub]
    ring
  have near : ∀ᶠ x in 𝓝 t, φ x = φ t + arcsin (g x) := by
    have : ∀ᶠ x in 𝓝 t, φ x ∈ Ioo (φ t - π / 2) (φ t + π / 2) :=
      cφ.continuousAt.eventually (Ioo_mem_nhds (by linarith [pi_pos]) (by linarith [pi_pos]))
    filter_upwards [this] with x hx
    rw [eg, arcsin_sin (by linarith [hx.1]) (by linarith [hx.2])]
    ring
  have g0 : g t = 0 := by rw [eg, sub_self, sin_zero]
  have da : DifferentiableAt ℝ (fun x => φ t + arcsin (g x)) t :=
    (DifferentiableAt.comp t (differentiableAt_arcsin.2 (by rw [g0]; norm_num)) dg).const_add _
  exact da.congr_of_eventuallyEq near

/-- The converse. Let `c` be a closed regular curve with a continuously differentiable direction,
with the angle `φ` of the direction, with positive curvature and the total turn `2π`. Then the angle
can be taken as the parameter: it is a bijection `φ` with a differentiable inverse `ψ`, the radius of
curvature is a continuous positive function `ϱ` of the angle with the period `2π`, and `c ∘ ψ` is
the road of `ϱ` up to a shift. -/
theorem converse {c : ℝ → ℂ} {φ : ℝ → ℝ} {L : ℝ} (hc : ContDiff ℝ 1 c)
    (reg : ∀ t, deriv c t ≠ 0) (hd : ContDiff ℝ 1 (direction c)) (cl : Function.Periodic c L)
    (cφ : Continuous φ) (hφ : ∀ t, direction c t = T (φ t)) (turn : φ L - φ 0 = 2 * π)
    (κ : ∀ t, 0 < curvature c t) :
    ∃ (ψ ϱ : ℝ → ℝ) (z : ℂ), Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧
      StrictMono ψ ∧ Differentiable ℝ ψ ∧
      Continuous ϱ ∧ Function.Periodic ϱ (2 * π) ∧ (∀ θ, 0 < ϱ θ) ∧
      (∀ θ, ϱ θ = 1 / curvature c (ψ θ)) ∧ ∀ θ, c (ψ θ) = z + road ϱ θ := by
  have dφ := angle_differentiable (hd.differentiable one_ne_zero) cφ hφ
  have cv : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have vpos (t : ℝ) : 0 < ‖deriv c t‖ := norm_pos_iff.2 (reg t)
  -- the derivative of the angle by the arc length is the curvature
  have κe (t : ℝ) : curvature c t = deriv φ t / ‖deriv c t‖ := curvature_eq hφ (dφ t).hasDerivAt
  have ωe (t : ℝ) : deriv φ t = curvature c t * ‖deriv c t‖ := by
    rw [κe, div_mul_cancel₀ _ (vpos t).ne']
  have ωpos (t : ℝ) : 0 < deriv φ t := by rw [ωe]; exact mul_pos (κ t) (vpos t)
  have cu : Continuous (deriv (direction c)) := hd.continuous_deriv le_rfl
  have cκ : Continuous (curvature c) := by
    have cd := hd.continuous
    unfold curvature
    exact (continuous_dot cu (continuous_const.mul cd)).div cv.norm fun t => (vpos t).ne'
  have mono : StrictMono φ := strictMono_of_deriv_pos ωpos
  -- one round adds `2π` to the angle
  have dper : Function.Periodic (direction c) L := by
    have : Function.Periodic (deriv c) L := by
      intro t
      rw [← deriv_comp_add_const, show (fun x => c (x + L)) = c from funext cl]
    intro t
    simp only [direction, this t]
  have round (t : ℝ) : φ (t + L) = φ t + 2 * π := by
    have kper : ∀ t, deriv φ (t + L) = deriv φ t := by
      have dp : Function.Periodic (deriv c) L := by
        intro t
        rw [← deriv_comp_add_const, show (fun x => c (x + L)) = c from funext cl]
      have ddp : Function.Periodic (deriv (direction c)) L := by
        intro t
        rw [← deriv_comp_add_const, show (fun x => direction c (x + L)) = direction c from
          funext dper]
      intro t
      rw [ωe, ωe]
      simp only [curvature, dp t, ddp t, dper t]
    have d (x : ℝ) : HasDerivAt (fun x => φ (x + L) - φ x) 0 x := by
      refine (((dφ (x + L)).hasDerivAt.comp_add_const x L).sub (dφ x).hasDerivAt).congr_deriv ?_
      rw [kper, sub_self]
    have := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) t 0
    simp only [zero_add, turn] at this
    linarith
  have roundN (n : ℕ) : φ (n * L) = φ 0 + n * (2 * π) ∧ φ (-(n * L)) = φ 0 - n * (2 * π) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₁ := round (n * L)
      have h₂ := round (-((n + 1) * L))
      rw [show -((n + 1) * L) + L = -(n * L) by ring] at h₂
      push_cast
      rw [show ((n : ℝ) + 1) * L = n * L + L by ring] at *
      constructor <;> linarith [ih.1, ih.2]
  have surj : Function.Surjective φ := by
    intro y
    obtain ⟨n, hn⟩ := exists_nat_ge (|y - φ 0| / (2 * π))
    rw [div_le_iff₀ two_pi_pos] at hn
    obtain ⟨h₁, h₂⟩ := abs_le.1 hn
    have := intermediate_value_univ (-(n * L)) (n * L) cφ
    exact this ⟨by linarith [(roundN n).2], by linarith [(roundN n).1]⟩
  let e : ℝ ≃o ℝ := mono.orderIsoOfSurjective φ surj
  have eφ (t : ℝ) : e t = φ t := rfl
  let ψ : ℝ → ℝ := e.symm
  have li : Function.LeftInverse ψ φ := fun t => e.symm_apply_apply t
  have ri : Function.RightInverse ψ φ := fun θ => e.apply_symm_apply θ
  have cψ : Continuous ψ := e.symm.continuous
  have dψ (θ : ℝ) : HasDerivAt ψ (deriv φ (ψ θ))⁻¹ θ :=
    HasDerivAt.of_local_left_inverse cψ.continuousAt (dφ (ψ θ)).hasDerivAt (ωpos _).ne'
      (Eventually.of_forall ri)
  let ϱ : ℝ → ℝ := fun θ => 1 / curvature c (ψ θ)
  have cϱ : Continuous ϱ := continuous_const.div (cκ.comp cψ) fun θ => (κ _).ne'
  have ψround (θ : ℝ) : ψ (θ + 2 * π) = ψ θ + L := by
    apply mono.injective
    rw [ri, round, ri]
  refine ⟨ψ, ϱ, c (ψ 0), li, ri, e.symm.strictMono, fun θ => (dψ θ).differentiableAt, cϱ, ?_,
    fun θ => one_div_pos.2 (κ _), fun _ => rfl, fun θ => ?_⟩
  · intro θ
    have dp : Function.Periodic (deriv c) L := by
      intro t
      rw [← deriv_comp_add_const, show (fun x => c (x + L)) = c from funext cl]
    have ddp : Function.Periodic (deriv (direction c)) L := by
      intro t
      rw [← deriv_comp_add_const, show (fun x => direction c (x + L)) = direction c from
        funext dper]
    simp only [ϱ, ψround, curvature, dp _, ddp _, dper _]
  -- `dγ/dθ = (1/κ) T`
  · have d (x : ℝ) : HasDerivAt (fun x => c (ψ x) - road ϱ x) 0 x := by
      refine ((((hc.differentiable one_ne_zero) (ψ x)).hasDerivAt.scomp x (dψ x)).sub
        (hasDerivAt_road cϱ x)).congr_deriv ?_
      have hT : deriv c (ψ x) = ‖deriv c (ψ x)‖ • T x := by
        have := hφ (ψ x)
        rw [ri, direction] at this
        rw [← this, smul_smul, mul_inv_cancel₀ (vpos _).ne', one_smul]
      have e₁ : (deriv φ (ψ x))⁻¹ • deriv c (ψ x) = ϱ x • T x := by
        rw [hT, smul_smul, ωe]
        congr 1
        have := (κ (ψ x)).ne'
        have := (vpos (ψ x)).ne'
        simp only [ϱ]
        field_simp
      rw [e₁, sub_self]
    have := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) θ 0
    simp only [road_zero, sub_zero] at this
    rw [← this]
    ring

/-- `geo.roads.closing.proof`. Let `ϱ > 0` be continuous with the period `2π`. (a) The direction,
the curvature and the length of the road. (b) The road closes if and only if the two integrals are
`0`. (c) Then it lies strictly on the left of each of its tangents, except for the point of contact,
and has no crossings. The last part is the converse. -/
theorem closing :
    (∀ ϱ : ℝ → ℝ, Continuous ϱ → (∀ t, 0 < ϱ t) → Function.Periodic ϱ (2 * π) →
      ((∀ θ, HasDerivAt (road ϱ) (ϱ θ • T θ) θ ∧ direction (road ϱ) θ = T θ ∧
          curvature (road ϱ) θ = 1 / ϱ θ) ∧
        length (road ϱ) 0 (2 * π) = ∫ t in (0 : ℝ)..2 * π, ϱ t) ∧
      (Function.Periodic (road ϱ) (2 * π) ↔
        (∫ t in (0 : ℝ)..2 * π, ϱ t * cos t) = 0 ∧ (∫ t in (0 : ℝ)..2 * π, ϱ t * sin t) = 0) ∧
      (Function.Periodic (road ϱ) (2 * π) →
        (∀ θ₀ θ, θ₀ < θ → θ < θ₀ + 2 * π → 0 < dot (road ϱ θ - road ϱ θ₀) (N θ₀)) ∧
        (∀ a, InjOn (road ϱ) (Ico a (a + 2 * π))) ∧
        ∀ θ₀ θ, 0 ≤ dot (road ϱ θ - road ϱ θ₀) (N θ₀) ∧
          (dot (road ϱ θ - road ϱ θ₀) (N θ₀) = 0 ↔ ∃ k : ℤ, θ = θ₀ + k * (2 * π)))) ∧
    (∀ (c : ℝ → ℂ) (φ : ℝ → ℝ) (L : ℝ), 0 < L → ContDiff ℝ 1 c → (∀ t, deriv c t ≠ 0) →
      ContDiff ℝ 1 (direction c) → Function.Periodic c L → Continuous φ →
      (∀ t, direction c t = T (φ t)) → φ L - φ 0 = 2 * π → (∀ t, 0 < curvature c t) →
      ∃ (ψ ϱ : ℝ → ℝ) (z : ℂ), Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧
        StrictMono ψ ∧ Differentiable ℝ ψ ∧
        Continuous ϱ ∧ Function.Periodic ϱ (2 * π) ∧ (∀ θ, 0 < ϱ θ) ∧
        (∀ θ, ϱ θ = 1 / curvature c (ψ θ)) ∧ ∀ θ, c (ψ θ) = z + road ϱ θ) :=
  ⟨fun _ c pos per => ⟨⟨fun θ => ⟨hasDerivAt_road c θ, direction_road c pos θ,
      curvature_road c pos θ⟩, length_road c pos _ _⟩, periodic_iff c per,
      fun cl => ⟨fun _ _ => height_pos c pos cl, injective c pos cl, left c pos cl⟩⟩,
    fun _ _ _ _ hc reg hd cl cφ hφ turn κ => converse hc reg hd cl cφ hφ turn κ⟩

end Arche.Lessons.Next.N10Roads.Closing

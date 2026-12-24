import Arche.Lessons.SurfaceWords.SectorDisc

/-! top.surfaces.words.proof, Step 1: the half discs of a `Star` form an open disc in `|W|` (`disc`). -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Words
open Arche.Lessons.SurfaceWords.Words.Gluing Arche.Lessons.SurfaceWords.Points
open Arche.Lessons.SurfaceWords.WordGroup Arche.Lessons.SurfaceWords.SectorDisc
open Arche.Lessons.SurfaceWords.SectorDisc.Star
namespace Arche.Lessons.SurfaceWords.StarDisc
noncomputable section

/-- Polar coordinates in the upper half disc. -/
lemma polar {X Y : ℝ} (hY : 0 ≤ Y) (h : X ^ 2 + Y ^ 2 < 1) :
    ∃ ρ ∈ Ico (0 : ℝ) 1, ∃ θ ∈ I, X = ρ * Real.cos (Real.pi * θ) ∧ Y = ρ * Real.sin (Real.pi * θ) := by
  have pp := Real.pi_pos
  let z : ℂ := ⟨X, Y⟩
  have n : ‖z‖ ^ 2 = X ^ 2 + Y ^ 2 := by rw [Complex.sq_norm, Complex.normSq_mk]; ring
  have a0 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr hY
  have e : Real.pi * (Complex.arg z / Real.pi) = Complex.arg z := by field_simp
  refine ⟨‖z‖, ⟨norm_nonneg _, ?_⟩, Complex.arg z / Real.pi,
    ⟨div_nonneg a0 pp.le, (div_le_one pp).mpr (Complex.arg_le_pi z)⟩, ?_, ?_⟩
  · nlinarith [norm_nonneg z]
  · rw [e]; exact (Complex.norm_mul_cos_arg z).symm
  · rw [e]; exact (Complex.norm_mul_sin_arg z).symm

variable {α : Type*} {W : Word α} {k : ℕ} (s : Star W k)
include s

/-- The points of the disc that lie in the open half discs form an open set. -/
lemma open_half (m : ℕ) : IsOpen {p | ∃ ρ ∈ Ico (0 : ℝ) 1, ∃ θ ∈ I, p = s.h m ρ θ} := by
  have n0 : 0 < W.length := by have := s.two; omega
  have n2 : (2 : ℝ) ≤ W.length := by exact_mod_cast s.two
  have r0 := s.r0
  have r1 := s.r1
  let B : Set (ℝ × ℝ) := (Icc (-(W.length / 2 : ℝ)) (W.length / 2) ×ˢ Icc 0 1) ∩ {p | s.r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2}
  have hB : IsCompact B := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have cl : IsClosed ((fun p : ℝ × ℝ => pol W.length (s.u m + p.1) p.2) '' B) :=
    (hB.image ((continuous_pol W.length).comp (g := fun p : ℝ × ℝ => pol W.length p.1 p.2)
      (f := fun p : ℝ × ℝ => (s.u m + p.1, p.2)) (by fun_prop))).isClosed
  convert cl.isOpen_compl using 1
  ext p
  constructor
  · rintro ⟨ρ, hρ, θ, hθ, rfl⟩ ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy⟩, e⟩
    have hρ' : ρ ∈ I := ⟨hρ.1, hρ.2.le⟩
    have y' := s.y_mem hρ' hθ
    obtain ⟨h1, h2⟩ := pol_inj y' hy e.symm
    obtain ⟨c, hc⟩ := (circ_iff n0).mp h2
    have x' := abs_le.mp (s.x_mem m θ hρ')
    simp only at hx hy hxy h1 hc
    have c0 : c = 0 := by
      have a1 : (c : ℝ) * W.length < 1 * W.length := by linarith [hx.1, hx.2]
      have a2 : (-1 : ℝ) * W.length < c * W.length := by linarith [hx.1, hx.2]
      have b1 := lt_of_mul_lt_mul_right a1 (by linarith)
      have b2 := lt_of_mul_lt_mul_right a2 (by linarith)
      have c1 : c < 1 := by exact_mod_cast b1
      have c2 : -1 < c := by exact_mod_cast b2
      omega
    rw [c0, Int.cast_zero, zero_mul, add_zero] at hc
    have hx' : x = s.e m * (s.r * ρ * Real.cos (Real.pi * θ)) := by linarith
    have sq : s.e m ^ 2 = 1 := by rcases s.sign m with h | h <;> rw [h] <;> norm_num
    have : x ^ 2 + y ^ 2 = (s.r * ρ) ^ 2 := by
      rw [hx', ← h1]
      linear_combination (s.r * ρ * Real.cos (Real.pi * θ)) ^ 2 * sq +
        (s.r * ρ) ^ 2 * Real.cos_sq_add_sin_sq (Real.pi * θ)
    have hxy : s.r ^ 2 ≤ x ^ 2 + y ^ 2 := hxy
    rw [this] at hxy
    have := (sq_le_sq₀ r0.le (mul_nonneg r0.le hρ.1)).mp hxy
    nlinarith [hρ.2]
  · intro hp
    obtain ⟨x, y, hy, rfl⟩ := pol_surj n0 p
    -- move `x` near to `u m`
    let c : ℤ := round ((x - s.u m) / W.length)
    let x' : ℝ := x - s.u m - c * W.length
    have hx' : |x'| ≤ W.length / 2 := by
      have h := abs_sub_round ((x - s.u m) / W.length)
      have e : x' = ((x - s.u m) / W.length - c) * W.length := by
        change x - s.u m - c * W.length = _; field_simp
      rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < W.length by linarith)]
      nlinarith
    have e : pol W.length x y = pol W.length (s.u m + x') y := by
      apply Subtype.ext
      rw [pol_val hy, pol_val hy, (circ_iff n0).mpr ⟨c, show x = s.u m + x' + c * W.length by ring⟩]
    have small : x' ^ 2 + y ^ 2 < s.r ^ 2 := by
      by_contra h
      exact hp ⟨(x', y), ⟨⟨abs_le.mp hx', hy⟩, not_lt.mp h⟩, e.symm⟩
    -- polar coordinates
    obtain ⟨X, Y, hY, hX, hY'⟩ : ∃ X Y : ℝ, 0 ≤ Y ∧ x' = s.e m * (s.r * X) ∧ y = s.r * Y := by
      refine ⟨s.e m * x' / s.r, y / s.r, div_nonneg hy.1 r0.le, ?_, by field_simp⟩
      have sq : s.e m ^ 2 = 1 := by rcases s.sign m with h | h <;> rw [h] <;> norm_num
      field_simp
      linear_combination (-x') * sq
    have sq : s.e m ^ 2 = 1 := by rcases s.sign m with h | h <;> rw [h] <;> norm_num
    have small : X ^ 2 + Y ^ 2 < 1 := by
      rw [hX, hY'] at small
      have : s.r ^ 2 * (X ^ 2 + Y ^ 2) < s.r ^ 2 * 1 := by
        calc _ = (s.e m * (s.r * X)) ^ 2 + (s.r * Y) ^ 2 := by linear_combination (-(s.r * X) ^ 2) * sq
          _ < _ := by linarith
      exact lt_of_mul_lt_mul_left this (by positivity)
    obtain ⟨ρ, hρ, θ, hθ, h1, h2⟩ := polar hY small
    refine ⟨ρ, hρ, θ, hθ, ?_⟩
    rw [e, Star.h, hX, hY', h1, h2, mul_assoc, mul_assoc]

/-- top.surfaces.words.proof, Step 1: the half discs form a disc. -/
theorem disc : Flat ((poly W).pt (circ W.length (s.u 0))) := by
  have k0 := s.pos
  let Q := Fin k × I × I
  let a' : Q → Disc := fun q => ⟨a k q.1 q.2.1 q.2.2, by
    rw [mem_closedBall_zero_iff, a, norm_mul, norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg q.2.1.2.1]
    exact q.2.1.2.2⟩
  let b : Q → Surface W := fun q => (poly W).pt (s.h q.1 q.2.1 q.2.2)
  have ca : Continuous a' := by
    refine continuous_prod_of_discrete_left.mpr fun m => ?_
    refine Continuous.subtype_mk ?_ _
    unfold a
    have : Continuous fun q : I × I => (circ k (m + q.2) : ℂ) :=
      continuous_subtypeVal.comp ((continuous_circ k).comp (by fun_prop))
    fun_prop
  have cb : Continuous b := by
    refine continuous_prod_of_discrete_left.mpr fun m => ?_
    refine (continuous_pt W).comp ?_
    exact (continuous_pol W.length).comp (g := fun p : ℝ × ℝ => pol W.length p.1 p.2)
      (f := fun q : I × I => (s.u m + s.e m * (s.r * q.1 * Real.cos (Real.pi * q.2)),
        s.r * q.1 * Real.sin (Real.pi * q.2))) (by fun_prop)
  have na (q : Q) : ‖(a' q : ℂ)‖ = q.2.1 := by
    change ‖a k q.1 q.2.1 q.2.2‖ = _
    rw [a, norm_mul, norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg q.2.1.2.1]
  have sa : Function.Surjective a' := by
    intro z
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
    obtain ⟨x, hx, e⟩ : ∃ x ∈ Icc (0 : ℝ) k, (z : ℂ) = ‖(z : ℂ)‖ * circ k x := by
      by_cases h : (z : ℂ) = 0
      · exact ⟨0, by simp, by simp [h]⟩
      · have h' : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
        obtain ⟨x, hx, e⟩ := circ_surj k0 (z := (z : ℂ) / ‖(z : ℂ)‖) (by
          rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)])
        exact ⟨x, hx, by rw [e]; field_simp⟩
    obtain ⟨m, hm, t, ht, e'⟩ : ∃ m < k, ∃ t ∈ I, x = m + t := by
      rcases hx.2.eq_or_lt with h | h
      · refine ⟨k - 1, by omega, 1, by simp, ?_⟩
        rw [h, Nat.cast_sub k0]; simp
      · exact ⟨⌊x⌋₊, (Nat.floor_lt hx.1).mpr h, x - ⌊x⌋₊,
          ⟨by linarith [Nat.floor_le hx.1], by linarith [Nat.lt_floor_add_one x]⟩, by ring⟩
    refine ⟨(⟨m, hm⟩, ⟨_, norm_nonneg _, hz⟩, ⟨t, ht⟩), Subtype.ext ?_⟩
    change ((‖(z : ℂ)‖ : ℝ) : ℂ) * (circ k (m + t) : ℂ) = z
    rw [← e', ← e]
  have fib (q q' : Q) : b q = b q' ↔ a' q = a' q' := by
    rw [Subtype.ext_iff]
    constructor
    · intro e
      obtain ⟨m, θ, hθ, h1, h2⟩ := s.saturated q.2.1.2 q.2.2.2 e
      obtain ⟨-, h3⟩ := s.h_inj q'.2.1.2 q'.2.2.2 q.2.1.2 hθ h1
      exact h2.symm.trans h3.symm
    · intro e
      exact s.of_a q.2.1.2 q.2.2.2 q'.2.1.2 q'.2.2.2 q.1.2 q'.1.2 e
  have qa : IsQuotientMap a' := ca.isClosedMap.isQuotientMap ca sa
  let g : Disc → Surface W := fun z => b (sa z).choose
  have ga (q : Q) : g (a' q) = b q := (fib _ _).mpr (sa (a' q)).choose_spec
  have cg : Continuous g := qa.continuous_iff.mpr (by
    rw [show g ∘ a' = b from funext ga]; exact cb)
  have ig : Function.Injective g := by
    intro z z' e
    obtain ⟨q, rfl⟩ := sa z
    obtain ⟨q', rfl⟩ := sa z'
    rw [ga, ga] at e; exact (fib _ _).mp e
  let U : Set (Surface W) := g '' {z | ‖(z : ℂ)‖ < 1}
  have oU : IsOpen U := by
    refine isOpen_coinduced.mpr ?_
    have : Quot.mk (poly W).Rel ⁻¹' U = ⋃ m, {p | ∃ ρ ∈ Ico (0 : ℝ) 1, ∃ θ ∈ I, p = s.h m ρ θ} := by
      ext p
      rw [mem_iUnion]
      constructor
      · rintro ⟨z, hz, e⟩
        obtain ⟨q, rfl⟩ := sa z
        rw [ga] at e
        obtain ⟨m, θ, hθ, h1, -⟩ := s.saturated q.2.1.2 q.2.2.2 e
        exact ⟨m, _, ⟨q.2.1.2.1, (na q) ▸ hz⟩, θ, hθ, h1⟩
      · rintro ⟨m, ρ, hρ, θ, hθ, rfl⟩
        let q : Q := (⟨m % k, Nat.mod_lt _ k0⟩, ⟨ρ, hρ.1, hρ.2.le⟩, ⟨θ, hθ⟩)
        refine ⟨a' q, (na q).trans_lt hρ.2, ?_⟩
        exact (ga q).trans (congrArg (poly W).pt (s.h_mod (Nat.mod_modEq m k) ρ θ))
    rw [this]
    exact isOpen_iUnion fun m => open_half s m
  let q0 : Q := (⟨0, k0⟩, ⟨0, by simp⟩, ⟨0, by simp⟩)
  have c0 : g (a' q0) = (poly W).pt (circ W.length (s.u 0)) := (ga q0).trans (congrArg _ (s.h_mid 0 0))
  rw [← c0]
  exact flat_of cg ig oU (by rw [na]; exact zero_lt_one)

end
end Arche.Lessons.SurfaceWords.StarDisc

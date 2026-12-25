import Arche.Lessons.First.W5Linearise.FalseMixed

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.ana.linearise.symmetric.four-corners`, stated in the exercise
"One sum, seen from two sides". The proof follows its four parts. Mathlib's theorems on the symmetry
of the second derivative are not used.

`Df` is a map that gives the derivative of `f` at each point of `U`, and `B` is the derivative of `Df`
at `a`, so `B h k` is `D²f(a)(h, k)`.
-/

namespace Arche.Developments.FourCorners.Claim3

open Filter Topology Set Arche.Lessons.First.W5Linearise

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The sum over the four corners. -/
def corners (f : V → W) (a h k : V) : W := f (a + h + k) - f (a + h) - f (a + k) + f a

/-- The curve `u(s) = f(a + th + stk) - f(a + stk)`. -/
def u (f : V → W) (a h k : V) (t s : ℝ) : W :=
  f (a + t • h + (s * t) • k) - f (a + (s * t) • k)

/-- Its velocity `u'(s) = Df(a + th + stk) tk - Df(a + stk) tk`. -/
def u' (Df : V → V →L[ℝ] W) (a h k : V) (t s : ℝ) : W :=
  Df (a + t • h + (s * t) • k) (t • k) - Df (a + (s * t) • k) (t • k)

omit [NormedSpace ℝ W] in
/-- Part 1. -/
theorem part1 (f : V → W) (a h k : V) (t : ℝ) :
    u f a h k t 0 = f (a + t • h) - f a ∧
    u f a h k t 1 = f (a + t • h + t • k) - f (a + t • k) ∧
    u f a h k t 1 - u f a h k t 0 = corners f a (t • h) (t • k) := by
  refine ⟨by simp [u], by simp [u], ?_⟩
  simp only [u, corners, zero_mul, zero_smul, add_zero, one_mul]
  abel

variable {U : Set V} {f : V → W} {Df : V → V →L[ℝ] W} {a : V} {B : V →L[ℝ] V →L[ℝ] W}

/-- Part 2 for one `t`: if the four corners lie in a ball in which the remainder of `Df` is at most
`ε ‖x‖`, the velocity is `t² B(h, k)` up to the error of the text. -/
theorem part2 (hf : ∀ x ∈ U, HasFDerivAt f (Df x) x) {ε δ : ℝ} (hε : 0 < ε)
    (H : ∀ x : V, ‖x‖ < δ → a + x ∈ U ∧ ‖Df (a + x) - Df a - B x‖ ≤ ε * ‖x‖) (h k : V) {t : ℝ}
    (ht : |t| * (‖h‖ + ‖k‖) < δ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    a + t • h + (s * t) • k ∈ U ∧ a + (s * t) • k ∈ U ∧
    HasDerivAt (u f a h k t) (u' Df a h k t s) s ∧
    ‖u' Df a h k t s - t ^ 2 • B h k‖ ≤ 2 * ε * t ^ 2 * (‖h‖ + ‖k‖) * ‖k‖ := by
  -- the two steps from `a` have at most the length `|t| (‖h‖ + ‖k‖)`
  have n0 : ‖(s * t) • k‖ ≤ |t| * ‖k‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg t) hs.2) (norm_nonneg k)
  have nq : ‖(s * t) • k‖ ≤ |t| * (‖h‖ + ‖k‖) :=
    n0.trans (mul_le_mul_of_nonneg_left (by simp) (abs_nonneg t))
  have np : ‖t • h + (s * t) • k‖ ≤ |t| * (‖h‖ + ‖k‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul t h, Real.norm_eq_abs, mul_add]
    exact add_le_add le_rfl n0
  obtain ⟨Up, Rp⟩ := H _ (np.trans_lt ht)
  obtain ⟨Uq, Rq⟩ := H _ (nq.trans_lt ht)
  rw [← add_assoc] at Up Rp
  refine ⟨Up, Uq, ?_, ?_⟩
  · have l (b : V) : HasDerivAt (fun s : ℝ => b + (s * t) • k) (t • k) s := by
      simpa using (((hasDerivAt_id s).mul_const t).smul_const k).const_add b
    exact ((hf _ Up).comp_hasDerivAt s (l _)).sub ((hf _ Uq).comp_hasDerivAt s (l _))
  · -- `Df(a) tk` cancels, and `B(th + stk, tk) - B(stk, tk) = t² B(h, k)`
    have split : u' Df a h k t s - t ^ 2 • B h k =
        (Df (a + t • h + (s * t) • k) - Df a - B (t • h + (s * t) • k)) (t • k) -
          (Df (a + (s * t) • k) - Df a - B ((s * t) • k)) (t • k) := by
      have e : t ^ 2 • B h k = B (t • h) (t • k) := by simp [smul_smul, pow_two]
      rw [e, map_add]
      simp only [u', sub_apply, add_apply]
      abel
    have r {R : V →L[ℝ] W} {x : V} (hR : ‖R‖ ≤ ε * ‖x‖) (hx : ‖x‖ ≤ |t| * (‖h‖ + ‖k‖)) :
        ‖R (t • k)‖ ≤ ε * (|t| * (‖h‖ + ‖k‖)) * (|t| * ‖k‖) := by
      refine (R.le_opNorm _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      exact hR.trans (by gcongr)
    rw [split]
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add (r Rp np) (r Rq nq)
      _ = 2 * ε * t ^ 2 * (‖h‖ + ‖k‖) * ‖k‖ := by rw [← sq_abs t]; ring

/-- The claim `m3`. -/
theorem certificate :
    (∀ (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
      [NormedSpace ℝ W] (U : Set V) (f : V → W) (Df : V → V →L[ℝ] W) (a : V)
      (B : V →L[ℝ] V →L[ℝ] W),
      IsOpen U → a ∈ U → (∀ x ∈ U, HasFDerivAt f (Df x) x) → HasFDerivAt Df B a →
      -- the remainder `R(x)` of the introduction
      (∀ ε > 0, ∃ δ > 0, ∀ x : V, ‖x‖ < δ → ‖Df (a + x) - Df a - B x‖ ≤ ε * ‖x‖) ∧
      (∀ h k : V,
        -- part 1
        (∀ t : ℝ, u f a h k t 0 = f (a + t • h) - f a ∧
          u f a h k t 1 = f (a + t • h + t • k) - f (a + t • k) ∧
          u f a h k t 1 - u f a h k t 0 = corners f a (t • h) (t • k)) ∧
        -- part 2, and the bound for the sum over the corners
        (∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, |t| < δ →
          (∀ s ∈ Icc (0 : ℝ) 1, a + t • h + (s * t) • k ∈ U ∧ a + (s * t) • k ∈ U ∧
            HasDerivAt (u f a h k t) (u' Df a h k t s) s ∧
            ‖u' Df a h k t s - t ^ 2 • B h k‖ ≤ 2 * ε * t ^ 2 * (‖h‖ + ‖k‖) * ‖k‖) ∧
          ‖corners f a (t • h) (t • k) - t ^ 2 • B h k‖ ≤
            2 * ε * t ^ 2 * (‖h‖ + ‖k‖) * ‖k‖) ∧
        -- part 3
        Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • corners f a (t • h) (t • k)) (𝓝[≠] 0) (𝓝 (B h k)) ∧
        -- part 4
        (∀ t : ℝ, corners f a (t • h) (t • k) = corners f a (t • k) (t • h)) ∧
        B h k = B k h)) ∧
    -- the function of the claim `m2`: `Df` exists everywhere and is continuous, but is not
    -- differentiable at the origin
    (∀ f : ℝ × ℝ → ℝ, f (0, 0) = 0 →
      (∀ x y, (x, y) ≠ (0, 0) → f (x, y) = x * y * ((x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2))) →
      Differentiable ℝ f ∧ Continuous (fderiv ℝ f) ∧ ¬ DifferentiableAt ℝ (fderiv ℝ f) (0, 0)) := by
  refine ⟨fun V W _ _ _ _ U f Df a B hU ha hf hB => ⟨fun ε hε => ?_, fun h k =>
    ⟨part1 f a h k, fun ε hε => ?_, ?_, fun t => ?_, ?_⟩⟩, fun f h0 h => ?_⟩
  · obtain ⟨δ, hδ, H⟩ := Symmetric.remainder hU ha hB hε
    exact ⟨δ, hδ, fun x hx => (H x hx).2⟩
  · obtain ⟨δ, hδ, H⟩ := Symmetric.remainder hU ha hB hε
    have pos : 0 < ‖h‖ + ‖k‖ + 1 := by positivity
    refine ⟨δ / (‖h‖ + ‖k‖ + 1), by positivity, fun t ht => ?_⟩
    have ht' : |t| * (‖h‖ + ‖k‖) < δ := by
      rw [lt_div_iff₀ pos] at ht
      exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)).trans_lt ht
    have P := fun s (hs : s ∈ Icc (0 : ℝ) 1) => part2 hf hε H h k ht' hs
    refine ⟨P, ?_⟩
    rw [← (part1 f a h k t).2.2]
    exact Symmetric.curve_bound (fun s hs => (P s hs).2.2.1) (fun s hs => (P s hs).2.2.2)
  · exact Symmetric.step2 hU ha hf hB h k
  · exact Symmetric.corners_comm f a _ _
  · exact Symmetric.step3 hU ha hf hB h k
  · have e : f = FalseMixed.f := by
      funext ⟨x, y⟩
      by_cases hz : (x, y) = (0, 0)
      · rw [hz, h0, (FalseMixed.f_axes 0).1]
      · rw [h x y hz, FalseMixed.f_eq]
    rw [e]
    exact ⟨FalseMixed.contDiff_f.differentiable one_ne_zero,
      FalseMixed.contDiff_f.continuous_fderiv one_ne_zero, FalseMixed.not_differentiable⟩

end Arche.Developments.FourCorners.Claim3

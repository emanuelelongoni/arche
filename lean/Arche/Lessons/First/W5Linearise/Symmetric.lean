import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# The second derivative is symmetric

The alternating sum of `f` over the corners of a small parallelogram does not know which side came
first, and in second order it is the second derivative. The derivative is Mathlib's `HasFDerivAt`.
`Df` is any map which is the derivative of `f` at each point of the open set `U`, and `D` is the
derivative of `Df` at the one point `a`. Mathlib's theorems on the symmetry are not used.
-/

open Filter Topology Set

namespace Arche.Lessons.First.W5Linearise.Symmetric

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The alternating sum of the values at the corners `a`, `a + h`, `a + k`, `a + h + k`. -/
def corners (f : V → W) (a h k : V) : W := f (a + h + k) - f (a + h) - f (a + k) + f a

omit [NormedSpace ℝ V] [NormedSpace ℝ W] in
/-- The idea: the alternating sum does not change if `h` and `k` are exchanged. -/
theorem corners_comm (f : V → W) (a h k : V) : corners f a h k = corners f a k h := by
  unfold corners
  rw [add_right_comm a h k]
  abel

/-- The bound for the derivative along a segment (`ana.linearise.growth` (b)) for a curve between
`0` and `1` and the linear map `s ↦ s • c`. -/
theorem curve_bound {u u' : ℝ → W} {c : W} {M : ℝ}
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' s) s)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖u' s - c‖ ≤ M) : ‖u 1 - u 0 - c‖ ≤ M := by
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ)
    (φ := ContinuousLinearMap.toSpanSingleton ℝ c) (C := M)
    (fun s hs => (hu s hs).hasFDerivAt.hasFDerivWithinAt)
    (fun s hs => by
      refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hM s hs)) fun r => ?_
      have e : (ContinuousLinearMap.toSpanSingleton ℝ (u' s) -
          ContinuousLinearMap.toSpanSingleton ℝ c) r = r • (u' s - c) := by
        simp [smul_sub]
      rw [e, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg r))
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa using this

variable {U : Set V} {f : V → W} {Df : V → V →L[ℝ] W} {a : V} {D : V →L[ℝ] V →L[ℝ] W}

/-- The choice of `δ` in Step 1: near `a` the map `Df` follows its derivative, with the remainder
`R(x)` of length at most `ε ‖x‖`. -/
theorem remainder (hU : IsOpen U) (ha : a ∈ U) (hD : HasFDerivAt Df D a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : V, ‖x‖ < δ → a + x ∈ U ∧ ‖Df (a + x) - Df a - D x‖ ≤ ε * ‖x‖ := by
  have h1 : ∀ᶠ x in 𝓝 (0 : V), ‖Df (a + x) - Df a - D x‖ ≤ ε * ‖x‖ :=
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hD).def hε
  have h2 : ∀ᶠ x in 𝓝 (0 : V), a + x ∈ U := by
    have c : ContinuousAt (fun x : V => a + x) 0 := by fun_prop
    exact c.eventually_mem (hU.mem_nhds (by simpa using ha))
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp (h2.and h1)
  exact ⟨δ, hδ, fun x hx => H (by simpa using hx)⟩

/-- Step 1. Move one side along the other. All `t` with `|t| (‖h‖ + ‖k‖) < δ` are allowed, and
then the four corners lie in `U`. -/
theorem step1 (hU : IsOpen U) (ha : a ∈ U) (hf : ∀ x ∈ U, HasFDerivAt f (Df x) x)
    (hD : HasFDerivAt Df D a) (h k : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, |t| * (‖h‖ + ‖k‖) < δ →
      (a + t • h + t • k ∈ U ∧ a + t • h ∈ U ∧ a + t • k ∈ U) ∧
      ‖corners f a (t • h) (t • k) - t ^ 2 • D h k‖ ≤ 2 * ε * t ^ 2 * (‖h‖ + ‖k‖) * ‖k‖ := by
  obtain ⟨δ, hδ, H⟩ := remainder hU ha hD hε
  refine ⟨δ, hδ, fun t ht => ?_⟩
  -- The points `th + stk` and `stk` have a length of at most `|t| (‖h‖ + ‖k‖)`.
  have n1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖s • t • k‖ ≤ |t| * ‖k‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (by positivity) hs.2
  have n2 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖t • h + s • t • k‖ ≤ |t| * (‖h‖ + ‖k‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul t h, Real.norm_eq_abs, mul_add]
    exact add_le_add le_rfl (n1 s hs)
  have n3 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖s • t • k‖ ≤ |t| * (‖h‖ + ‖k‖) :=
    (n1 s hs).trans (mul_le_mul_of_nonneg_left (by simp) (abs_nonneg t))
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [add_assoc] using (H _ ((n2 1 m1).trans_lt ht)).1
  · simpa using (H _ ((n2 0 m0).trans_lt ht)).1
  · simpa using (H _ ((n3 1 m1).trans_lt ht)).1
  -- The curve `u(s) = f(a + th + stk) - f(a + stk)` and its derivative.
  let u : ℝ → W := fun s => f (a + (t • h + s • t • k)) - f (a + s • t • k)
  let u' : ℝ → W := fun s => (Df (a + (t • h + s • t • k)) - Df (a + s • t • k)) (t • k)
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' s) s := by
    intro s hs
    have l1 : HasDerivAt (fun s : ℝ => a + s • t • k) (t • k) s := by
      simpa using ((hasDerivAt_id s).smul_const (t • k)).const_add a
    have l2 : HasDerivAt (fun s : ℝ => a + (t • h + s • t • k)) (t • k) s := by
      simpa using (((hasDerivAt_id s).smul_const (t • k)).const_add (t • h)).const_add a
    exact ((hf _ (H _ ((n2 s hs).trans_lt ht)).1).comp_hasDerivAt s l2).sub
      ((hf _ (H _ ((n3 s hs).trans_lt ht)).1).comp_hasDerivAt s l1)
  -- Its derivative is `t² B(h,k)` up to the two remainders.
  have hM : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖u' s - t ^ 2 • D h k‖ ≤ 2 * ε * t ^ 2 * (‖h‖ + ‖k‖) * ‖k‖ := by
    intro s hs
    set p := t • h + s • t • k with hp
    set q := s • t • k with hq
    have split : u' s - t ^ 2 • D h k =
        ((Df (a + p) - Df a - D p) - (Df (a + q) - Df a - D q)) (t • k) := by
      have e : D p = D (t • h) + D q := by rw [hp, map_add]
      have e' : t ^ 2 • D h k = D (t • h) (t • k) := by
        simp [smul_smul, pow_two]
      rw [e, e']
      change (Df (a + p) - Df (a + q)) (t • k) - _ = _
      simp only [sub_apply, add_apply]
      abel
    have r1 := (H p ((n2 s hs).trans_lt ht)).2.trans (mul_le_mul_of_nonneg_left (n2 s hs) hε.le)
    have r2 := (H q ((n3 s hs).trans_lt ht)).2.trans (mul_le_mul_of_nonneg_left (n3 s hs) hε.le)
    rw [split]
    calc _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ε * (|t| * (‖h‖ + ‖k‖)) + ε * (|t| * (‖h‖ + ‖k‖))) * (|t| * ‖k‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add r1 r2)
      _ = 2 * ε * t ^ 2 * (‖h‖ + ‖k‖) * ‖k‖ := by rw [← sq_abs t]; ring
  have e : corners f a (t • h) (t • k) = u 1 - u 0 := by
    simp only [corners, u, one_smul, zero_smul, add_zero, add_assoc]
    abel
  rw [e]
  exact curve_bound hu hM

/-- Step 2, which is part (b): the second derivative is the limit of the alternating sum divided
by `t²`. -/
theorem step2 (hU : IsOpen U) (ha : a ∈ U) (hf : ∀ x ∈ U, HasFDerivAt f (Df x) x)
    (hD : HasFDerivAt Df D a) (h k : V) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • corners f a (t • h) (t • k)) (𝓝[≠] 0) (𝓝 (D h k)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  -- The bound `2 ε (‖h‖ + ‖k‖) ‖k‖` is as small as one likes.
  set c := 2 * (‖h‖ + ‖k‖) * ‖k‖ with hc
  have c0 : 0 ≤ c := by positivity
  obtain ⟨δ, hδ, H⟩ := step1 hU ha hf hD h k (ε := η / (c + 1)) (by positivity)
  have small : ∀ᶠ t : ℝ in 𝓝 0, |t| * (‖h‖ + ‖k‖) < δ := by
    have : ContinuousAt (fun t : ℝ => |t| * (‖h‖ + ‖k‖)) 0 := by fun_prop
    exact this.eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [small.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht h0
  have ht0 : t ≠ 0 := h0
  have t0 : 0 < t ^ 2 := by positivity
  have e : (t ^ 2)⁻¹ • corners f a (t • h) (t • k) - D h k =
      (t ^ 2)⁻¹ • (corners f a (t • h) (t • k) - t ^ 2 • D h k) := by
    rw [smul_sub, inv_smul_smul₀ t0.ne']
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr t0)]
  calc _ ≤ (t ^ 2)⁻¹ * (2 * (η / (c + 1)) * t ^ 2 * (‖h‖ + ‖k‖) * ‖k‖) :=
        mul_le_mul_of_nonneg_left (H t ht).2 (inv_pos.mpr t0).le
    _ = η * (c / (c + 1)) := by rw [hc]; field_simp
    _ < η := mul_lt_of_lt_one_right hη ((div_lt_one (by positivity)).mpr (by linarith))

/-- Step 3, which is part (a): the quotient does not change if `h` and `k` are exchanged, so
neither does its limit. -/
theorem step3 (hU : IsOpen U) (ha : a ∈ U) (hf : ∀ x ∈ U, HasFDerivAt f (Df x) x)
    (hD : HasFDerivAt Df D a) (h k : V) : D h k = D k h := by
  refine tendsto_nhds_unique (step2 hU ha hf hD h k) ?_
  simpa only [corners_comm f a] using step2 hU ha hf hD k h

/-- Step 4, the computation: the derivative in the direction `v` of the derivative in the
direction `w` is `B(v,w)`. Here `lineDeriv ℝ f x w` is the limit of `(f(x + tw) - f(x)) / t`. -/
theorem iterated (hU : IsOpen U) (ha : a ∈ U) (hf : ∀ x ∈ U, HasFDerivAt f (Df x) x)
    (hD : HasFDerivAt Df D a) (v w : V) :
    HasLineDerivAt ℝ (fun x => lineDeriv ℝ f x w) (D v w) a v := by
  -- Near `a` the inner derivative is `Df(x) w`.
  have near : (fun x => lineDeriv ℝ f x w) =ᶠ[𝓝 a] fun x => Df x w := by
    filter_upwards [hU.mem_nhds ha] with x hx
    exact ((hf x hx).hasLineDerivAt w).lineDeriv
  -- The map `T ↦ T w` is linear and bounded.
  have hT : HasFDerivAt (fun x => Df x w) ((ContinuousLinearMap.apply ℝ W w).comp D) a :=
    (ContinuousLinearMap.apply ℝ W w).hasFDerivAt.comp a hD
  exact (hT.hasLineDerivAt v).congr_of_eventuallyEq near

/-- `ana.linearise.symmetric.proof`, for a map `f` with the derivative `Df` on the open set `U`
and a point `a` where `Df` has the derivative `D`; so `D²f(a)(h,k) = D h k`.
Part (a) is the symmetry, part (b) the limit. Part (c) is stated for `ℝⁿ` below. -/
theorem symmetric (hU : IsOpen U) (ha : a ∈ U) (hf : ∀ x ∈ U, HasFDerivAt f (Df x) x)
    (hD : HasFDerivAt Df D a) :
    (∀ h k, D h k = D k h) ∧
    (∀ h k, Tendsto (fun t : ℝ => (t ^ 2)⁻¹ •
        (f (a + t • h + t • k) - f (a + t • h) - f (a + t • k) + f a)) (𝓝[≠] 0) (𝓝 (D h k))) :=
  ⟨step3 hU ha hf hD, step2 hU ha hf hD⟩

/-- `ana.linearise.symmetric.proof`, part (c). The space `V` is `ℝⁿ` with any norm: it is given
by a linear isomorphism with `Fin n → ℝ`, and `e i` is the vector that corresponds to the `i`-th
standard basis vector. Both second partial derivatives exist, and they are equal. -/
theorem partials {n : ℕ} (φ : (Fin n → ℝ) ≃ₗ[ℝ] V) (hU : IsOpen U) (ha : a ∈ U)
    (hf : ∀ x ∈ U, HasFDerivAt f (Df x) x) (hD : HasFDerivAt Df D a) (i j : Fin n) :
    let e : Fin n → V := fun i => φ (Pi.single i 1)
    let d : Fin n → (V → W) → V → W := fun i g x => lineDeriv ℝ g x (e i)
    LineDifferentiableAt ℝ (d j f) a (e i) ∧ d i (d j f) a = D (e i) (e j) ∧
      d i (d j f) a = d j (d i f) a := by
  intro e d
  have h1 := iterated hU ha hf hD (e i) (e j)
  have h2 := iterated hU ha hf hD (e j) (e i)
  exact ⟨h1.lineDifferentiableAt, h1.lineDeriv,
    h1.lineDeriv.trans ((step3 hU ha hf hD _ _).trans h2.lineDeriv.symm)⟩

/-- `ana.linearise.symmetric.proof`, all parts in the words of the atom: `f` is differentiable at
every point of the open set `U`, and `Df = fderiv ℝ f` is differentiable at `a ∈ U`. In (c) the
space is `ℝⁿ` with the Euclidean norm. -/
theorem all_parts (hU : IsOpen U) (ha : a ∈ U)
    (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (hD : DifferentiableAt ℝ (fderiv ℝ f) a) :
    (∀ h k, fderiv ℝ (fderiv ℝ f) a h k = fderiv ℝ (fderiv ℝ f) a k h) ∧
    (∀ h k, Tendsto (fun t : ℝ => (t ^ 2)⁻¹ •
        (f (a + t • h + t • k) - f (a + t • h) - f (a + t • k) + f a)) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ (fderiv ℝ f) a h k))) ∧
    (∀ (n : ℕ) (O : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → W)
      (b : EuclideanSpace ℝ (Fin n)), IsOpen O → b ∈ O → (∀ x ∈ O, DifferentiableAt ℝ g x) →
      DifferentiableAt ℝ (fderiv ℝ g) b → ∀ i j : Fin n,
        lineDeriv ℝ (fun x => lineDeriv ℝ g x (EuclideanSpace.single j 1)) b
            (EuclideanSpace.single i 1) =
          lineDeriv ℝ (fun x => lineDeriv ℝ g x (EuclideanSpace.single i 1)) b
            (EuclideanSpace.single j 1)) := by
  have H := symmetric hU ha (fun x hx => (hf x hx).hasFDerivAt) hD.hasFDerivAt
  refine ⟨H.1, H.2, fun n O g b hO hb hg hDg i j => ?_⟩
  exact (partials (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm hO hb
    (fun x hx => (hg x hx).hasFDerivAt) hDg.hasFDerivAt i j).2.2

end Arche.Lessons.First.W5Linearise.Symmetric

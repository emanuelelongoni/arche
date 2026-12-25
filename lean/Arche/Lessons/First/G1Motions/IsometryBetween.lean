import Arche.Lessons.First.G1Motions.Isometry

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Maps that keep distances are affine: the proof by betweenness

The second proof. From the file of the first proof only the definitions `KeepsDistances` and
`HasLinearPart`, the rule `2 v · w = |v|² + |w|² - |v - w|²` and the short last step (injective,
and bijective in finite dimension) are used, not the theorem and not its Steps 1 and 2.
-/

namespace Arche.Lessons.First.G1Motions.IsometryBetween

open Finset
open Arche.Lessons.First.G1Affine.Averages Arche.Lessons.First.G1Motions.Isometry
open scoped RealInnerProductSpace

section
variable {V W X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MetricSpace Y]
  [NormedAddTorsor W Y]

/-- The point `(1 - t) P + t Q`, an average of two points. -/
noncomputable def mix (t : ℝ) (P Q : X) : X := average (K := ℝ) (V := V) univ ![1 - t, t] ![P, Q]

/-- `(1 - t) P + t Q = P + t (Q - P)`. -/
theorem mix_eq (t : ℝ) (P Q : X) : mix (V := V) t P Q = (t • (Q -ᵥ P : V)) +ᵥ P := by
  rw [mix, average_two (by ring) P Q P]; simp

/-- Exchange of the two points. -/
theorem mix_swap (t : ℝ) (P Q : X) : mix (V := V) t P Q = mix (V := V) (1 - t) Q P := by
  rw [mix_eq, mix, average_two (by ring) Q P P]; simp

/-- Step 1, first half: the point `R = (1 - t) P + t Q` has the distances `t |PQ|` and
`(1 - t) |PQ|`. -/
theorem dist_mix {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (P Q : X) :
    dist P (mix (V := V) t P Q) = t * dist P Q ∧
      dist (mix (V := V) t P Q) Q = (1 - t) * dist P Q := by
  constructor
  · rw [mix_eq, dist_comm, dist_eq_norm_vsub V, vadd_vsub, norm_smul, Real.norm_of_nonneg h0,
      dist_comm P Q, dist_eq_norm_vsub V Q P]
  · rw [mix_swap, mix_eq, dist_eq_norm_vsub V, vadd_vsub, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 h1), dist_eq_norm_vsub V P Q]

/-- Step 1, second half: `R` is the only point with these distances. The prose assumes `P ≠ Q`, but
the computation does not need it. -/
theorem eq_mix {t : ℝ} {P Q S : X} (hP : dist P S = t * dist P Q)
    (hQ : dist S Q = (1 - t) * dist P Q) : S = mix (V := V) t P Q := by
  obtain ⟨v, hv⟩ : ∃ v : V, v = S -ᵥ P := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : V, w = Q -ᵥ S := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = dist P Q := ⟨_, rfl⟩
  have hvw : v + w = Q -ᵥ P := by rw [hv, hw, add_comm, vsub_add_vsub_cancel]
  have nvw : ‖v + w‖ = d := by rw [hvw, hd, dist_comm, dist_eq_norm_vsub V]
  have nv : ‖v‖ = t * d := by rw [hv, hd, ← hP, dist_comm, dist_eq_norm_vsub V]
  have nw : ‖w‖ = (1 - t) * d := by rw [hw, hd, ← hQ, dist_comm, dist_eq_norm_vsub V]
  -- `v · w = t (1 - t) d²`
  have hin : ⟪v, w⟫ = t * (1 - t) * d ^ 2 := by
    have h := norm_add_sq_real v w
    rw [nvw, nv, nw] at h
    linarith
  -- `|(1 - t) v - t w|² = 0`
  have hz : ‖(1 - t) • v - t • w‖ ^ 2 = 0 := by
    have h : ‖(1 - t) • v - t • w‖ ^ 2 =
        (1 - t) ^ 2 * ‖v‖ ^ 2 - 2 * t * (1 - t) * ⟪v, w⟫ + t ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [h, hin, nv, nw]; ring
  have he : (1 - t) • v = t • w := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz))
  -- `v = t (v + w)`
  have hv' : v = t • (v + w) := by
    rw [smul_add, ← he]; module
  rw [mix_eq, ← hvw, ← hv', hv, vsub_vadd]

/-- Step 2. `f((1 - t) P + t Q) = (1 - t) f(P) + t f(Q)` for `0 ≤ t ≤ 1`. -/
theorem map_mix_between {f : X → Y} (hf : KeepsDistances f) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (P Q : X) : f (mix (V := V) t P Q) = mix (V := W) t (f P) (f Q) := by
  obtain ⟨hP, hQ⟩ := dist_mix (V := V) h0 h1 P Q
  exact eq_mix (by rw [hf, hf, hP]) (by rw [hf, hf, hQ])

/-- For `t ≠ 0` the equation `Q = ((t - 1) / t) P + (1 / t) R` can be solved for `R`, and the
solution is `R = (1 - t) P + t Q`. The weight `(t - 1) / t` is `1 - 1 / t`. -/
theorem solve_mix {t : ℝ} (ht : t ≠ 0) (P Q R : X) :
    Q = mix (V := V) (1 / t) P R ↔ R = mix (V := V) t P Q := by
  rw [mix_eq, mix_eq, eq_vadd_iff_vsub_eq, eq_vadd_iff_vsub_eq, one_div, eq_comm (a := R -ᵥ P),
    eq_inv_smul_iff₀ ht]

/-- Step 3 for `t > 1`. -/
theorem map_mix_beyond {f : X → Y} (hf : KeepsDistances f) {t : ℝ} (ht : 1 < t) (P Q : X) :
    f (mix (V := V) t P Q) = mix (V := W) t (f P) (f Q) := by
  have h0 : 0 < t := by linarith
  have h1 : Q = mix (V := V) (1 / t) P (mix (V := V) t P Q) := (solve_mix h0.ne' _ _ _).2 rfl
  have h2 := map_mix_between (V := V) (W := W) hf (t := 1 / t) (by positivity)
    ((div_le_one h0).2 ht.le) P (mix (V := V) t P Q)
  rw [← h1] at h2
  exact (solve_mix h0.ne' _ _ _).1 h2

/-- Step 3. The equation holds for all real `t`. -/
theorem map_mix {f : X → Y} (hf : KeepsDistances f) (t : ℝ) (P Q : X) :
    f (mix (V := V) t P Q) = mix (V := W) t (f P) (f Q) := by
  rcases lt_or_ge t 0 with h | h0
  · rw [mix_swap, map_mix_beyond (W := W) hf (by linarith), ← mix_swap]
  · rcases le_or_gt t 1 with h1 | h1
    · exact map_mix_between hf h0 h1 P Q
    · exact map_mix_beyond hf h1 P Q

/-- End of Step 3: `f` respects all averages of two points, so it is affine by part (b) of
`geo.affine.map-averages`. -/
theorem isAffine {f : X → Y} (hf : KeepsDistances f) : IsAffine (V := V) (W := W) ℝ f := by
  refine ((map_averages (V := V) (W := W) (K := ℝ) f).2 (by
    rw [ENat.card_eq_top_of_infinite]; exact ENat.natCast_lt_top 2)).2 fun l P hl => ?_
  have h0 : l = ![1 - l 1, l 1] := by
    rw [Fin.sum_univ_two] at hl
    ext i; fin_cases i
    · simp; linarith
    · rfl
  have hP : P = ![P 0, P 1] := by ext i; fin_cases i <;> rfl
  have hfP : (fun i => f (P i)) = ![f (P 0), f (P 1)] := by ext i; fin_cases i <;> rfl
  rw [hfP, h0, hP]
  exact map_mix hf (l 1) (P 0) (P 1)

/-- Step 4. The linear part keeps lengths, and therefore inner products. -/
theorem inner_linearPart {f : X → Y} (hf : KeepsDistances f) {L : V →ₗ[ℝ] W}
    (hL : HasLinearPart f L) (v w : V) : ⟪L v, L w⟫ = ⟪v, w⟫ := by
  let P : X := Classical.arbitrary X
  have hn : ∀ v, ‖L v‖ = ‖v‖ := fun v => by
    rw [← vadd_vsub (L v) (f P), ← hL P v, ← dist_eq_norm_vsub W, hf, dist_eq_norm_vsub V,
      vadd_vsub]
  have h1 := two_inner v w
  have h2 := two_inner (L v) (L w)
  rw [← map_sub, hn, hn, hn] at h2
  linarith

/-- Certifies `geo.motions.isometry.proof-by-betweenness`: the same statement as in the first
proof. -/
theorem isometry_by_betweenness :
    (∀ f : X → Y, KeepsDistances f →
      (∃ L : V →ₗ[ℝ] W, HasLinearPart f L ∧ ∀ v w : V, ⟪L v, L w⟫ = ⟪v, w⟫) ∧
      Function.Injective f) ∧
    (FiniteDimensional ℝ V → ∀ f : X → X, KeepsDistances f → Function.Bijective f) := by
  refine ⟨fun f hf => ⟨?_, hf.injective⟩, fun _ f hf => ?_⟩
  · obtain ⟨L, hL⟩ := isAffine (V := V) (W := W) hf
    exact ⟨L, hL, inner_linearPart hf hL⟩
  · obtain ⟨L, hL⟩ := isAffine (V := V) (W := V) hf
    exact bijective_of_linearPart hf.injective hL

end

end Arche.Lessons.First.G1Motions.IsometryBetween

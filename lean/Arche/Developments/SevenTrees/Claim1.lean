import Arche.Lessons.First.G1Motions.IsometryBetween

set_option autoImplicit false

namespace Arche.Developments.SevenTrees.Claim1

/-!
Certificate for the claim `m1` of `dev.geo.motions.isometry.seven-trees`, stated in the section
"No detours".

A Euclidean space `X` with the direction `V` is given by `[NormedAddCommGroup V]
[InnerProductSpace ℝ V] [MetricSpace X] [NormedAddTorsor V X]`. The dimension is arbitrary. The
vector `Q - P` is `Q -ᵥ P`, the point `P + v` is `v +ᵥ P`, and `mix t P Q` is the average
`(1 - t) P + t Q` of the certificate of `geo.motions.isometry`.
-/

open Arche.Lessons.First.G1Motions.Isometry Arche.Lessons.First.G1Motions.IsometryBetween
open scoped RealInnerProductSpace

section
variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace X]
  [NormedAddTorsor V X]

/-- The two computations of the page: `v · w = t (1 - t) d²` and `|(1 - t) v - t w|² = 0` for
`v = S - P` and `w = Q - S`. -/
theorem computation {t : ℝ} {P Q S : X} (hP : dist P S = t * dist P Q)
    (hQ : dist S Q = (1 - t) * dist P Q) :
    ⟪(S -ᵥ P : V), Q -ᵥ S⟫ = t * (1 - t) * dist P Q ^ 2 ∧
      ‖(1 - t) • (S -ᵥ P : V) - t • (Q -ᵥ S : V)‖ ^ 2 = 0 := by
  have nvw : ‖(S -ᵥ P : V) + (Q -ᵥ S)‖ = dist P Q := by
    rw [add_comm, vsub_add_vsub_cancel, dist_comm, dist_eq_norm_vsub V]
  have nv : ‖(S -ᵥ P : V)‖ = t * dist P Q := by rw [← hP, dist_comm, dist_eq_norm_vsub V]
  have nw : ‖(Q -ᵥ S : V)‖ = (1 - t) * dist P Q := by
    rw [← hQ, dist_comm, dist_eq_norm_vsub V]
  have hin : ⟪(S -ᵥ P : V), Q -ᵥ S⟫ = t * (1 - t) * dist P Q ^ 2 := by
    have h := norm_add_sq_real (S -ᵥ P : V) (Q -ᵥ S)
    rw [nvw, nv, nw] at h
    linarith
  refine ⟨hin, ?_⟩
  rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hin, nv, nw]
  ring

/-- `S` is no detour exactly if it lies on the segment from `P` to `Q`. -/
theorem no_detour_iff (P Q S : X) :
    dist P S + dist S Q = dist P Q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ S = mix (V := V) t P Q := by
  constructor
  · intro h
    rcases eq_or_ne P Q with rfl | hne
    · refine ⟨0, le_rfl, zero_le_one, eq_mix ?_ ?_⟩ <;>
        rw [dist_self] at h ⊢ <;>
        linarith [dist_nonneg (x := P) (y := S), dist_nonneg (x := S) (y := P)]
    · have hd : 0 < dist P Q := dist_pos.2 hne
      have h1 : dist P S = dist P S / dist P Q * dist P Q := (div_mul_cancel₀ _ hd.ne').symm
      refine ⟨dist P S / dist P Q, by positivity, (div_le_one hd).2 ?_, eq_mix h1 ?_⟩
      · linarith [dist_nonneg (x := S) (y := Q)]
      · rw [sub_mul, ← h1]; linarith
  · rintro ⟨t, h0, h1, rfl⟩
    obtain ⟨hP, hQ⟩ := dist_mix (V := V) h0 h1 P Q
    rw [hP, hQ]; ring

end

/-- The claim `m1`. -/
theorem certificate {V W X Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace X] [NormedAddTorsor V X] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MetricSpace Y] [NormedAddTorsor W Y] :
    -- `(1 - t) P + t Q` is the point `P + t (Q - P)`
    (∀ (t : ℝ) (P Q : X), mix (V := V) t P Q = (t • (Q -ᵥ P : V)) +ᵥ P) ∧
    -- for `0 ≤ t ≤ 1` it has the distances `t d` and `(1 - t) d` from `P` and `Q`, and it is the
    -- only point with these distances
    (∀ (t : ℝ) (P Q : X), 0 ≤ t → t ≤ 1 → ∀ S : X,
      (dist P S = t * dist P Q ∧ dist S Q = (1 - t) * dist P Q) ↔ S = mix (V := V) t P Q) ∧
    -- the computation: with `v = S - P` and `w = Q - S` we have `v · w = t (1 - t) d²` and
    -- `|(1 - t) v - t w|² = 0`
    (∀ (t : ℝ) (P Q S : X), 0 ≤ t → t ≤ 1 →
      dist P S = t * dist P Q → dist S Q = (1 - t) * dist P Q →
      ⟪(S -ᵥ P : V), Q -ᵥ S⟫ = t * (1 - t) * dist P Q ^ 2 ∧
        ‖(1 - t) • (S -ᵥ P : V) - t • (Q -ᵥ S : V)‖ ^ 2 = 0) ∧
    -- `|PS| + |SQ| = |PQ|` exactly if `S` lies on the segment
    (∀ P Q S : X, dist P S + dist S Q = dist P Q ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ S = mix (V := V) t P Q) ∧
    -- a map that keeps all distances respects these averages for `0 ≤ t ≤ 1`, and then for all `t`
    (∀ f : X → Y, (∀ P Q : X, dist (f P) (f Q) = dist P Q) →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ P Q : X,
        f (mix (V := V) t P Q) = mix (V := W) t (f P) (f Q)) ∧
      ∀ (t : ℝ) (P Q : X), f (mix (V := V) t P Q) = mix (V := W) t (f P) (f Q)) :=
  ⟨mix_eq, fun _ P Q h0 h1 _ => ⟨fun h => eq_mix h.1 h.2, fun h => h ▸ dist_mix h0 h1 P Q⟩,
    fun _ _ _ _ _ _ hP hQ => computation hP hQ, no_detour_iff,
    fun _ hf => ⟨fun _ h0 h1 => map_mix_between hf h0 h1, map_mix hf⟩⟩

end Arche.Developments.SevenTrees.Claim1

import Arche.Lessons.Fibrations.LinearPieces

/-! The maps `ι` in the statement of top.fibrations.pi-n, and the projection from `e`. -/

namespace Arche.Lessons.Fibrations.Iota
open Set Topology Metric Shared Boundary Normalise AffineApproximation Pieces LinearPieces
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {n : ℕ}

/-- A point of the cube as a point of `ℝⁿ`. -/
def pos (x : Fin n → I) : V n := WithLp.toLp 2 (real x)

/-- The maps `ι` of the statement: an open ball in the cube is mapped homeomorphically onto the
sphere without `e`, and the rest of the cube is mapped to `e`. -/
def IsIota (e : Std n) (f : C(Fin n → I, Std n)) : Prop :=
  ∃ (p : V n) (r : ℝ), 0 < r ∧ (∀ y ∈ ball p r, ∀ k, y k ∈ Icc (0 : ℝ) 1) ∧
    (∃ h : {x // pos x ∈ ball p r} ≃ₜ {y : Std n // y ≠ e}, ∀ x, (h x : Std n) = f x) ∧
    ∀ x, pos x ∉ ball p r → f x = e

/-- An open ball in the closed cube is in the interior. -/
lemma interior_ball {p : V n} {r : ℝ} (h : ∀ y ∈ ball p r, ∀ k, y k ∈ Icc (0 : ℝ) 1) {y : V n}
    (hy : y ∈ ball p r) (k) : y k ∈ Ioo (0 : ℝ) 1 := by
  rw [mem_ball_iff_norm] at hy
  have out (c : ℝ) (hc : |c| = (r - ‖y - p‖) / 2) : y k + c ∈ Icc (0 : ℝ) 1 := by
    have h1 : y + EuclideanSpace.single k c ∈ ball p r := by
      rw [mem_ball_iff_norm]
      have : y + EuclideanSpace.single k c - p = (y - p) + EuclideanSpace.single k c := by abel
      rw [this]
      refine (norm_add_le _ _).trans_lt ?_
      rw [PiLp.norm_single, Real.norm_eq_abs, hc]
      linarith
    simpa using h _ h1 k
  have p0 : 0 < (r - ‖y - p‖) / 2 := by linarith
  have h1 := out ((r - ‖y - p‖) / 2) (abs_of_pos p0)
  have h2 := out (-((r - ‖y - p‖) / 2)) (by rw [abs_neg, abs_of_pos p0])
  exact ⟨by linarith [h2.1], by linarith [h1.2]⟩

variable {e : Std n} (J : Frame e)

lemma dir_eq {z w : V n × ℝ} (hz : z ≠ 0) (hw : w ≠ 0) (h : dir J z = dir J w) :
    ∃ c : ℝ, 0 < c ∧ z = c • w := by
  have hz' : J.1 z ≠ 0 := fun h => hz ((map_eq_zero_iff _ J.1.injective).1 h)
  have hw' : J.1 w ≠ 0 := fun h => hw ((map_eq_zero_iff _ J.1.injective).1 h)
  have h := congrArg Subtype.val h
  rw [dir, dir, nor_val e hz', nor_val e hw'] at h
  refine ⟨‖J.1 z‖ * ‖J.1 w‖⁻¹, mul_pos (norm_pos_iff.2 hz') (inv_pos.2 (norm_pos_iff.2 hw')),
    J.1.injective ?_⟩
  rw [map_smul, mul_smul, ← h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz'), one_smul]

/-- The projection from `e` is injective: `v / (1 - |v|)` determines `v`. -/
lemma vec_inj {v w : V n} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1)
    (h : dir J (vec {()} fun _ => v) = dir J (vec {()} fun _ => w)) : v = w := by
  have a (u : V n) : Alone {()} fun _ : Unit => u := fun _ _ _ _ _ _ => rfl
  obtain ⟨c, hc, h⟩ := dir_eq J (vec_ne (a v)) (vec_ne (a w)) h
  rw [vec_one (a v) (Finset.mem_singleton_self ()) hv, vec_one (a w) (Finset.mem_singleton_self ())
    hw, wt_pos hv, wt_pos hw] at h
  have h1 : (2 * (1 - ‖v‖)) • v = c • (2 * (1 - ‖w‖)) • w := congrArg Prod.fst h
  have h2 : 1 - 2 * (1 - ‖v‖) = c * (1 - 2 * (1 - ‖w‖)) := congrArg Prod.snd h
  have h3 := congrArg norm h1
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hc.le,
    Real.norm_of_nonneg (by linarith)] at h3
  have nv := norm_nonneg v
  have nw := norm_nonneg w
  have h4 : ‖v‖ = ‖w‖ := by
    have h5 : (‖v‖ - ‖w‖) * ((1 - ‖v‖) * (1 - ‖w‖) + ‖v‖ * ‖w‖) = 0 := by
      linear_combination (-(1 / 2) * (2 * ‖w‖ - 1)) * h3 + ((1 - ‖w‖) * ‖w‖) * h2
    rcases mul_eq_zero.1 h5 with h5 | h5
    · linarith
    · have := mul_pos (sub_pos.2 hv) (sub_pos.2 hw)
      have := mul_nonneg nv nw
      linarith
  rcases nw.eq_or_lt with h0 | h0
  · rw [norm_eq_zero.1 h0.symm, norm_eq_zero.1 (h4.trans h0.symm)]
  · have h5 : c = 1 := by
      rw [h4] at h3
      have : (1 - c) * (2 * (1 - ‖w‖) * ‖w‖) = 0 := by linear_combination h3
      have := (mul_eq_zero.1 this).resolve_right
        (mul_pos (mul_pos two_pos (sub_pos.2 hw)) h0).ne'
      linarith
    rw [h5, h4, one_smul] at h1
    exact smul_right_injective _ (mul_pos two_pos (sub_pos.2 hw)).ne' h1

lemma vec_not {v : V n} (hv : ‖v‖ < 1) : dir J (vec {()} fun _ => v) ≠ e := by
  intro h
  replace h := h.trans (dir_up J one_pos).symm
  have a : Alone {()} fun _ : Unit => v := fun _ _ _ _ _ _ => rfl
  obtain ⟨c, hc, h⟩ := dir_eq J (vec_ne a) (by simp) h
  rw [vec_one a (Finset.mem_singleton_self ()) hv, wt_pos hv] at h
  have h1 : (2 * (1 - ‖v‖)) • v = c • 0 := congrArg Prod.fst h
  have h2 : 1 - 2 * (1 - ‖v‖) = c * 1 := congrArg Prod.snd h
  rw [smul_zero] at h1
  rw [(smul_eq_zero.1 h1).resolve_left (by linarith), norm_zero] at h2
  linarith

end
end Arche.Lessons.Fibrations.Iota

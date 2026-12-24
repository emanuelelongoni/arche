import Arche.Lessons.Mechanics.Oscillators
import Arche.Lessons.Mechanics.OscillatorTorus
import Mathlib.Tactic

/-!
The orbit of coupled oscillators is dense in its torus if and only if the speeds have no relation
with integral coefficients. The angles `θ_j` for the `j` with `A_j > 0` describe the torus
continuously and without repetition, so the claim follows from `OscillatorTorus.lean`. The last
theorem collects all parts.
-/

open Set Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace

namespace Arche.Lessons.Mechanics.OscillatorOrbits

open Oscillators OscillatorTorus

variable {n : ℕ} {e : OrthonormalBasis (Fin n) ℝ (E n)} {ω A : Fin n → ℝ}

/-- The indices `j` with `A_j > 0`. -/
abbrev Active (A : Fin n → ℝ) := {j : Fin n // 0 < A j}

/-- The torus, the set of the points with the angles `θ_j ∈ ℝ` for `A_j > 0`. -/
noncomputable def torus (e : OrthonormalBasis (Fin n) ℝ (E n)) (ω A : Fin n → ℝ) : Set (E n × E n) :=
  range fun θ : Active A → ℝ =>
    (∑ j : Active A, (A j * cos (θ j)) • e j, -∑ j : Active A, (ω j * A j * sin (θ j)) • e j)

/-- The point of the phase space with the angles `2πx_j`, for `x_j ∈ ℝ/ℤ`. -/
noncomputable def point (e : OrthonormalBasis (Fin n) ℝ (E n)) (ω A : Fin n → ℝ)
    (x : UnitAddTorus (Active A)) : E n × E n :=
  (∑ j : Active A, (A j * (AddCircle.toCircle (x j) : ℂ).re) • e j,
    -∑ j : Active A, (ω j * A j * (AddCircle.toCircle (x j) : ℂ).im) • e j)

lemma circle_angle (θ : ℝ) :
    (AddCircle.toCircle ((θ / (2 * π) : ℝ) : UnitAddCircle) : ℂ) = ⟨cos θ, sin θ⟩ := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have : 2 * π / 1 * (θ / (2 * π)) = θ := by field_simp
  rw [this]
  apply Complex.ext
  · exact Complex.exp_ofReal_mul_I_re θ
  · exact Complex.exp_ofReal_mul_I_im θ

lemma point_angles (θ : Active A → ℝ) :
    point e ω A (fun j => ((θ j / (2 * π) : ℝ) : UnitAddCircle)) =
      (∑ j : Active A, (A j * cos (θ j)) • e j, -∑ j : Active A, (ω j * A j * sin (θ j)) • e j) := by
  simp only [point, circle_angle]

lemma point_continuous : Continuous (point e ω A) := by
  have c : ∀ j, Continuous fun x : UnitAddTorus (Active A) => (AddCircle.toCircle (x j) : ℂ) :=
    fun j => continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp (continuous_apply j))
  refine Continuous.prodMk ?_ (Continuous.neg ?_)
  · exact continuous_finsetSum _ fun (j : Active A) _ =>
      (continuous_const.mul (Complex.continuous_re.comp (c j))).smul continuous_const
  · exact continuous_finsetSum _ fun (j : Active A) _ =>
      (continuous_const.mul (Complex.continuous_im.comp (c j))).smul continuous_const

lemma coord_active (c : Active A → ℝ) (j : Active A) : ⟪e j, ∑ i, c i • e i⟫ = c j := by
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, e.norm_eq_one]
    ring
  · intro i _ hi
    rw [real_inner_smul_right, e.inner_eq_zero fun h => hi (Subtype.ext h.symm), mul_zero]
  · simp

lemma point_injective (hω : ∀ j, 0 < ω j) : Function.Injective (point e ω A) := by
  intro x y h
  funext j
  have h1 := congrArg (fun z => ⟪e j, z.1⟫) h
  have h2 := congrArg (fun z => ⟪e j, -z.2⟫) h
  simp only [point, neg_neg] at h1 h2
  rw [coord_active (fun j => A j * (AddCircle.toCircle (x j) : ℂ).re),
    coord_active (fun j => A j * (AddCircle.toCircle (y j) : ℂ).re)] at h1
  rw [coord_active (fun j => ω j * A j * (AddCircle.toCircle (x j) : ℂ).im),
    coord_active (fun j => ω j * A j * (AddCircle.toCircle (y j) : ℂ).im)] at h2
  apply AddCircle.injective_toCircle one_ne_zero
  apply Circle.ext
  exact Complex.ext (mul_left_cancel₀ j.2.ne' h1)
    (mul_left_cancel₀ (mul_pos (hω j) j.2).ne' h2)

lemma torus_eq : torus e ω A = range (point e ω A) := by
  apply Subset.antisymm
  · rintro _ ⟨θ, rfl⟩
    exact ⟨_, point_angles θ⟩
  · rintro _ ⟨x, rfl⟩
    choose r hr using fun j => QuotientAddGroup.mk_surjective (x j)
    refine ⟨fun j => 2 * π * r j, ?_⟩
    refine (point_angles _).symm.trans ?_
    congr 1
    funext j
    rw [← hr j, mul_div_cancel_left₀ _ (by positivity)]

/-- The components with `A_j = 0` do not contribute. -/
lemma sum_active (hA : ∀ j, 0 ≤ A j) (c : Fin n → ℝ) (hc : ∀ j, A j = 0 → c j = 0) :
    ∑ j, c j • e j = ∑ j : Active A, c j • e j := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => 0 < A j) (by simp) fun j => c j • e j,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · rw [hc j (le_antisymm (not_lt.mp h) (hA j)), zero_smul]

/-- The motion is a straight line in the angles `θ_j = ω_j t + α_j`. -/
lemma orbit_point (hA : ∀ j, 0 ≤ A j) (α : Fin n → ℝ) (t : ℝ) :
    (place e A (fun j => ω j * t + α j), momentum e ω A (fun j => ω j * t + α j)) =
      point e ω A (line (fun j => ω j) (fun j => α j) t) := by
  refine Eq.trans ?_ (point_angles (fun j : Active A => ω j * t + α j)).symm
  rw [place, momentum, sum_active hA _ (fun j h => by rw [h, zero_mul]),
    sum_active hA _ (fun j h => by rw [h, mul_zero, zero_mul])]

/-- Part (b). -/
lemma orbit_dense (hω : ∀ j, 0 < ω j) (hA : ∀ j, 0 ≤ A j) (α : Fin n → ℝ) :
    let orbit := range fun t : ℝ =>
      (place e A (fun j => ω j * t + α j), momentum e ω A (fun j => ω j * t + α j))
    orbit ⊆ torus e ω A ∧ (torus e ω A ⊆ closure orbit ↔
      ¬ ∃ k : Active A → ℤ, k ≠ 0 ∧ ∑ j : Active A, k j * ω j = 0) := by
  intro orbit
  have eq : orbit = point e ω A '' range (line (fun j => ω j) (fun j => α j)) := by
    rw [← range_comp]
    exact congrArg range (funext fun t => orbit_point hA α t)
  have closed := (point_continuous (e := e) (ω := ω) (A := A)).isClosedEmbedding
    (point_injective hω)
  rw [torus_eq, eq]
  refine ⟨image_subset_range _ _, ?_⟩
  rw [closed.isClosedMap.closure_image_eq_of_continuous point_continuous, ← image_univ,
    image_subset_image_iff (point_injective hω), univ_subset_iff, ← dense_iff_closure_eq]
  exact dense_iff

/-- geo.mechanics.oscillators.proof, for a symmetric positive definite matrix `K`. There are
orthonormal eigenvectors `e_j` with eigenvalues `ω_j²`, and for all such `e` and `ω` the parts (a)
and (b) hold. The map `place e A θ` is `∑ A_j cos(θ_j) e_j`, and `momentum e ω A θ` is
`-∑ ω_j A_j sin(θ_j) e_j`. -/
theorem oscillators {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) :
    (∃ e ω, Eigen K e ω) ∧
    ∀ (e : OrthonormalBasis (Fin n) ℝ (E n)) (ω : Fin n → ℝ), Eigen K e ω →
      -- (a) the motions
      (∀ q p : ℝ → E n, Solves K q p ↔ ∃ A α : Fin n → ℝ, (∀ j, 0 ≤ A j) ∧ ∀ t,
        q t = ∑ j, (A j * cos (ω j * t + α j)) • e j ∧
        p t = -∑ j, (ω j * A j * sin (ω j * t + α j)) • e j) ∧
      ∀ (q p : ℝ → E n) (A α : Fin n → ℝ), Solves K q p → (∀ j, 0 ≤ A j) →
        (∀ t, q t = ∑ j, (A j * cos (ω j * t + α j)) • e j ∧
          p t = -∑ j, (ω j * A j * sin (ω j * t + α j)) • e j) →
        (∀ t, HasDerivAt q (p t) t) ∧
        -- the energy, and the area in the plane of the `j`-th component
        (∀ t, H K (q t) (p t) = ∑ j, ω j * (1 / 2 * ω j * A j ^ 2)) ∧
        (∀ j, range (fun t => (⟪e j, q t⟫, ⟪e j, p t⟫)) =
            {z : ℝ × ℝ | (ω j * z.1) ^ 2 + z.2 ^ 2 = (ω j * A j) ^ 2} ∧
          volume {z : ℝ × ℝ | (ω j * z.1) ^ 2 + z.2 ^ 2 ≤ (ω j * A j) ^ 2} =
            ENNReal.ofReal (2 * π * (1 / 2 * ω j * A j ^ 2))) ∧
        -- (b)
        range (fun t => (q t, p t)) ⊆ torus e ω A ∧
        (torus e ω A ⊆ closure (range fun t => (q t, p t)) ↔
          ¬ ∃ k : Active A → ℤ, k ≠ 0 ∧ ∑ j : Active A, k j * ω j = 0) := by
  have symm : K.transpose = K := by simpa using hK.isHermitian.eq
  refine ⟨exists_eigen hK, fun e ω he => ⟨fun q p => motions symm he, ?_⟩⟩
  intro q p A α sol hA h
  have hq : ∀ t, q t = place e A fun j => ω j * t + α j := fun t => (h t).1
  have hp : ∀ t, p t = momentum e ω A fun j => ω j * t + α j := fun t => (h t).2
  refine ⟨fun t => ((solves_iff symm).mp sol t).1, fun t => ?_, fun j => ⟨?_, ?_⟩, ?_⟩
  · rw [hq, hp, energy he]
  · rw [← ellipse_curve (he.pos j) (hA j) (α j)]
    congr 1
    funext t
    rw [(h t).1, (h t).2, inner_neg_right, coord, coord]
  · exact ellipse_area (he.pos j) (hA j)
  · simp only [hq, hp]
    exact orbit_dense he.pos hA α

end Arche.Lessons.Mechanics.OscillatorOrbits

import Arche.Lessons.DiscreteGeometry.Mesh
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.BallSphere

namespace Arche.Lessons.DiscreteGeometry.BorsukUlam
open Finset Metric Tucker

/-- The boundary of the cross-polytope in `ℝⁿ`. -/
def Diamond (n : ℕ) : Set (Fin n → ℝ) := {y | ∑ i, |y i| = 1}

instance (n : ℕ) : CompactSpace (Diamond n) := by
  rw [← isCompact_iff_compactSpace]
  refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset ?_ ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro y hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [← (show ∑ i, |y i| = 1 from hy)]
    exact single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _) (mem_univ i)

lemma toLp_ne_zero {n : ℕ} (y : Diamond n) : WithLp.toLp 2 y.1 ≠ 0 := by
  intro h
  have h0 : y.1 = 0 := by simpa using h
  have := y.2
  simp [Diamond, h0] at this

/-- The point `y / |y|` of the sphere. -/
noncomputable def radial {n : ℕ} (y : Diamond n) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨‖WithLp.toLp 2 y.1‖⁻¹ • WithLp.toLp 2 y.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (toLp_ne_zero y))]⟩

lemma continuous_radial {n : ℕ} : Continuous (radial (n := n)) := by
  have h : Continuous fun y : Diamond n => WithLp.toLp 2 y.1 :=
    (PiLp.continuous_toLp 2 _).comp continuous_subtypeVal
  exact ((h.norm.inv₀ fun y => norm_ne_zero_iff.2 (toLp_ne_zero y)).smul h).subtype_mk _

lemma neg_mem {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ Diamond n) : -y ∈ Diamond n := by
  simpa [Diamond] using hy

lemma radial_neg {n : ℕ} (y : Diamond n) : radial ⟨-y.1, neg_mem y.2⟩ = -radial y := by
  ext i
  simp [radial]

/-- Step 1: a counterexample gives an odd continuous function on `◇` without zeros, and a lower
bound `ε` for the largest absolute value of its coordinates. -/
lemma exists_odd {d : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hne : ∀ x, f x ≠ f (-x)) :
    ∃ (g : Diamond (d + 1) → Fin d → ℝ) (ε : ℝ), Continuous g ∧
      (∀ y, g ⟨-y.1, neg_mem y.2⟩ = -g y) ∧ 0 < ε ∧ ∀ y, ∃ i, ε ≤ |g y i| := by
  let g : Diamond (d + 1) → Fin d → ℝ :=
    fun y => WithLp.ofLp (f (radial y)) - WithLp.ofLp (f (-radial y))
  have hg : Continuous g :=
    ((PiLp.continuous_ofLp 2 _).comp (hf.comp continuous_radial)).sub
      ((PiLp.continuous_ofLp 2 _).comp (hf.comp continuous_radial.neg))
  have hne' : (Set.univ : Set (Diamond (d + 1))).Nonempty :=
    ⟨⟨Pi.single 0 1, by simp [Diamond, Pi.single_apply, apply_ite]⟩, trivial⟩
  obtain ⟨y₀, -, hmin⟩ := isCompact_univ.exists_isMinOn hne' hg.norm.continuousOn
  have hpos : 0 < ‖g y₀‖ := norm_pos_iff.2 fun h =>
    hne (radial y₀) ((WithLp.ofLp_injective 2) (sub_eq_zero.1 h))
  refine ⟨g, ‖g y₀‖, hg, fun y => ?_, hpos, fun y => ?_⟩
  · simp only [g, radial_neg, neg_neg, neg_sub]
  · by_contra hno
    push Not at hno
    have h1 : ‖g y‖ < ‖g y₀‖ := (pi_norm_lt_iff hpos).2 hno
    exact absurd (hmin (Set.mem_univ y)) (not_le.2 h1)

/-- Step 2: such a function does not exist. -/
lemma no_odd {d : ℕ} (hd : 1 ≤ d) (g : Diamond (d + 1) → Fin d → ℝ) (ε : ℝ) (hg : Continuous g)
    (hodd : ∀ y, g ⟨-y.1, neg_mem y.2⟩ = -g y) (hε : 0 < ε) (hbig : ∀ y, ∃ i, ε ≤ |g y i|) :
    False := by
  classical
  -- a fine subdivision
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hg) (2 * ε) (by linarith)
  have hq0 : 0 ≤ 1 - ((d + 1 : ℕ) : ℝ)⁻¹ := by
    rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos d)
  have hq1 : 1 - ((d + 1 : ℕ) : ℝ)⁻¹ < 1 := by
    have : (0 : ℝ) < ((d + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by linarith) hq1
  -- the smallest index of a large coordinate
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin d) → Fin d, ∀ S : Finset (Fin d), S.Nonempty →
      J S ∈ S ∧ ∀ i ∈ S, J S ≤ i :=
    ⟨fun S => if h : S.Nonempty then S.min' h else ⟨0, hd⟩, fun S h => by
      simp only [h, dite_true]; exact ⟨S.min'_mem h, fun i hi => S.min'_le i hi⟩⟩
  let I : Diamond (d + 1) → Fin d := fun y => J {i | ε ≤ |g y i|}
  have hI : ∀ y, ε ≤ |g y (I y)| := fun y => by
    obtain ⟨i, hi⟩ := hbig y
    exact (mem_filter.1 (hJ {i | ε ≤ |g y i|} ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩).1).2
  have hIneg : ∀ y, I ⟨-y.1, neg_mem y.2⟩ = I y := fun y => by
    simp only [I, hodd, Pi.neg_apply, abs_neg]
  let l : (Fin (d + 1) → ℝ) → ℤ := fun v => if h : v ∈ Diamond (d + 1) then
    (if 0 < g ⟨v, h⟩ (I ⟨v, h⟩) then ((I ⟨v, h⟩ : ℕ) + 1 : ℤ) else -((I ⟨v, h⟩ : ℕ) + 1 : ℤ)) else 0
  have hl : ∀ y : Diamond (d + 1), l y.1 =
      if 0 < g y (I y) then ((I y : ℕ) + 1 : ℤ) else -((I y : ℕ) + 1 : ℤ) := fun y => by
    simp only [l, y.2, dite_true]
  have hmem : ∀ {v : Fin (d + 1) → ℝ}, {v} ∈ division (d + 1) k → v ∈ Diamond (d + 1) :=
    fun h => Mesh.vertex_mem h (mem_singleton_self _)
  have := tucker (d + 1) k d (by omega) l ?_ ?_ ?_
  · omega
  · intro v hv
    have h := (I ⟨v, hmem hv⟩).2
    rw [hl ⟨v, hmem hv⟩]
    split_ifs
    · exact ⟨by omega, by rw [abs_of_nonneg (by omega)]; omega⟩
    · exact ⟨by omega, by rw [abs_neg, abs_of_nonneg (by omega)]; omega⟩
  · intro v hv
    have h := hI ⟨v, hmem hv⟩
    rw [hl ⟨v, hmem hv⟩, hl ⟨-v, neg_mem (hmem hv)⟩, hIneg ⟨v, hmem hv⟩, hodd ⟨v, hmem hv⟩,
      Pi.neg_apply]
    rcases le_abs.1 h with h | h
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
    · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), neg_neg]
  · intro v w _ hvw hsum
    have hv : v ∈ Diamond (d + 1) := Mesh.vertex_mem hvw (by simp)
    have hw : w ∈ Diamond (d + 1) := Mesh.vertex_mem hvw (by simp)
    have hdist : dist (⟨v, hv⟩ : Diamond (d + 1)) ⟨w, hw⟩ < δ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have := Mesh.mesh k _ hvw v (by simp) w (by simp)
      linarith
    have hclose := hunif hdist
    have h1 := hI ⟨v, hv⟩
    have h2 := hI ⟨w, hw⟩
    rw [hl ⟨v, hv⟩, hl ⟨w, hw⟩] at hsum
    -- the same index and different signs
    have hidx : I ⟨v, hv⟩ = I ⟨w, hw⟩ := by
      ext; split_ifs at hsum <;> omega
    have hcoord := (dist_le_pi_dist (g ⟨v, hv⟩) (g ⟨w, hw⟩) (I ⟨w, hw⟩)).trans_lt hclose
    rw [Real.dist_eq, abs_lt] at hcoord
    rw [hidx] at h1 hsum
    split_ifs at hsum with a b b
    · omega
    · rw [abs_of_pos a] at h1
      rw [abs_of_nonpos (not_lt.1 b)] at h2
      linarith
    · rw [abs_of_nonpos (not_lt.1 a)] at h1
      rw [abs_of_pos b] at h2
      linarith
    · omega

/-- `geo.discrete.borsuk-ulam.proof`. A continuous map from the sphere of dimension `d ≥ 1` to
`ℝᵈ` takes the same value at two opposite points. -/
theorem borsuk_ulam (d : ℕ) (hd : 1 ≤ d)
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → EuclideanSpace ℝ (Fin d))
    (hf : Continuous f) : ∃ x, f x = f (-x) := by
  by_contra hno
  push Not at hno
  obtain ⟨g, ε, hg, hodd, hε, hbig⟩ := exists_odd hf hno
  exact no_odd hd g ε hg hodd hε hbig

end Arche.Lessons.DiscreteGeometry.BorsukUlam

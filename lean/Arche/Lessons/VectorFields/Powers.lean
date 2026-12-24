import Arche.Lessons.VectorFields.RotationSum
import Arche.Lessons.VectorFields.ZeroIndex

/-! The fields `z^k` and `z̄^k` (`x.top.intersections.powers.solution`). -/

open Set Complex Filter
open scoped Real Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.VectorFields.Powers
open Rotation RotationSum ZeroIndex

/-- *Step 1.* On the circle of radius `r` the values are `r^k e^{ikt}`. -/
lemma circ_pow (k : ℕ) {r : ℝ} (hr : 0 < r) : circ (fun z => z ^ k) 0 r = k := by
  have e := rot_exp (a := 0) (b := 2 * π) (by positivity) k
  rw [show (k : ℝ) * (2 * π - 0) / (2 * π) = k by field_simp; ring] at e
  rw [← e, circ, ← rot_const_mul (z := (r : ℂ) ^ k) (by positivity)
    (pow_ne_zero _ (by exact_mod_cast hr.ne')) (by fun_prop) (fun _ _ => Complex.exp_ne_zero _)]
  refine rot_congr fun t _ => ?_
  rw [zero_add, mul_pow, ← Complex.exp_natCast_mul]
  push_cast
  rw [mul_assoc]

/-- *Step 1.* The conjugate field turns the other way. -/
lemma circ_conj_pow (k : ℕ) {r : ℝ} (hr : 0 < r) : circ (fun z => conj z ^ k) 0 r = -k := by
  rw [← circ_pow k hr, circ, circ, ← rot_conj (by positivity) (by fun_prop)
    (fun t _ => pow_ne_zero _ (by simp [hr.ne']))]
  simp only [map_pow]

lemma border {v : ℂ → ℂ} (hv : ∀ z ∈ Box (-1) 1 (-1) 1, z ∉ Core (-1) 1 (-1) 1 → v z = conj z ^ 2) :
    rot (fun t => v (frame (-1) 1 (-1) 1 t)) 0 4 = -2 := by
  rw [rot_congr fun t ht => hv _ (frame_mem (by norm_num) (by norm_num) ht).1
    (frame_mem (by norm_num) (by norm_num) ht).2]
  have z0 : (0:ℂ) ∈ Core (-1) 1 (-1) 1 := by simp [Core]
  let g : ℂ → ℂ := fun z => conj z ^ 2
  have cg : ContinuousOn g (Box (-1) 1 (-1) 1) :=
    (Complex.continuous_conj.pow 2).continuousOn
  have zeros (z : ℂ) : z ∈ ({0} : Finset ℂ) ↔ z ∈ Box (-1) 1 (-1) 1 ∧ g z = 0 := by
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨inner_box z0, by simp [g]⟩
    · rintro ⟨_, h⟩; simpa [g] using h
  have S := (rotationSum (by norm_num) (by norm_num) cg).1 {0} zeros (by simpa using z0) (1 / 2)
    (by norm_num) (by
      intro z hz x hx
      rw [Finset.mem_singleton.mp hz, mem_closedBall_zero_iff] at hx
      have h1 := abs_le.mp ((Complex.abs_re_le_norm x).trans hx)
      have h2 := abs_le.mp ((Complex.abs_im_le_norm x).trans hx)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith) (by
      intro z hz w hw h
      exact absurd ((Finset.mem_singleton.mp hz).trans (Finset.mem_singleton.mp hw).symm) h)
  rw [Finset.sum_singleton] at S
  exact S.trans ((circ_conj_pow 2 (r := 1 / 2) (by norm_num)).trans (by norm_num))

/-- x.top.intersections.powers.solution. (a) The indices are `k` and `-k`. (b) A field on the
square that agrees with `z̄²` on the border has a zero, and at least two if the derivative at each
zero is invertible. -/
theorem powers :
    (∀ k : ℕ, 1 ≤ k → IsIndex (fun z => z ^ k) 0 k ∧ IsIndex (fun z => conj z ^ k) 0 (-k)) ∧
    ∀ v : ℂ → ℂ, ContinuousOn v (Box (-1) 1 (-1) 1) →
      (∀ z ∈ Box (-1) 1 (-1) 1, z ∉ Core (-1) 1 (-1) 1 → v z = conj z ^ 2) →
      (∃ z ∈ Box (-1) 1 (-1) 1, v z = 0) ∧
      ((∀ z ∈ Box (-1) 1 (-1) 1, v z = 0 → ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt v A z ∧ A.det ≠ 0) →
        ∃ z ∈ Box (-1) 1 (-1) 1, ∃ w ∈ Box (-1) 1 (-1) 1, z ≠ w ∧ v z = 0 ∧ v w = 0) := by
  constructor
  · intro k _
    constructor <;> filter_upwards [self_mem_nhdsWithin] with r hr
    · simpa using circ_pow k hr
    · simpa using circ_conj_pow k hr
  intro v cv hv
  have total := border hv
  refine ⟨(rotationSum (by norm_num) (by norm_num) cv).2 (by rw [total]; norm_num), fun reg => ?_⟩
  have K : IsCompact (Box (-1) 1 (-1) 1) := by
    have : Box (-1) 1 (-1) 1 = (Icc (-1) 1) ×ℂ (Icc (-1) 1) := by ext z; simp [Box, mem_reProdIm]
    rw [this]; exact isCompact_Icc.reProdIm isCompact_Icc
  have fin := finite_zeros K cv fun z hz e => by
    obtain ⟨A, hA, det⟩ := reg z hz e
    exact isolated hA det
  have inner : ∀ z ∈ fin.toFinset, z ∈ Core (-1) 1 (-1) 1 := by
    intro z hz
    obtain ⟨h, e⟩ := fin.mem_toFinset.mp hz
    by_contra out
    have := (hv z h out).symm.trans e
    have : z = 0 := by simpa using this
    exact out (by rw [this]; simp [Core])
  choose! A hA using reg
  have near (z : ℂ) (hz : z ∈ fin.toFinset) : ∀ᶠ r in 𝓝[>] (0:ℝ), circ v z r = sgn (A z) := by
    obtain ⟨h, e⟩ := fin.mem_toFinset.mp hz
    obtain ⟨hd, det⟩ := hA z h e
    have c : ∀ᶠ x in 𝓝[≠] z, ContinuousAt v x := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_inner.mem_nhds (inner z hz))] with x hx
      exact cv.continuousAt (mem_of_superset (isOpen_inner.mem_nhds hx) inner_box)
    filter_upwards [circ_deriv hd det c] with r hr
    simpa [e] using hr.2
  have S := sum_index (fun z => (sgn (A z) : ℝ)) _ (by norm_num) (by norm_num) cv fin.toFinset le_rfl
    (fun z => fin.mem_toFinset) inner near
  rw [total] at S
  have le : (2:ℝ) ≤ fin.toFinset.card := by
    have := (Finset.abs_sum_le_sum_abs (fun z => (sgn (A z) : ℝ)) fin.toFinset).trans
      (Finset.sum_le_sum fun z _ => sgn_abs)
    rw [← S] at this
    simpa using this
  have : 1 < fin.toFinset.card := by exact_mod_cast (by linarith : (1:ℝ) < fin.toFinset.card)
  obtain ⟨z, hz, w, hw, ne⟩ := Finset.one_lt_card.mp this
  have hz := fin.mem_toFinset.mp hz
  have hw := fin.mem_toFinset.mp hw
  exact ⟨z, hz.1, w, hw.1, ne, hz.2, hw.2⟩

end Arche.Lessons.VectorFields.Powers

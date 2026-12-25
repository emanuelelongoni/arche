import Arche.Lessons.Quaternions.RotationComputation

/-!
# Two rotations by a third of a turn about two diagonals of a cube

Rotations of the space `V` of the pure quaternions are given by axis and angle, as `rotate n θ` in
the certificate of the theorem on quaternions as rotations.
-/

noncomputable section

namespace Arche.Lessons.Next.N11Centres.TwoDiagonals

open Quaternion Real Arche.Lessons.Quaternions.RotationComputation

/-- The unit vector on the axis `(1,1,1)`. -/
def diagR : ℍ := (√3)⁻¹ • (I + J + K)

/-- The unit vector on the axis `(1,1,-1)`. -/
def diagS : ℍ := (√3)⁻¹ • (I + J - K)

/-- The quaternion `r = (1 + i + j + k)/2`. -/
def r : ℍ := (1 / 2 : ℝ) • (1 + (I + J + K))

/-- The quaternion `s = (1 + i + j - k)/2`. -/
def s : ℍ := (1 / 2 : ℝ) • (1 + (I + J - K))

lemma sq3 : (√3)⁻¹ ^ 2 = 1 / 3 := by
  rw [inv_pow, sq_sqrt (by norm_num)]; norm_num

lemma axisR : Axis diagR := by
  refine ⟨by simp [diagR, I, J, K], ?_⟩
  rw [unitSq, normSq_def']
  simp [diagR, I, J, K]
  have := sq3
  rw [inv_pow] at this
  norm_num at this ⊢

lemma axisS : Axis diagS := by
  refine ⟨by simp [diagS, I, J, K], ?_⟩
  rw [unitSq, normSq_def']
  simp [diagS, I, J, K]
  have := sq3
  rw [inv_pow] at this
  norm_num at this ⊢

lemma axisI : Axis I := ⟨rfl, by rw [unitSq, normSq_def']; norm_num [I]⟩
lemma axisJ : Axis J := ⟨rfl, by rw [unitSq, normSq_def']; norm_num [J]⟩

/-- The rotation by `θ` about `n` belongs to `cos (θ/2) + sin (θ/2) n`. -/
lemma belongs {n : ℍ} (hn : Axis n) (θ : ℝ) (v : V) : act (turn n (θ / 2)) v = rotate n θ v :=
  identify _ n θ hn (rotation.1 n hn θ).2 v

/-- `sin 60° = √3 / 2` cancels the length `√3` of the two vectors. -/
lemma sixty (w : ℍ) : turn ((√3)⁻¹ • w) (2 * π / 3 / 2) = (1 / 2 : ℝ) • (1 + w) := by
  have h : √3 / 2 * (√3)⁻¹ = 1 / 2 := by
    have : √3 ≠ 0 := by positivity
    field_simp
  rw [turn, show 2 * π / 3 / 2 = π / 3 by ring, cos_pi_div_three, sin_pi_div_three, smul_smul, h,
    smul_add]

/-- A quaternion on the axis belongs to the half turn. -/
lemma ninety (n : ℍ) : turn n (π / 2) = n := by simp [turn]

/-- `uv = -1 - 2i + 2j`. -/
lemma uv : (I + J + K) * (I + J - K) = -1 - (2 : ℝ) • I + (2 : ℝ) • J := by
  ext <;> simp [I, J, K] <;> norm_num

/-- `vu = -1 + 2i - 2j`. -/
lemma vu : (I + J - K) * (I + J + K) = -1 + (2 : ℝ) • I - (2 : ℝ) • J := by
  ext <;> simp [I, J, K] <;> norm_num

lemma rs : r * s = J := by
  have e : (4 : ℝ) • (r * s) = (4 : ℝ) • J := by
    have : (4 : ℝ) • (r * s) = 1 + (I + J + K) + (I + J - K) + (I + J + K) * (I + J - K) := by
      rw [r, s, smul_mul_smul_comm, smul_smul]
      norm_num
      noncomm_ring
    rw [this, uv]; module
  exact smul_right_injective ℍ (by norm_num : (4 : ℝ) ≠ 0) e

lemma sr : s * r = I := by
  have e : (4 : ℝ) • (s * r) = (4 : ℝ) • I := by
    have : (4 : ℝ) • (s * r) = 1 + (I + J + K) + (I + J - K) + (I + J - K) * (I + J + K) := by
      rw [r, s, smul_mul_smul_comm, smul_smul]
      norm_num
      noncomm_ring
    rw [this, vu]; module
  exact smul_right_injective ℍ (by norm_num : (4 : ℝ) ≠ 0) e

/-- A quaternion `q` of length one above a half turn has the square `-1`. -/
lemma square {q n : ℍ} (hq : ‖q‖ = 1) (hn : Axis n) (h : ∀ v : V, act q v = rotate n π v) :
    q * q = -1 := by
  have hh (v : V) : act q v = act n v := by rw [h, ← belongs hn, ninety]
  have pure (v : V) : (act n v).re = 0 := by
    apply star_eq_neg.mp
    simp [act, star_mul, star_eq_neg.mpr v.2, mul_assoc]
  -- the square of the half turn is the identity
  have two (v : ℍ) (hv : v.re = 0) : act (q * q) v = v := by
    rw [compose, hh ⟨v, hv⟩, hh ⟨_, pure ⟨v, hv⟩⟩]
    change act n (act n v) = v
    rw [← compose, minusOne hn, negative]
    simp [act]
  refine (central (by rw [norm_mul, hq, one_mul]) two).resolve_left fun e => ?_
  -- if `q² = 1`, then `q = ±1`, and the rotation is the identity
  have f : (q - 1) * (q + 1) = 0 := by
    rw [sub_mul, mul_add, e, mul_one, one_mul]; abel
  have triv (v : V) : act q v = v := by
    rcases mul_eq_zero.mp f with a | a
    · rw [sub_eq_zero.mp a]; simp [act]
    · rw [eq_neg_of_add_eq_zero_left a, negative]; simp [act]
  -- but a half turn is not the identity
  rcases central hn.2 (fun v hv => (hh ⟨v, hv⟩).symm.trans (triv ⟨v, hv⟩)) with a | a
  · have := hn.1; rw [a] at this; simp at this
  · have := hn.1; rw [a] at this; simp at this

/-- `x.grp.centres.two-diagonals.solution`. The rotations `R` and `S` of the space `V` of the pure
quaternions by a third of a full turn about `(1,1,1)` and `(1,1,-1)`: `RS` is the half turn about
the second and `SR` the half turn about the first coordinate axis. A group `H` of quaternions of
length one with a half turn `v ↦ q v q⁻¹` contains `-1`. -/
theorem solution :
    (∀ R S : V → V, (∀ v, (R v : ℍ) = rotate diagR (2 * π / 3) v) →
      (∀ v, (S v : ℍ) = rotate diagS (2 * π / 3) v) →
      (∀ v, (R (S v) : ℍ) = rotate J π v) ∧ ∀ v, (S (R v) : ℍ) = rotate I π v) ∧
    (∀ H : Subgroup ℍˣ, (∀ q ∈ H, ‖(q : ℍ)‖ = 1) → ∀ q ∈ H,
      (∃ n, Axis n ∧ ∀ v : V, (q : ℍ) * v * ((q⁻¹ : ℍˣ) : ℍ) = rotate n π v) → -1 ∈ H) := by
  constructor
  · intro R S hR hS
    have hr (v : V) : (R v : ℍ) = act r v := by
      rw [hR, ← belongs axisR, diagR, sixty]; rfl
    have hs (v : V) : (S v : ℍ) = act s v := by
      rw [hS, ← belongs axisS, diagS, sixty]; rfl
    refine ⟨fun v => ?_, fun v => ?_⟩
    · rw [hr, hs, ← compose, rs, ← belongs axisJ, ninety]
    · rw [hs, hr, ← compose, sr, ← belongs axisI, ninety]
  · rintro H hH q hq ⟨n, hn, h⟩
    have inv : ((q⁻¹ : ℍˣ) : ℍ) = star (q : ℍ) :=
      Units.inv_eq_of_mul_eq_one_right (sides (hH q hq)).2
    have e := square (hH q hq) hn fun v => by rw [← h v, inv]; rfl
    have : q * q = -1 := Units.ext (by simpa using e)
    exact this ▸ H.mul_mem hq hq

end Arche.Lessons.Next.N11Centres.TwoDiagonals

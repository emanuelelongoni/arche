import Arche.Lessons.Physics.Collisions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Set.Card
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FromABoat.Claim7

open Arche.Lessons.Physics.Collisions
open scoped RealInnerProductSpace

/-! ## The rule -/

/-- What happens next to the velocities `(V, v)` of the large body (mass `M`) and the small one (mass
`m`). If `v > V`, the two collide and both velocities are reflected in the common one. If `v ≤ V` and
`v < 0`, the small one meets the wall and `v` becomes `-v`. If `0 ≤ v ≤ V`, there is no further
collision. -/
noncomputable def next (M m : ℝ) (s : ℝ × ℝ) : Option (ℝ × ℝ) :=
  if s.1 < s.2 then
    some (2 * common M m s.1 s.2 - s.1, 2 * common M m s.1 s.2 - s.2)
  else if s.2 < 0 then some (s.1, -s.2) else none

/-- The velocities after `n` collisions, if so many take place. The beginning is `V = -1`, `v = 0`. -/
noncomputable def after (M m : ℝ) : ℕ → Option (ℝ × ℝ)
  | 0 => some (-1, 0)
  | n + 1 => (after M m n).bind (next M m)

/-- The `n`-th collision takes place. -/
def TakesPlace (M m : ℝ) (n : ℕ) : Prop := 1 ≤ n ∧ (after M m n).isSome

/-! ## The picture in the plane -/

/-- The point `(√M V, √m v)`. -/
noncomputable def point (M m : ℝ) (s : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[√M * s.1, √m * s.2]

/-- The unit vector with the angle `θ` to the first axis. -/
noncomputable def dir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]

/-- The angle `θ = arctan √(m/M)`. -/
noncomputable def angle (M m : ℝ) : ℝ := Real.arctan √(m / M)

/-- The reflection in the line of the angle `θ`, in coordinates. -/
theorem reflection_dir (θ x y : ℝ) :
    (ℝ ∙ dir θ).reflection !₂[x, y] =
      !₂[2 * (Real.cos θ * x + Real.sin θ * y) * Real.cos θ - x,
        2 * (Real.cos θ * x + Real.sin θ * y) * Real.sin θ - y] := by
  have hn : ‖dir θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dir, Fin.sum_univ_two]
  have hi : ⟪dir θ, !₂[x, y]⟫ = Real.cos θ * x + Real.sin θ * y := by
    simp [dir, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [Submodule.reflection_singleton_apply, hi]
  simp only [RCLike.ofReal_real_eq_id, id_eq, hn, div_one]
  ext i
  fin_cases i <;> simp [dir] <;> ring

section Angle

variable {M m : ℝ}

/-- `√M` and `√m` are `ρ cos θ` and `ρ sin θ` with `ρ = √(M + m)`, and `0 < θ < π/2`. -/
theorem polar (hM : 0 < M) (hm : 0 < m) :
    √M = √(M + m) * Real.cos (angle M m) ∧ √m = √(M + m) * Real.sin (angle M m) ∧
      0 < angle M m ∧ angle M m < Real.pi / 2 := by
  have a : 0 < √M := Real.sqrt_pos.2 hM
  have h1 : √(1 + √(m / M) ^ 2) = √(M + m) / √M := by
    rw [Real.sq_sqrt (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1; field_simp
  have r : 0 < √(M + m) := Real.sqrt_pos.2 (by positivity)
  refine ⟨?_, ?_, Real.arctan_pos.2 (Real.sqrt_pos.2 (by positivity)), Real.arctan_lt_pi_div_two _⟩
  · rw [angle, Real.cos_arctan, h1]; field_simp
  · rw [angle, Real.sin_arctan, h1, Real.sqrt_div hm.le]; field_simp

/-- A collision of the two bodies, in the coordinates `(√M V, √m v)`. -/
theorem collide_coord (hM : 0 < M) (hm : 0 < m) (V v : ℝ) :
    let θ := angle M m
    let k := Real.cos θ * (√M * V) + Real.sin θ * (√m * v)
    √M * (2 * common M m V v - V) = 2 * k * Real.cos θ - √M * V ∧
      √m * (2 * common M m V v - v) = 2 * k * Real.sin θ - √m * v := by
  intro θ k
  obtain ⟨e1, e2, -, -⟩ := polar hM hm
  have r : 0 < √(M + m) := Real.sqrt_pos.2 (by positivity)
  have hc := common_mul hM hm V v
  have sM := Real.sq_sqrt hM.le
  have sm := Real.sq_sqrt hm.le
  have sr := Real.sq_sqrt (show 0 ≤ M + m by positivity)
  have hk : √(M + m) * common M m V v = k := by
    refine mul_left_cancel₀ r.ne' ?_
    calc √(M + m) * (√(M + m) * common M m V v) = √(M + m) ^ 2 * common M m V v := by ring
      _ = √M ^ 2 * V + √m ^ 2 * v := by rw [sr, hc, sM, sm]
      _ = √(M + m) * k := by
        simp only [k, θ]
        linear_combination √M * V * e1 + √m * v * e2
  constructor
  · rw [← hk]; linear_combination 2 * common M m V v * e1
  · rw [← hk]; linear_combination 2 * common M m V v * e2

/-! ## Following the point -/

/-- The point has the angle `φ` on the circle with the radius `√M`. -/
def Has (M m : ℝ) (s : ℝ × ℝ) (φ : ℝ) : Prop :=
  √M * s.1 = √M * Real.cos φ ∧ √m * s.2 = √M * Real.sin φ

/-- `v > V` says that the angle from the line to the point has a positive sine. -/
theorem lt_iff (hM : 0 < M) (hm : 0 < m) {s : ℝ × ℝ} {φ : ℝ} (h : Has M m s φ) :
    s.1 < s.2 ↔ 0 < Real.sin (φ - angle M m) := by
  obtain ⟨e1, e2, -, -⟩ := polar hM hm
  have a : 0 < √M := Real.sqrt_pos.2 hM
  have b : 0 < √m := Real.sqrt_pos.2 hm
  have r : 0 < √(M + m) := Real.sqrt_pos.2 (by positivity)
  have key : √M * √m * (s.2 - s.1) = √M * √(M + m) * Real.sin (φ - angle M m) := by
    rw [Real.sin_sub]
    linear_combination √M * h.2 - √m * h.1 + √M * Real.sin φ * e1 - √M * Real.cos φ * e2
  rw [← sub_pos, ← mul_pos_iff_of_pos_left (mul_pos a b), key,
    mul_pos_iff_of_pos_left (mul_pos a r)]

/-- `v < 0` says that the point lies below the axis. -/
theorem neg_iff (hM : 0 < M) (hm : 0 < m) {s : ℝ × ℝ} {φ : ℝ} (h : Has M m s φ) :
    s.2 < 0 ↔ Real.sin φ < 0 := by
  have a : 0 < √M := Real.sqrt_pos.2 hM
  have b : 0 < √m := Real.sqrt_pos.2 hm
  constructor <;> intro hs
  · have := h.2 ▸ mul_neg_of_pos_of_neg b hs
    exact neg_of_mul_neg_right this a.le
  · have := h.2.symm ▸ mul_neg_of_pos_of_neg a hs
    exact neg_of_mul_neg_right this b.le

/-- A collision of the bodies takes the angle `φ` to `2θ - φ`. -/
theorem has_collide (hM : 0 < M) (hm : 0 < m) {s : ℝ × ℝ} {φ : ℝ} (h : Has M m s φ) :
    Has M m (2 * common M m s.1 s.2 - s.1, 2 * common M m s.1 s.2 - s.2)
      (2 * angle M m - φ) := by
  obtain ⟨c1, c2⟩ := collide_coord hM hm s.1 s.2
  have t := Real.sin_sq_add_cos_sq (angle M m)
  constructor
  · rw [c1, h.1, h.2, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]; ring
  · rw [c2, h.1, h.2, Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul]
    linear_combination 2 * √M * Real.sin φ * t

/-- The angle after `k` collisions: `π - kθ` for even `k` and `(k + 1)θ - π` for odd `k`. -/
noncomputable def turned (θ : ℝ) (k : ℕ) : ℝ :=
  if Even k then Real.pi - k * θ else (k + 1) * θ - Real.pi

/-- One step: from the angle after `k` collisions, with `kθ < π`, there is a next collision exactly if
`(k + 1)θ < π`, and it leads to the next angle. -/
theorem step (hM : 0 < M) (hm : 0 < m) {k : ℕ} (hk : k * angle M m < Real.pi) {s : ℝ × ℝ}
    (h : Has M m s (turned (angle M m) k)) :
    ((k + 1) * angle M m < Real.pi →
      ∃ s', next M m s = some s' ∧ Has M m s' (turned (angle M m) (k + 1))) ∧
    (¬ (k + 1) * angle M m < Real.pi → next M m s = none) := by
  obtain ⟨-, -, t0, t1⟩ := polar hM hm
  have l1 := lt_iff hM hm h
  have l2 := neg_iff hM hm h
  have kt : 0 ≤ k * angle M m := by positivity
  set θ := angle M m with hθ
  by_cases e : Even k
  · have e' : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using e
    rw [turned, ite_eq_left e] at h l1 l2
    constructor
    · intro hn
      have : s.1 < s.2 := l1.2 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      refine ⟨_, by rw [next, ite_eq_left this], ?_⟩
      have h' := has_collide hM hm h
      rw [turned, ite_eq_right e']
      rwa [← hθ, show 2 * θ - (Real.pi - k * θ) = ((k + 1 : ℕ) + 1) * θ - Real.pi by
        push_cast; ring] at h'
    · intro hn
      have n1 : ¬ s.1 < s.2 := fun hs =>
        absurd (l1.1 hs) (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)))
      have n2 : ¬ s.2 < 0 := fun hs =>
        absurd (l2.1 hs) (not_lt.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
      rw [next, ite_eq_right n1, ite_eq_right n2]
  · have e' : Even (k + 1) := by simpa [Nat.even_add_one] using e
    rw [turned, ite_eq_right e] at h l1 l2
    have n1 : ¬ s.1 < s.2 := fun hs =>
      absurd (l1.1 hs) (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)))
    constructor
    · intro hn
      have : s.2 < 0 := l2.2 (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
      refine ⟨_, by rw [next, ite_eq_right n1, ite_eq_left this], ?_⟩
      rw [turned, ite_eq_left e']
      push_cast
      rw [show Real.pi - (k + 1) * θ = -((k + 1) * θ - Real.pi) by ring]
      refine ⟨by rw [Real.cos_neg]; exact h.1, ?_⟩
      rw [Real.sin_neg]
      linear_combination -h.2
    · intro hn
      have n2 : ¬ s.2 < 0 := fun hs =>
        absurd (l2.1 hs) (not_lt.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
      rw [next, ite_eq_right n1, ite_eq_right n2]

/-- After `k` collisions the point has the angle `turned θ k`, as long as `kθ < π`; for `kθ ≥ π` there
are not so many collisions. -/
theorem follow (hM : 0 < M) (hm : 0 < m) (k : ℕ) :
    (k * angle M m < Real.pi →
      ∃ s, after M m k = some s ∧ Has M m s (turned (angle M m) k)) ∧
    (¬ k * angle M m < Real.pi → after M m k = none) := by
  obtain ⟨-, -, t0, -⟩ := polar hM hm
  induction k with
  | zero =>
    refine ⟨fun _ => ⟨(-1, 0), rfl, ?_⟩, fun h => absurd (by simpa using Real.pi_pos) h⟩
    constructor <;> simp [turned]
  | succ k ih =>
    rw [Nat.cast_succ]
    by_cases hk : k * angle M m < Real.pi
    · obtain ⟨s, hs, h⟩ := ih.1 hk
      have := step hM hm hk h
      simpa only [after, hs, Option.bind_some] using this
    · refine ⟨fun h => absurd (by linarith) hk, fun _ => ?_⟩
      rw [after, ih.2 hk, Option.bind_none]

theorem takesPlace_iff (hM : 0 < M) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    TakesPlace M m n ↔ n * angle M m < Real.pi := by
  by_cases h : n * angle M m < Real.pi
  · obtain ⟨s, hs, -⟩ := (follow hM hm n).1 h
    simp [TakesPlace, hn, hs, h]
  · simp [TakesPlace, hn, (follow hM hm n).2 h, h]

/-- If `Nθ < π ≤ (N + 1)θ`, there are exactly `N` collisions. -/
theorem count (hM : 0 < M) (hm : 0 < m) {N : ℕ} (h1 : N * angle M m < Real.pi)
    (h2 : Real.pi ≤ (N + 1) * angle M m) : {n | TakesPlace M m n} = Set.Icc 1 N := by
  obtain ⟨-, -, t0, -⟩ := polar hM hm
  ext n
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    have h3 := (takesPlace_iff hM hm h.1).1 h
    by_contra hc
    have : ((N + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (by omega)
    push_cast at this
    nlinarith
  · rintro ⟨hn, hN⟩
    refine (takesPlace_iff hM hm hn).2 ?_
    have : (n : ℝ) ≤ N := Nat.cast_le.2 hN
    nlinarith

end Angle

/-- Claim m7, for all masses `m, M > 0`, with `θ = arctan √(m/M)`. In the plane with the point
`(√M V, √m v)` a collision of the two bodies is the orthogonal reflection in the line of the angle `θ`, and
a collision with the wall the reflection in the first axis; this holds for all velocities. The `n`-th
collision (`n ≥ 1`) takes place exactly if `nθ < π`. For `M = m` the collisions that take place are those
with the numbers `1` to `3`, for `M = 100 m` those with the numbers `1` to `31`; so there are `3` and `31`
of them. -/
theorem certificate :
    (∀ M m : ℝ, 0 < M → 0 < m →
      (∀ V v : ℝ, point M m (2 * common M m V v - V, 2 * common M m V v - v) =
        (ℝ ∙ dir (angle M m)).reflection (point M m (V, v))) ∧
      (∀ V v : ℝ, point M m (V, -v) = (ℝ ∙ dir 0).reflection (point M m (V, v))) ∧
      ∀ n : ℕ, 1 ≤ n → (TakesPlace M m n ↔ n * angle M m < Real.pi)) ∧
    (∀ m : ℝ, 0 < m → {n | TakesPlace m m n} = Set.Icc 1 3 ∧
      {n | TakesPlace m m n}.ncard = 3) ∧
    (∀ m : ℝ, 0 < m → {n | TakesPlace (100 * m) m n} = Set.Icc 1 31 ∧
      {n | TakesPlace (100 * m) m n}.ncard = 31) := by
  have p0 := Real.pi_gt_d4
  have p1 := Real.pi_lt_d4
  refine ⟨fun M m hM hm => ⟨fun V v => ?_, fun V v => ?_, fun n => takesPlace_iff hM hm⟩,
    fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨c1, c2⟩ := collide_coord hM hm V v
    rw [point, point, reflection_dir]
    simp only [c1, c2]
  · rw [point, point, reflection_dir]
    simp only [Real.cos_zero, Real.sin_zero]
    congr 1
    ext i
    fin_cases i <;> simp; ring
  · have ha : angle m m = Real.pi / 4 := by
      rw [angle, div_self hm.ne', Real.sqrt_one, Real.arctan_one]
    have h := count hm hm (N := 3) (by rw [ha]; push_cast; linarith)
      (by rw [ha]; push_cast; linarith)
    exact ⟨h, by rw [h, ← Finset.coe_Icc, Set.ncard_coe_finset]; rfl⟩
  · have ha : angle (100 * m) m = Real.arctan (1 / 10) := by
      rw [angle, show m / (100 * m) = (1 / 10) ^ 2 by field_simp; norm_num,
        Real.sqrt_sq (by norm_num)]
    have up : Real.arctan (1 / 10) < 1 / 10 := Real.arctan_lt_self (by norm_num)
    have low : 0.0982 < Real.arctan (1 / 10) := by
      have hs := Real.sin_lt (x := 0.0982) (by norm_num)
      have hc := Real.one_sub_sq_div_two_le_cos (x := 0.0982)
      have hc' : 0.995 < Real.cos 0.0982 := lt_of_lt_of_le (by norm_num) hc
      rw [← Real.arctan_tan (x := 0.0982) (by linarith) (by linarith)]
      refine Real.arctan_strictMono ?_
      rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith)]
      linarith
    have h := count (M := 100 * m) (by positivity) hm (N := 31) (by rw [ha]; push_cast; linarith)
      (by rw [ha]; push_cast; linarith)
    exact ⟨h, by rw [h, ← Finset.coe_Icc, Set.ncard_coe_finset]; rfl⟩

end Arche.Developments.FromABoat.Claim7

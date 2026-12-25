import Arche.Lessons.First.L2Volume.Plane
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit false

namespace Arche.Drills.Items.TwoSquares

/-!
Certificates for the drills of `library/drills/dev.lin.det.sign.two-squares.yaml`.

The vector `(a, b)` of the real plane is `![a, b]`. `Stretching D` and `Sliding D` are the two rules
of the drills, for all vectors and all scalars; they and the theorem `plane`, that they determine `D`
up to a factor, come from `Arche.Lessons.First.L2Volume.Plane`.
-/

open Module MeasureTheory
open Arche.Lessons.First.L2Volume.Plane (Stretching Sliding plane)

/-- The real plane. -/
abbrev Plane := Fin 2 → ℝ

/-- The two rules give `ad - bc`, times the value at `(1, 0), (0, 1)`. -/
lemma formula {D : Plane → Plane → ℝ} (ha : Stretching D) (hb : Sliding D) (a b c d : ℝ) :
    D ![a, b] ![c, d] = (a * d - b * c) * D ![1, 0] ![0, 1] := by
  have h := (plane (Pi.basisFun ℝ (Fin 2)) D ha hb).1 a b c d
  have e0 : Pi.basisFun ℝ (Fin 2) 0 = ![1, 0] := by ext i; fin_cases i <;> simp
  have e1 : Pi.basisFun ℝ (Fin 2) 1 = ![0, 1] := by ext i; fin_cases i <;> simp
  rw [e0, e1] at h
  simpa using h

/-- The function `ad - bc`, which is linear in each of the two vectors. -/
def signed : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => v 0 * w 1 - v 1 * w 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma signed_apply (v w : Plane) : signed v w = v 0 * w 1 - v 1 * w 0 := rfl

lemma signed_alt : signed.IsAlt := fun v => by rw [signed_apply]; ring

/-- A function that is linear in each vector and `0` for equal vectors satisfies the two rules. -/
lemma rules {D : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ} (h : D.IsAlt) :
    Stretching (fun v w => D v w) ∧ Sliding (fun v w => D v w) :=
  ⟨fun v w c => by simp, fun v w c => by simp [h v, h w]⟩

/-! ### Slide and stretch -/

/-- Drill `dev.lin.det.sign.two-squares/three-values`. If `D` satisfies the two rules and
`D((1,0),(0,1)) = 1`, then the three values are `5`, `-5` and `0`. The other parts are the
explanation: the formula `ad - bc`; the sign changes if two vectors change places; one slide makes
the second vector `(6, 3)` equal to `0`, and then the value is `0`. The last part says that there is
such a `D`. -/
theorem three_values :
    (∀ D : Plane → Plane → ℝ, Stretching D → Sliding D → D ![1, 0] ![0, 1] = 1 →
      (D ![2, 1] ![1, 3] = 5 ∧ D ![1, 3] ![2, 1] = -5 ∧ D ![2, 1] ![6, 3] = 0) ∧
      (∀ a b c d : ℝ, D ![a, b] ![c, d] = a * d - b * c) ∧
      (∀ v w, D w v = -D v w) ∧
      (![6, 3] : Plane) = (3 : ℝ) • ![2, 1] ∧ (![6, 3] : Plane) + (-3 : ℝ) • ![2, 1] = 0 ∧
      D ![2, 1] ![6, 3] = D ![2, 1] 0 ∧ ∀ v, D v 0 = 0) ∧
    ∃ D : Plane → Plane → ℝ, Stretching D ∧ Sliding D ∧ D ![1, 0] ![0, 1] = 1 := by
  refine ⟨fun D ha hb h1 => ?_, fun v w => signed v w, (rules signed_alt).1, (rules signed_alt).2,
    by simp [signed_apply]⟩
  have f (a b c d : ℝ) : D ![a, b] ![c, d] = a * d - b * c := by rw [formula ha hb, h1, mul_one]
  have s : (![6, 3] : Plane) + (-3 : ℝ) • ![2, 1] = 0 := by
    ext i; fin_cases i <;> norm_num
  refine ⟨⟨by rw [f]; norm_num, by rw [f]; norm_num, by rw [f]; norm_num⟩, f,
    (plane (Pi.basisFun ℝ (Fin 2)) D ha hb).2.2.2.2.2.2, ?_, s, ?_, fun v => ?_⟩
  · ext i; fin_cases i <;> norm_num
  · rw [← (hb ![2, 1] ![6, 3] (-3)).1, s]
  · simpa using (ha v 0 0).2

/-- Drill `dev.lin.det.sign.two-squares/same-value`. For every `D` with the two rules and all `v`, `w`
the first, the third and the fourth value are `D(v, w)`. The second and the last are not, for some such
`D` and some `v`, `w`. The last part is the explanation: the second value is `-D(v, w)` and the last is
`-D(v, w) + D(w, v) = -2 D(v, w)`, so each of them is `D(v, w)` only if `D(v, w) = 0`. -/
theorem same_value :
    (∀ D : Plane → Plane → ℝ, Stretching D → Sliding D → ∀ v w, D (v + w) w = D v w) ∧
    (¬ ∀ D : Plane → Plane → ℝ, Stretching D → Sliding D → ∀ v w, D w v = D v w) ∧
    (∀ D : Plane → Plane → ℝ, Stretching D → Sliding D →
      ∀ v w, D ((2 : ℝ) • v) ((1 / 2 : ℝ) • w) = D v w) ∧
    (∀ D : Plane → Plane → ℝ, Stretching D → Sliding D → ∀ v w, D (-w) v = D v w) ∧
    (¬ ∀ D : Plane → Plane → ℝ, Stretching D → Sliding D → ∀ v w, D (v + w) (v - w) = D v w) ∧
    ∀ D : Plane → Plane → ℝ, Stretching D → Sliding D → ∀ v w,
      D w v = -D v w ∧ D (-w) v = -D w v ∧
      D (v + w) (v - w) = -D v w + D w v ∧ D (v + w) (v - w) = -2 * D v w ∧
      (D w v = D v w ↔ D v w = 0) ∧ (D (v + w) (v - w) = D v w ↔ D v w = 0) := by
  have key : ∀ D : Plane → Plane → ℝ, Stretching D → Sliding D → ∀ v w,
      D w v = -D v w ∧ D (-w) v = -D w v ∧
      D (v + w) (v - w) = -D v w + D w v ∧ D (v + w) (v - w) = -2 * D v w ∧
      (D w v = D v w ↔ D v w = 0) ∧ (D (v + w) (v - w) = D v w ↔ D v w = 0) := by
    intro D ha hb v w
    obtain ⟨-, addl, -, addr, -, self, swap⟩ := plane (Pi.basisFun ℝ (Fin 2)) D ha hb
    have negl (x y : Plane) : D (-x) y = -D x y := by simpa using (ha x y (-1)).1
    have negr (x y : Plane) : D x (-y) = -D x y := by simpa using (ha x y (-1)).2
    have h1 := swap v w
    have h2 : D (v + w) (v - w) = -D v w + D w v := by
      rw [sub_eq_add_neg, addl, addr, addr, negr, negr, self, self]; ring
    refine ⟨h1, negl w v, h2, by rw [h2, h1]; ring, ?_, ?_⟩
    · rw [h1]; constructor <;> intro h <;> linarith
    · rw [h2, h1]; constructor <;> intro h <;> linarith
  have one : signed ![1, 0] ![0, 1] ≠ 0 := by simp [signed_apply]
  obtain ⟨ha, hb⟩ := rules signed_alt
  refine ⟨fun D _ hb v w => by simpa using (hb v w 1).2, fun h => ?_, fun D ha _ v w => ?_,
    fun D ha hb v w => ?_, fun h => ?_, key⟩
  · exact one ((key _ ha hb ![1, 0] ![0, 1]).2.2.2.2.1.1 (h _ ha hb _ _))
  · rw [(ha _ _ _).1, (ha _ _ _).2]; ring
  · obtain ⟨h1, h2, -⟩ := key D ha hb v w
    rw [h2, h1, neg_neg]
  · exact one ((key _ ha hb ![1, 0] ![0, 1]).2.2.2.2.2.1 (h _ ha hb _ _))

/-! ### Another unit -/

/-- Drill `dev.lin.det.sign.two-squares/change-of-unit`. An area with a sign is a function `D` of two
vectors that is linear in each of them and `0` for equal vectors (`IsAlt`). If `D` is the area with the
unit `(1,0), (0,1)` and `D'` the one with the unit `(1,1), (1,3)`, then the two numbers are `2` and
`3`. The next lines are the explanation: `D' = D/2` and `D((6,0),(0,1)) = 6`. The second part says that
two sides `u`, `u'` can be chosen as the unit exactly if they are linearly independent, and that the
area is then determined; so `D` and `D'` exist. The last part says that linearity in each side is not
enough: without the value `0` for equal sides the first number need not be `2`. -/
theorem change_of_unit :
    (∀ D D' : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ, D.IsAlt → D'.IsAlt →
      D ![1, 0] ![0, 1] = 1 → D' ![1, 1] ![1, 3] = 1 →
      (D ![1, 1] ![1, 3] = 2 ∧ D' ![6, 0] ![0, 1] = 3) ∧
      D' = (1 / 2 : ℝ) • D ∧ D ![6, 0] ![0, 1] = 6) ∧
    (∀ u u' : Plane, (LinearIndependent ℝ ![u, u'] ↔
        ∃ D : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ, D.IsAlt ∧ D u u' = 1) ∧
      ∀ D D' : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ, D.IsAlt → D'.IsAlt →
        D u u' = 1 → D' u u' = 1 → D = D') ∧
    LinearIndependent ℝ ![(![1, 0] : Plane), ![0, 1]] ∧
    LinearIndependent ℝ ![(![1, 1] : Plane), ![1, 3]] ∧
    ∃ B : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ, B ![1, 0] ![0, 1] = 1 ∧ B ![1, 1] ![1, 3] ≠ 2 := by
  -- every area is a multiple of `signed`
  have mult (D : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ) (h : D.IsAlt) (v w : Plane) :
      D v w = signed v w * D ![1, 0] ![0, 1] := by
    have := formula (rules h).1 (rules h).2 (v 0) (v 1) (w 0) (w 1)
    have e (x : Plane) : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    simp only [e] at this
    exact this
  have ind (u u' : Plane) : LinearIndependent ℝ ![u, u'] ↔ signed u u' ≠ 0 := by
    have := Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of ![u, u'])
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero] at this
    exact this
  refine ⟨fun D D' h h' h1 h2 => ?_, fun u u' => ⟨?_, fun D D' h h' h1 h2 => ?_⟩, ?_, ?_, ?_⟩
  · have a := mult D h ![1, 1] ![1, 3]
    have b := mult D h ![6, 0] ![0, 1]
    have c := mult D' h' ![1, 1] ![1, 3]
    have d := mult D' h' ![6, 0] ![0, 1]
    simp only [signed_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at a b c d
    have k : D' ![1, 0] ![0, 1] = 1 / 2 := by linarith
    refine ⟨⟨by linarith, by linarith⟩, ?_, by linarith⟩
    refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, mult D' h', mult D h, h1, k, smul_eq_mul]
    ring
  · rw [ind]
    refine ⟨fun h => ⟨(signed u u')⁻¹ • signed, fun v => ?_, ?_⟩, ?_⟩
    · simp [signed_alt v]
    · simp [h]
    · rintro ⟨D, h, h1⟩ h0
      rw [mult D h, h0, zero_mul] at h1
      exact zero_ne_one h1
  · rw [mult D h] at h1
    rw [mult D' h'] at h2
    have k := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)
    exact LinearMap.ext fun v => LinearMap.ext fun w => by rw [mult D h, mult D' h', k]
  · rw [ind]; norm_num [signed_apply]
  · rw [ind]; norm_num [signed_apply]
  · refine ⟨LinearMap.mk₂ ℝ (fun v w => v 0 * w 1)
      (fun _ _ _ => by simp only [Pi.add_apply]; ring)
      (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ => by simp only [Pi.add_apply]; ring)
      (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring), ?_, ?_⟩ <;>
    norm_num [LinearMap.mk₂_apply]

/-! ### With and without sign -/

/-- The usual area, without a sign, of the parallelogram with the sides `v` and `w`, that is of the
set of all `s v + t w` with `s` and `t` from `0` to `1`: its Lebesgue measure. -/
noncomputable def area (v w : Plane) : ℝ := volume.real (parallelepiped ℝ ![v, w])

/-- The usual area is `ad - bc` without its sign. -/
lemma area_eq (v w : Plane) : area v w = |signed v w| := by
  have h := Measure.addHaar_parallelepiped (Pi.basisFun ℝ (Fin 2)) ![v, w]
  rw [Basis.addHaar_def, Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi] at h
  rw [area, measureReal_def, h, ENNReal.toReal_ofReal (abs_nonneg _), Basis.det_apply,
    Matrix.det_fin_two, signed_apply]
  simp [Basis.toMatrix_apply, mul_comm]

/-- Drill `dev.lin.det.sign.two-squares/three-areas`. The three usual areas are `6`, `2` and `4`. The
other parts are the explanation: the parallelogram is the set of all `s v + t w` with `s`, `t` from
`0` to `1`; over the base `(b, 0)` the area is base times height, here with the base `2` and the
heights `3`, `1` and `2`; the line of `v` consists of the vectors with second coordinate `0`, and
`w` and `w'` lie on different sides of it; and with signs the areas are `6`, `-2` and their sum `4`. -/
theorem three_areas :
    let v : Plane := ![2, 0]
    let w : Plane := ![1, 3]
    let w' : Plane := ![4, -1]
    (area v w = 6 ∧ area v w' = 2 ∧ area v (w + w') = 4) ∧
    (∀ x y : Plane, parallelepiped ℝ ![x, y] =
      {p | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, p = s • x + t • y}) ∧
    (∀ b x h : ℝ, area ![b, 0] ![x, h] = |b| * |h|) ∧
    (|v 0| = 2 ∧ |w 1| = 3 ∧ |w' 1| = 1 ∧ w + w' = ![5, 2] ∧ |(w + w') 1| = 2) ∧
    (∀ p : Plane, p ∈ Submodule.span ℝ {v} ↔ p 1 = 0) ∧ 0 < w 1 ∧ w' 1 < 0 ∧
    signed v w = 6 ∧ signed v w' = -2 ∧ signed v (w + w') = signed v w + signed v w' ∧
    (6 : ℝ) - 2 = 4 := by
  intro v w w'
  have s : w + w' = ![5, 2] := by ext i; fin_cases i <;> norm_num [w, w']
  refine ⟨⟨?_, ?_, ?_⟩, fun x y => ?_, fun b x h => ?_, ⟨?_, ?_, ?_, s, ?_⟩, fun p => ?_, ?_, ?_,
    ?_, ?_, map_add _ _ _, by norm_num⟩
  · norm_num [area_eq, signed_apply, v, w]
  · norm_num [area_eq, signed_apply, v, w']
  · rw [s]; norm_num [area_eq, signed_apply, v]
  · ext p
    rw [mem_parallelepiped_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t 0, ⟨ht.1 0, ht.2 0⟩, t 1, ⟨ht.1 1, ht.2 1⟩, by simp [Fin.sum_univ_two]⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨![a, b], ⟨fun i => ?_, fun i => ?_⟩, by simp [Fin.sum_univ_two]⟩ <;>
        fin_cases i <;> simp [ha.1, ha.2, hb.1, hb.2]
  · simp [area_eq, signed_apply, abs_mul]
  · norm_num [v]
  · norm_num [w]
  · norm_num [w']
  · rw [s]; norm_num
  · rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      simp [v]
    · intro h
      refine ⟨p 0 / 2, ?_⟩
      ext i; fin_cases i <;> simp [v, h]
  · norm_num [w]
  · norm_num [w']
  · norm_num [signed_apply, v, w]
  · norm_num [signed_apply, v, w']

/-- Drill `dev.lin.det.sign.two-squares/zero-for-equal`. No: over a field `K` with two elements a
function that is linear in each of two vectors and has `f(v, w) = f(w, v)` need not have `f(v, v) = 0`.
The other parts are the explanation: `f(x, y) = xy` on `K` itself is linear in each vector and
symmetric, with `f(1, 1) = 1`; `-1 = 1` in `K`; and so, for all such `f`, an exchange that changes the
sign changes nothing. -/
theorem zero_for_equal.{u} {K : Type u} [Field K] (hK : Nat.card K = 2) :
    (¬ ∀ (V : Type u) [AddCommGroup V] [Module K V] (f : V →ₗ[K] V →ₗ[K] K),
      (∀ v w, f v w = f w v) → ∀ v, f v v = 0) ∧
    (∃ f : K →ₗ[K] K →ₗ[K] K, (∀ x y, f x y = x * y) ∧ (∀ x y, f x y = f y x) ∧ f 1 1 = 1) ∧
    (-1 : K) = 1 ∧
    ∀ {V : Type*} [AddCommGroup V] [Module K V] (f : V →ₗ[K] V →ₗ[K] K) (v w : V),
      -f v w = f v w ∧ (f v w = -f w v ↔ f v w = f w v) := by
  have two : (2 : K) = 0 := by
    have := Nat.finite_of_card_ne_zero (α := K) (by omega)
    have := Fintype.ofFinite K
    have h := Nat.cast_card_eq_zero K
    rwa [← Nat.card_eq_fintype_card, hK, Nat.cast_ofNat] at h
  have neg (x : K) : -x = x := by linear_combination -x * two
  have ex : ∃ f : K →ₗ[K] K →ₗ[K] K,
      (∀ x y, f x y = x * y) ∧ (∀ x y, f x y = f y x) ∧ f 1 1 = 1 :=
    ⟨LinearMap.mul K K, fun _ _ => rfl, fun x y => mul_comm x y, mul_one 1⟩
  refine ⟨fun h => ?_, ex, neg 1, fun f v w => ⟨neg _, by rw [neg]⟩⟩
  obtain ⟨f, -, hs, h1⟩ := ex
  exact one_ne_zero (h1.symm.trans (h K f hs 1))

end Arche.Drills.Items.TwoSquares

import Arche.Lessons.Next.N1Cancel.OneShift
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.PowerSeries.Basic

set_option autoImplicit false

namespace Arche.Drills.Items.TheLostConstant

/-!
Certificates for the drills of
`library/drills/dev.ring.cancel.one-shift.the-lost-constant.yaml`.

A ring here is any ring with `1`, commutative or not, and `1 + 1 = 0` is allowed. In a product of
maps the map on the right acts first. The maps `D` (the derivative) and `J` (the integral from `0`)
on the real polynomials come from the certificate of `ring.cancel.eg-calculus`; that they are these
maps is `D_eval` here and `J_eval` there.
-/

open Polynomial Arche.Lessons.Next.N1Cancel Arche.Lessons.Next.N1Cancel.OneSided

/-- `D f` is the derivative of `f` as a function. -/
theorem D_eval (f : ℝ[X]) (x : ℝ) : (D f).eval x = deriv (fun t => f.eval t) x :=
  (calculus.1) f x

/-- An element that has a right inverse and is not a unit has infinitely many right inverses. -/
theorem infinite_of_not_isUnit {R : Type*} [Ring R] {a b : R} (hab : a * b = 1)
    (ha : ¬ IsUnit a) : {x : R | a * x = 1}.Infinite :=
  infinite hab fun hba => ha ⟨⟨a, b, hab, hba⟩, rfl⟩

/-- An element that kills something other than `0` is not a unit. -/
theorem not_isUnit_of_kills {R : Type*} [Ring R] {a z : R} (h : a * z = 0) (hz : z ≠ 0) :
    ¬ IsUnit a :=
  fun ha => hz (ha.mul_right_eq_zero.1 h)

/-! ### Calculate with one rule -/

/-- `which-are-one`: if `a b = 1` and `b a ≠ 1`, then `a² b²`, `a b a b` and `a (b a) b` are `1`.
The products `a b² a` and `(b a)²` are both `b a`, so they are not `1`. The last part says that
there is such a pair: differentiation and integration of polynomials. -/
theorem which_are_one :
    (∀ (R : Type*) [Ring R] (a b : R), a * b = 1 → b * a ≠ 1 →
      a ^ 2 * b ^ 2 = 1 ∧ a * b ^ 2 * a ≠ 1 ∧ a * b * a * b = 1 ∧ a * (b * a) * b = 1 ∧
        (b * a) ^ 2 ≠ 1 ∧ a * b ^ 2 * a = b * a ∧ (b * a) ^ 2 = b * a) ∧
    (D * J = 1 ∧ J * D ≠ 1) := by
  refine ⟨fun R _ a b hab hba => ?_, D_mul_J, J_mul_D_ne_one⟩
  have h1 : a * b ^ 2 * a = b * a := by rw [pow_two, ← mul_assoc, hab, one_mul]
  have h2 : (b * a) ^ 2 = b * a := by
    rw [pow_two, mul_assoc, ← mul_assoc a, hab, one_mul]
  refine ⟨pow_mul_pow_eq_one 2 hab, ?_, ?_, ?_, ?_, h1, h2⟩
  · rwa [h1]
  · rw [hab, one_mul, hab]
  · rw [← mul_assoc, hab, one_mul, hab]
  · rwa [h2]

/-- `killed-by-e`: if `a b = 1`, `b a ≠ 1` and `e = 1 - b a`, then `a² e`, `e b²` and `e b a` are
`0`, and `e a`, `b e` and `b e a` are never `0`. The reasons: `a e = 0`, `e b = 0`, `e ≠ 0`, and
`e = (e a) b = a (b e) = a (b e a) b`. -/
theorem killed_by_e (R : Type*) [Ring R] (a b e : R) (hab : a * b = 1) (hba : b * a ≠ 1)
    (he : e = 1 - b * a) :
    a ^ 2 * e = 0 ∧ e * b ^ 2 = 0 ∧ e * a ≠ 0 ∧ b * e ≠ 0 ∧ e * b * a = 0 ∧ b * e * a ≠ 0 ∧
    (a * e = 0 ∧ e * b = 0 ∧ e ≠ 0) ∧
    (e = e * a * b ∧ e = a * (b * e) ∧ e = a * (b * e * a) * b) := by
  subst he
  have h1 := mul_defect hab
  have h2 := defect_mul hab
  have h3 := defect_ne_zero hba
  generalize 1 - b * a = e at h1 h2 h3 ⊢
  have r1 : e = e * a * b := by rw [mul_assoc, hab, mul_one]
  have r2 : e = a * (b * e) := by rw [← mul_assoc, hab, one_mul]
  have r3 : e = a * (b * e * a) * b := by
    rw [← mul_assoc a, ← r2, ← r1]
  refine ⟨?_, ?_, fun h => h3 ?_, fun h => h3 ?_, ?_, fun h => h3 ?_, ⟨h1, h2, h3⟩, r1, r2, r3⟩
  · rw [pow_two, mul_assoc, h1, mul_zero]
  · rw [pow_two, ← mul_assoc, h2, zero_mul]
  · rw [r1, h, zero_mul]
  · rw [r2, h, mul_zero]
  · rw [h2, zero_mul]
  · rw [r3, h, mul_zero, zero_mul]

/-- `J² D²` takes away the constant and the linear term. -/
theorem J_sq_D_sq (f : ℝ[X]) :
    f - (J ^ 2 * D ^ 2) f = C ((D f).eval 0) * X + C (f.eval 0) := by
  have h1 : (J ^ 2 * D ^ 2) f = J ((J * D) (D f)) := by
    simp only [pow_two, mul_apply_eq_comp]
  have h2 : J (C ((D f).eval 0)) = C ((D f).eval 0) * X := by
    have h := J_monomial 0 ((D f).eval 0)
    simpa [C_mul_X_eq_monomial] using h
  have h3 : J (D f) = f - C (f.eval 0) := J_mul_D f
  rw [h1, J_mul_D, map_sub, h2, h3]
  ring

/-- `three-orders`: for `f = 4 x³ + 2 x² + 7 x + 5` the values at `1` of `J D f`, `f - J² D² f` and
`D² J f` are `13`, `12` and `23`. The polynomials are `f - 5`, `7 x + 5` and
`D f = 12 x² + 4 x + 7`. In general `J D` takes away the constant and `J² D²` the constant and the
linear term. The first two lines say that `D` is the derivative and `J` the integral from `0`. -/
theorem three_orders :
    (∀ (f : ℝ[X]) (x : ℝ), (D f).eval x = deriv (fun t => f.eval t) x) ∧
    (∀ (f : ℝ[X]) (x : ℝ), (J f).eval x = ∫ t in (0 : ℝ)..x, f.eval t) ∧
    (∀ f : ℝ[X], f = 4 * X ^ 3 + 2 * X ^ 2 + 7 * X + 5 →
      (((J * D) f).eval 1 = 13 ∧ (f - (J ^ 2 * D ^ 2) f).eval 1 = 12 ∧
        ((D ^ 2 * J) f).eval 1 = 23) ∧
      ((J * D) f = f - 5 ∧ f.eval 1 = 18 ∧ f - (J ^ 2 * D ^ 2) f = 7 * X + 5 ∧
        (D ^ 2 * J) f = D f ∧ D f = 12 * X ^ 2 + 4 * X + 7)) ∧
    D * J = 1 ∧ (∀ f : ℝ[X], (J * D) f = f - C (f.eval 0)) ∧
    (∀ f : ℝ[X], f - (J ^ 2 * D ^ 2) f = C ((D f).eval 0) * X + C (f.eval 0)) := by
  refine ⟨D_eval, J_eval, ?_, D_mul_J, J_mul_D, J_sq_D_sq⟩
  rintro f rfl
  set f : ℝ[X] := 4 * X ^ 3 + 2 * X ^ 2 + 7 * X + 5 with hf
  have hD : D f = 12 * X ^ 2 + 4 * X + 7 := by
    have h : derivative f = C 4 * (C 3 * X ^ 2) + C 2 * (C 2 * X) + C 7 := by
      rw [hf]; simp [derivative_pow, map_ofNat C]
    change derivative f = _
    rw [h]
    simp only [map_ofNat]
    ring
  have h0 : f.eval 0 = 5 := by simp [hf]
  have h1 : (J * D) f = f - 5 := by rw [J_mul_D, h0, map_ofNat]
  have h2 : f - (J ^ 2 * D ^ 2) f = 7 * X + 5 := by
    rw [J_sq_D_sq, h0, hD]; simp [map_ofNat C]
  have h3 : (D ^ 2 * J) f = D f := by rw [pow_two, mul_assoc, D_mul_J, mul_one]
  have hv : f.eval 1 = 18 := by simp [hf]; norm_num
  refine ⟨⟨?_, ?_, ?_⟩, h1, hv, h2, h3, hD⟩
  · rw [h1, eval_sub, hv, eval_ofNat]; norm_num
  · rw [h2]; simp; norm_num
  · rw [h3, hD]; simp; norm_num

/-- The real sequences `x 0, x 1, x 2, …`. -/
abbrev Seq := ℕ → ℝ

/-- The sequence `t, x 0, x 1, x 2, …`: the number `t` is written in front of `x`. -/
def front (t : ℝ) (x : Seq) : Seq
  | 0 => t
  | n + 1 => x n

/-- Drop the first term. -/
def drop : Module.End ℝ Seq where
  toFun x n := x (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Write in front a number that depends linearly on the sequence. -/
def frontMap (l : Seq →ₗ[ℝ] ℝ) : Module.End ℝ Seq where
  toFun x := front (l x) x
  map_add' x y := by
    funext n
    cases n with
    | zero => exact map_add l x y
    | succ n => rfl
  map_smul' c x := by
    funext n
    cases n with
    | zero => exact map_smul l c x
    | succ n => rfl

theorem frontMap_apply (l : Seq →ₗ[ℝ] ℝ) (x : Seq) : frontMap l x = front (l x) x := rfl

/-- Write a `0` in front. -/
def prepend : Module.End ℝ Seq := frontMap 0

/-- `drop-and-prepend`: `b² a²` makes `0, 0, 3, 4, 5, …` out of `1, 2, 3, …`, and this is none of
the other three sequences. These are `a² b²`, `b²` and `a²` of the sequence. For every sequence the
first two terms are replaced by `0`. The term with the number `n` of `1, 2, 3, …` is `n + 1`, as
the numbers begin with `0`. -/
theorem drop_and_prepend :
    (∀ x : Seq, drop x = fun n => x (n + 1)) ∧ (∀ x : Seq, prepend x = front 0 x) ∧
    (∀ s : Seq, (s = fun n : ℕ => (n : ℝ) + 1) →
      (prepend ^ 2 * drop ^ 2) s = front 0 (front 0 fun n : ℕ => (n : ℝ) + 3) ∧
      (prepend ^ 2 * drop ^ 2) s ≠ s ∧
      (prepend ^ 2 * drop ^ 2) s ≠ front 0 (front 0 s) ∧
      ((prepend ^ 2 * drop ^ 2) s ≠ fun n : ℕ => (n : ℝ) + 3) ∧
      (drop ^ 2 * prepend ^ 2) s = s ∧ (prepend ^ 2) s = front 0 (front 0 s) ∧
      ((drop ^ 2) s = fun n : ℕ => (n : ℝ) + 3)) ∧
    (∀ x : Seq, (prepend ^ 2 * drop ^ 2) x = front 0 (front 0 fun n => x (n + 2))) := by
  have key : ∀ x : Seq, (prepend ^ 2 * drop ^ 2) x = front 0 (front 0 fun n => x (n + 2)) :=
    fun _ => rfl
  refine ⟨fun _ => rfl, fun _ => rfl, ?_, key⟩
  rintro s rfl
  have h3 : (fun n : ℕ => ((n + 2 : ℕ) : ℝ) + 1) = fun n : ℕ => (n : ℝ) + 3 := by
    funext n; push_cast; ring
  rw [key]
  refine ⟨by rw [h3], fun h => ?_, fun h => ?_, fun h => ?_, rfl, rfl, h3⟩
  · have := congrFun h 0
    norm_num [front] at this
  · have := congrFun h 2
    norm_num [front] at this
  · have := congrFun h 0
    norm_num [front] at this

/-! ### Which are inverses? -/

/-- The sum of the first two terms depends linearly on the sequence. -/
def firstTwo : Seq →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1
  map_add' x y := add_add_add_comm (x 0) (y 0) (x 1) (y 1)
  map_smul' c x := (mul_add c (x 0) (x 1)).symm

/-- `sequence-inverses`: the rules that write `0`, `x₀` or `x₀ + x₁` in front of `x₀, x₁, x₂, …` are
linear maps `c` with `a c = 1`. The rule that writes `5` in front is no linear map, although `a`
undoes it; it does not send the sequence of zeros to itself. The rule `0, x₁, x₂, …` is a linear
map `c`, but `a c ≠ 1`. In general the right inverses of `a` are exactly the rules that write in
front a number that depends linearly on the sequence. -/
theorem sequence_inverses :
    (∃ c : Module.End ℝ Seq, (∀ x, c x = front 0 x) ∧ drop * c = 1) ∧
    (∃ c : Module.End ℝ Seq, (∀ x, c x = front (x 0) x) ∧ drop * c = 1) ∧
    ((¬ ∃ c : Module.End ℝ Seq, ∀ x, c x = front 5 x) ∧ (∀ x, drop (front 5 x) = x) ∧
      front 5 0 ≠ 0) ∧
    (∃ c : Module.End ℝ Seq, (∀ x, c x = front (x 0 + x 1) x) ∧ drop * c = 1) ∧
    (∃ c : Module.End ℝ Seq, (∀ x, c x = front 0 fun n => x (n + 1)) ∧ drop * c ≠ 1) ∧
    (∀ c : Module.End ℝ Seq, drop * c = 1 ↔
      ∃ l : Seq →ₗ[ℝ] ℝ, ∀ x, c x = front (l x) x) ∧
    (∀ c : Module.End ℝ Seq, drop * c = 1 ↔ ∀ x, drop (c x) = x) := by
  have h5 : front 5 0 ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num [front] at this
  refine ⟨⟨frontMap 0, fun _ => rfl, rfl⟩, ⟨frontMap (LinearMap.proj 0), fun _ => rfl, rfl⟩,
    ⟨fun ⟨c, hc⟩ => h5 ((hc 0).symm.trans (map_zero c)), fun _ => rfl, h5⟩,
    ⟨frontMap firstTwo, fun _ => rfl, rfl⟩,
    ⟨prepend * drop, fun _ => rfl, fun h => ?_⟩, fun c => ⟨fun h => ?_, ?_⟩,
    fun c => LinearMap.ext_iff⟩
  · have := congrFun (LinearMap.congr_fun h fun n => (n : ℝ)) 0
    change ((0 + 1 : ℕ) : ℝ) = ((0 : ℕ) : ℝ) at this
    norm_num at this
  · refine ⟨LinearMap.proj 0 ∘ₗ c, fun x => funext fun n => ?_⟩
    cases n with
    | zero => rfl
    | succ n => exact congrFun (LinearMap.congr_fun h x) n
  · rintro ⟨l, hl⟩
    refine LinearMap.ext fun x => ?_
    change drop (c x) = x
    rw [hl]
    rfl

/-- `infinitely-many`: let `a b = 1`, `b a ≠ 1`, and let `u` be a unit. Then `a²`, `u a` and `a u`
have infinitely many right inverses, `b` has none, and `a b` has exactly one. The reasons: an
element that has a right inverse and is not a unit has infinitely many; `b²`, `b u⁻¹` and `u⁻¹ b`
are right inverses of the three; and with `e = 1 - b a ≠ 0` they kill `e`, `e` and `u⁻¹ e`, which
are not `0`. -/
theorem infinitely_many :
    (∀ (R : Type*) [Ring R] (a b : R) (u : Rˣ), a * b = 1 → b * a ≠ 1 →
      {x : R | a ^ 2 * x = 1}.Infinite ∧ {x : R | u * a * x = 1}.Infinite ∧
      {x : R | a * u * x = 1}.Infinite ∧ (¬ ∃ x : R, b * x = 1) ∧ (∃! x : R, a * b * x = 1) ∧
      (a ^ 2 * b ^ 2 = 1 ∧ u * a * (b * (u⁻¹ : Rˣ)) = 1 ∧ a * u * ((u⁻¹ : Rˣ) * b) = 1) ∧
      (a ^ 2 * (1 - b * a) = 0 ∧ u * a * (1 - b * a) = 0 ∧
        a * u * ((u⁻¹ : Rˣ) * (1 - b * a)) = 0) ∧
      (1 - b * a ≠ 0 ∧ (u⁻¹ : Rˣ) * (1 - b * a) ≠ 0)) ∧
    (∀ (R : Type*) [Ring R] (a : R), (∃ b, a * b = 1) → ¬ IsUnit a →
      {x : R | a * x = 1}.Infinite) := by
  refine ⟨fun R _ a b u hab hba => ?_, fun R _ a ⟨b, hab⟩ ha => infinite_of_not_isUnit hab ha⟩
  have he := defect_ne_zero hba
  have hue : (u⁻¹ : Rˣ) * (1 - b * a) ≠ 0 := fun h => he ((Units.mul_right_eq_zero _).1 h)
  have r1 : a ^ 2 * b ^ 2 = 1 := pow_mul_pow_eq_one 2 hab
  have r2 : u * a * (b * (u⁻¹ : Rˣ)) = 1 := by
    rw [mul_assoc, ← mul_assoc a, hab, one_mul, Units.mul_inv]
  have r3 : a * u * ((u⁻¹ : Rˣ) * b) = 1 := by
    rw [mul_assoc, Units.mul_inv_cancel_left, hab]
  have k1 : a ^ 2 * (1 - b * a) = 0 := by rw [pow_two, mul_assoc, mul_defect hab, mul_zero]
  have k2 : u * a * (1 - b * a) = 0 := by rw [mul_assoc, mul_defect hab, mul_zero]
  have k3 : a * u * ((u⁻¹ : Rˣ) * (1 - b * a)) = 0 := by
    rw [mul_assoc, Units.mul_inv_cancel_left, mul_defect hab]
  refine ⟨infinite_of_not_isUnit r1 (not_isUnit_of_kills k1 he),
    infinite_of_not_isUnit r2 (not_isUnit_of_kills k2 he),
    infinite_of_not_isUnit r3 (not_isUnit_of_kills k3 hue), ?_, ⟨1, ?_, fun x hx => ?_⟩,
    ⟨r1, r2, r3⟩, ⟨k1, k2, k3⟩, he, hue⟩
  · rintro ⟨x, hx⟩
    exact hba (by rwa [← left_inv_eq_right_inv hab hx] at hx)
  · change a * b * 1 = 1
    rw [hab, one_mul]
  · change a * b * x = 1 at hx
    rwa [hab, one_mul] at hx

/-- A polynomial is the integral of its derivative from `0` and its value at `0`. -/
theorem eq_J_add {F f : ℝ[X]} (h : derivative F = f) : F = J f + C (F.eval 0) := by
  have h1 := J_mul_D F
  change J (derivative F) = _ at h1
  rw [h] at h1
  rw [h1, sub_add_cancel]

/-- `choose-the-constant`: let `F' = 12 x² + 6 x + 2`. If `F(1) = 0`, the constant term of `F` is
`-9`. If the integral of `F` from `0` to `1` is `0`, it is `-3`. The second derivative of
`12 x² + 6 x + 2` at `0` is `24`. The last three parts say that each of the rules is a linear map
`Z` with `D Z = 1`, and that it is determined by its condition. -/
theorem choose_the_constant :
    (∀ F : ℝ[X], derivative F = 12 * X ^ 2 + 6 * X + 2 →
      F = 4 * X ^ 3 + 3 * X ^ 2 + 2 * X + C (F.coeff 0) ∧
      (F.eval 1 = 0 → F.coeff 0 = -9) ∧
      ((∫ t in (0 : ℝ)..1, F.eval t) = 0 → F.coeff 0 = -3) ∧
      (F.coeff 0 = (derivative (derivative (12 * X ^ 2 + 6 * X + 2 : ℝ[X]))).eval 0 →
        F.coeff 0 = 24)) ∧
    (∃ Z : Maps, D * Z = 1 ∧ ∀ f F : ℝ[X], Z f = F ↔ derivative F = f ∧ F.eval 1 = 0) ∧
    (∃ Z : Maps, D * Z = 1 ∧ ∀ f F : ℝ[X], Z f = F ↔
      derivative F = f ∧ (∫ t in (0 : ℝ)..1, F.eval t) = 0) ∧
    (∃ Z : Maps, D * Z = 1 ∧ ∀ f F : ℝ[X], Z f = F ↔
      derivative F = f ∧ F.coeff 0 = (derivative (derivative f)).eval 0) := by
  have Jc : ∀ c : ℝ, J (C c) = C c * X := fun c => by
    simpa [C_mul_X_eq_monomial] using J_monomial 0 c
  -- a rule that gives an antiderivative with the constant `l f`
  have rule : ∀ l : ℝ[X] →ₗ[ℝ] ℝ, ∃ Z : Maps, D * Z = 1 ∧
      ∀ f F : ℝ[X], Z f = F ↔ derivative F = f ∧ F.eval 0 = l f := by
    intro l
    have hZ : D * (J + monomial 0 ∘ₗ l) = 1 := (all_right_inverses _).2 ⟨l, fun f x => by
      rw [LinearMap.add_apply, LinearMap.comp_apply, eval_add, J_eval, monomial_zero_left, eval_C]⟩
    refine ⟨_, hZ, fun f F => ⟨?_, fun ⟨h1, h2⟩ => ?_⟩⟩
    · rintro rfl
      refine ⟨LinearMap.congr_fun hZ f, ?_⟩
      rw [LinearMap.add_apply, LinearMap.comp_apply, eval_add, J_eval_zero, monomial_zero_left,
        eval_C, zero_add]
    · rw [eq_J_add h1, h2, LinearMap.add_apply, LinearMap.comp_apply, monomial_zero_left]
  refine ⟨fun F hF => ?_, ?_, ?_, ?_⟩
  · have hJ : J (12 * X ^ 2 + 6 * X + 2 : ℝ[X]) = 4 * X ^ 3 + 3 * X ^ 2 + 2 * X := by
      have hd : D (4 * X ^ 3 + 3 * X ^ 2 + 2 * X : ℝ[X]) = 12 * X ^ 2 + 6 * X + 2 := by
        have h : derivative (4 * X ^ 3 + 3 * X ^ 2 + 2 * X : ℝ[X]) =
            C 4 * (C 3 * X ^ 2) + C 3 * (C 2 * X) + C 2 := by
          simp [derivative_pow, map_ofNat C]
        change derivative _ = _
        rw [h]
        simp only [map_ofNat]
        ring
      have h := J_mul_D (4 * X ^ 3 + 3 * X ^ 2 + 2 * X)
      rw [mul_apply_eq_comp, hd] at h
      rw [h]
      simp
    have h := eq_J_add hF
    rw [hJ, ← coeff_zero_eq_eval_zero] at h
    generalize F.coeff 0 = c at h ⊢
    subst h
    refine ⟨rfl, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · simp at h
      linarith
    · have hd : D (X ^ 4 + X ^ 3 + X ^ 2 + C c * X : ℝ[X]) =
          4 * X ^ 3 + 3 * X ^ 2 + 2 * X + C c := by
        change derivative _ = _
        simp [derivative_pow, map_ofNat C]
      have h1 := J_mul_D (X ^ 4 + X ^ 3 + X ^ 2 + C c * X)
      rw [mul_apply_eq_comp, hd] at h1
      rw [← J_eval, h1] at h
      simp at h
      linarith
    · rw [h]
      simp [derivative_pow]
      norm_num
  · obtain ⟨Z, hZ, h⟩ := rule (-(leval 1 ∘ₗ J))
    refine ⟨Z, hZ, fun f F => (h f F).trans (and_congr_right fun h1 => ?_)⟩
    have h2 := congrArg (eval 1) (eq_J_add h1)
    rw [eval_add, eval_C] at h2
    change F.eval 0 = -(J f).eval 1 ↔ _
    constructor <;> intro h3 <;> linarith
  · obtain ⟨Z, hZ, h⟩ := rule (-(leval 1 ∘ₗ J ∘ₗ J))
    refine ⟨Z, hZ, fun f F => (h f F).trans (and_congr_right fun h1 => ?_)⟩
    have h2 := congrArg (fun p => (J p).eval 1) (eq_J_add h1)
    simp only [map_add, eval_add, Jc, eval_mul, eval_C, eval_X, mul_one] at h2
    rw [← J_eval]
    change F.eval 0 = -(J (J f)).eval 1 ↔ _
    constructor <;> intro h3 <;> linarith
  · obtain ⟨Z, hZ, h⟩ := rule (leval 0 ∘ₗ derivative ∘ₗ derivative)
    refine ⟨Z, hZ, fun f F => (h f F).trans (and_congr_right fun _ => ?_)⟩
    rw [coeff_zero_eq_eval_zero]
    rfl

/-! ### Read it off -/

/-- If `a b = 1` and `b a ≠ 1`, then `b ^ i a ^ j` determines `i` and `j`, in every ring. -/
theorem exponents_unique {R : Type*} [Ring R] {a b : R} (hab : a * b = 1) (hba : b * a ≠ 1)
    {i j k l : ℕ} (h : b ^ i * a ^ j = b ^ k * a ^ l) : i = k ∧ j = l := by
  have he := defect_ne_zero hba
  -- the smaller power of `a` is read off with `e` on the right
  have right : ∀ {i j k l : ℕ}, b ^ i * a ^ j = b ^ k * a ^ l → ¬ j < l := by
    intro i j k l h hlt
    have h1 := congrArg (· * (b ^ j * (1 - b * a))) h
    have e1 := OneShift.read_right hab (le_refl j)
    have e2 := OneShift.read_right hab hlt.le
    rw [ite_eq_left rfl] at e1
    rw [ite_eq_right hlt.ne'] at e2
    simp only [mul_assoc] at h1 e1 e2
    rw [e1, e2, mul_zero] at h1
    apply he
    calc 1 - b * a = a ^ i * (b ^ i * (1 - b * a)) := by
          rw [← mul_assoc, pow_mul_pow_eq_one i hab, one_mul]
      _ = 0 := by rw [h1, mul_zero]
  have hjl : j = l := le_antisymm (not_lt.1 (right h.symm)) (not_lt.1 (right h))
  subst hjl
  refine ⟨?_, rfl⟩
  have h1 : b ^ i = b ^ k := by
    have := congrArg (· * b ^ j) h
    simpa only [mul_assoc, pow_mul_pow_eq_one j hab, mul_one] using this
  by_contra hne
  have e1 := OneShift.read_left hab i i
  have e2 := OneShift.read_left hab k i
  rw [ite_eq_left rfl, h1] at e1
  rw [ite_eq_right (Ne.symm hne), e1] at e2
  exact he e2

/-- `normal-form`: if `a b = 1` and `b a ≠ 1`, then `b² a³ · b⁵ a = b^i a^j` exactly for `i = 4`,
`j = 1`, and `b a⁴ · b a² = b^i a^j` exactly for `i = 1`, `j = 5`. So the four numbers are
determined, in every ring. -/
theorem normal_form (R : Type*) [Ring R] (a b : R) (hab : a * b = 1) (hba : b * a ≠ 1) :
    (∀ i j : ℕ, b ^ 2 * a ^ 3 * (b ^ 5 * a) = b ^ i * a ^ j ↔ i = 4 ∧ j = 1) ∧
    (∀ i j : ℕ, b * a ^ 4 * (b * a ^ 2) = b ^ i * a ^ j ↔ i = 1 ∧ j = 5) := by
  have h1 : b ^ 2 * a ^ 3 * (b ^ 5 * a) = b ^ 4 * a ^ 1 := by
    simpa only [pow_one] using OneShift.mul_rule_ge hab 2 1 (show 3 ≤ 5 by norm_num)
  have h2 : b * a ^ 4 * (b * a ^ 2) = b ^ 1 * a ^ 5 := by
    simpa only [pow_one] using OneShift.mul_rule_le hab 1 2 (show 1 ≤ 4 by norm_num)
  refine ⟨fun i j => ⟨fun h => ?_, ?_⟩, fun i j => ⟨fun h => ?_, ?_⟩⟩
  · exact exponents_unique hab hba (h.symm.trans h1)
  · rintro ⟨rfl, rfl⟩; exact h1
  · exact exponents_unique hab hba (h.symm.trans h2)
  · rintro ⟨rfl, rfl⟩; exact h2

/-- `read-coefficients`: in an algebra over the real numbers let `a b = 1`, `b a ≠ 1`,
`e = 1 - b a` and `x = 4 + 5 a + 6 b + 9 b a`. Then `e x e`, `e x b e`, `e a x e` and `e a x b e`
are `c e` exactly for the numbers `c = 4`, `5`, `6` and `13`. The three rules for `e` that the
question states are proved too. -/
theorem read_coefficients (A : Type*) [Ring A] [Algebra ℝ A] (a b e x : A) (hab : a * b = 1)
    (hba : b * a ≠ 1) (he : e = 1 - b * a)
    (hx : x = (4 : ℝ) • (1 : A) + (5 : ℝ) • a + (6 : ℝ) • b + (9 : ℝ) • (b * a)) :
    (a * e = 0 ∧ e * b = 0 ∧ e ^ 2 = e) ∧
    (∀ c : ℝ, e * x * e = c • e ↔ c = 4) ∧
    (∀ c : ℝ, e * x * b * e = c • e ↔ c = 5) ∧
    (∀ c : ℝ, e * a * x * e = c • e ↔ c = 6) ∧
    (∀ c : ℝ, e * a * x * b * e = c • e ↔ c = 13) := by
  have h1 : a * e = 0 := he ▸ mul_defect hab
  have h2 : e * b = 0 := he ▸ defect_mul hab
  have h3 : e * e = e := he ▸ defect_idem hab
  have h0 : e ≠ 0 := he ▸ defect_ne_zero hba
  have hab' : ∀ y, a * (b * y) = y := fun y => by rw [← mul_assoc, hab, one_mul]
  have h2' : ∀ y, e * (b * y) = 0 := fun y => by rw [← mul_assoc, h2, zero_mul]
  have key : ∀ {y : A} {d : ℝ}, y = d • e → ∀ c : ℝ, y = c • e ↔ c = d := by
    rintro _ d rfl c
    exact (smul_left_injective ℝ h0).eq_iff.trans eq_comm
  refine ⟨⟨h1, h2, by rw [pow_two, h3]⟩, key ?_, key ?_, key ?_, key ?_⟩ <;> subst hx <;>
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_one, h1,
      h2, h3, h2', hab, hab', mul_zero, smul_zero, add_zero, zero_add]
  rw [← add_smul]
  norm_num

/-- In an algebra of finite dimension over a field one side is enough. -/
theorem of_finiteDimensional (K A : Type*) [Field K] [Ring A] [Algebra K A]
    (h : FiniteDimensional K A) (a b : A) (hab : a * b = 1) : b * a = 1 := by
  by_contra hba
  exact OneShift.not_finite (K := K) hab hba h

/-- In a finite ring one side is enough: there is no room for infinitely many right inverses. -/
theorem of_finite (R : Type*) [Ring R] [Finite R] (a b : R) (hab : a * b = 1) : b * a = 1 := by
  by_contra hba
  exact infinite hab hba (Set.toFinite _)

/-- `one-side-enough`: `a b = 1` implies `b a = 1` in the ring of the real `3 × 3` matrices, in the
ring of the linear maps on the real polynomials of degree at most `5`, for the `2 × 2` matrices of
the numbers `0` and `1` with `1 + 1 = 0`, and for the power series with integer coefficients. It
does not in the ring of the linear maps on all real polynomials. The reasons: the first two rings
have the dimensions `9` and `36`, and one side is enough in every algebra of finite dimension over a
field; it is enough in every finite ring and in every commutative ring; and `D J = 1`, `J D ≠ 1`.
The space `degreeLT ℝ 6` holds the polynomials of degree less than `6`. -/
theorem one_side_enough :
    (∀ a b : Matrix (Fin 3) (Fin 3) ℝ, a * b = 1 → b * a = 1) ∧
    (¬ ∀ a b : Module.End ℝ ℝ[X], a * b = 1 → b * a = 1) ∧
    (∀ a b : Module.End ℝ (degreeLT ℝ 6), a * b = 1 → b * a = 1) ∧
    (∀ a b : Matrix (Fin 2) (Fin 2) (ZMod 2), a * b = 1 → b * a = 1) ∧
    (∀ a b : PowerSeries ℤ, a * b = 1 → b * a = 1) ∧
    (Module.finrank ℝ (Matrix (Fin 3) (Fin 3) ℝ) = 9 ∧
      (∀ f : ℝ[X], f ∈ degreeLT ℝ 6 ↔ f.natDegree ≤ 5) ∧
      Module.finrank ℝ (degreeLT ℝ 6) = 6 ∧
      Module.finrank ℝ (Module.End ℝ (degreeLT ℝ 6)) = 36) ∧
    (∀ (K A : Type*) [Field K] [Ring A] [Algebra K A], FiniteDimensional K A →
      ∀ a b : A, a * b = 1 → b * a = 1) ∧
    (∀ (R : Type*) [Ring R] [Finite R] (a b : R), a * b = 1 → b * a = 1) ∧
    (∀ (R : Type*) [CommRing R] (a b : R), a * b = 1 → b * a = 1) ∧
    (D * J = 1 ∧ J * D ≠ 1) := by
  have six : Module.finrank ℝ (degreeLT ℝ 6) = 6 := by
    rw [(degreeLTEquiv ℝ 6).finrank_eq, Module.finrank_fin_fun]
  have : FiniteDimensional ℝ (degreeLT ℝ 6) :=
    Module.finite_of_finrank_pos (by rw [six]; norm_num)
  refine ⟨of_finiteDimensional ℝ _ inferInstance, fun h => J_mul_D_ne_one (h D J D_mul_J),
    of_finiteDimensional ℝ (Module.End ℝ (degreeLT ℝ 6)) inferInstance, of_finite _,
    fun a b h => by rwa [mul_comm], ⟨?_, fun f => ?_, six, ?_⟩,
    of_finiteDimensional, of_finite,
    fun R _ a b h => by rwa [mul_comm], D_mul_J, J_mul_D_ne_one⟩
  · rw [Module.finrank_matrix]; simp
  · rw [mem_degreeLT, natDegree_le_iff_degree_le]
    exact Order.lt_succ_iff (b := ((5 : ℕ) : WithBot ℕ))
  · rw [Module.finrank_linearMap, six]

end Arche.Drills.Items.TheLostConstant

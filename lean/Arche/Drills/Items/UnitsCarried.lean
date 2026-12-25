import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Ideal.Span
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
Certificates for the drills of `library/drills/dev.ring.quotient.kill.units.yaml`.

A ring has a `1`, and its multiplication need not commute. A ring map (`→+*`) respects sums and products
and sends `1` to `1`. `ℤ[½]` is `Half`, the fractions whose denominator is a power of `2`, as a subring
of `ℚ`. Pairs of integers are `ℤ × ℤ`, with both operations entry by entry.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.UnitsCarried

universe u v w

/-- The ring `ℤ[½]` of the fractions `m / 2 ^ n`. -/
def Half : Subring ℚ where
  carrier := {q | ∃ (m : ℤ) (n : ℕ), q = m / 2 ^ n}
  one_mem' := ⟨1, 0, by norm_num⟩
  zero_mem' := ⟨0, 0, by norm_num⟩
  mul_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m * m', n + n', by push_cast; rw [pow_add]; field_simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m * 2 ^ n' + m' * 2 ^ n, n + n', by push_cast; rw [pow_add]; field_simp⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩

/-- Which fractions lie in `ℤ[½]`. -/
theorem mem_half (q : ℚ) : q ∈ Half ↔ ∃ (m : ℤ) (n : ℕ), q = m / 2 ^ n := Iff.rfl

/-- `2 ^ n` is a unit of `ℤ[½]`. -/
def twoPow (n : ℕ) : Halfˣ where
  val := 2 ^ n
  inv := ⟨1 / 2 ^ n, 1, n, by norm_num⟩
  val_inv := Subtype.ext (by push_cast; field_simp; rfl)
  inv_val := Subtype.ext (by push_cast; field_simp; rfl)

/-! ### Is there a ring map? -/

/-- In `ℤ/3` the square of every power of `2` is `1`. -/
theorem sq_three (n : ℕ) : (2 : ZMod 3) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow, show (2 : ZMod 3) * 2 = 1 by decide, one_pow]

/-- For `q = m / 2 ^ n` the product of numerator and denominator is `m * 2 ^ n` in `ℤ/3`. So this value
does not depend on how the fraction is written. -/
theorem value_three (q : ℚ) (m : ℤ) (n : ℕ) (h : q = m / 2 ^ n) :
    (q.num : ZMod 3) * (q.den : ZMod 3) = m * 2 ^ n := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have e : q.num * 2 ^ n = m * (q.den : ℤ) := by
    have : (q.num : ℚ) * 2 ^ n = m * q.den := by
      have h' : (q.num : ℚ) / q.den = m / 2 ^ n := by rw [Rat.num_div_den, h]
      rwa [div_eq_div_iff hd (by positivity)] at h'
    exact_mod_cast this
  have e3 : (q.num : ZMod 3) * 2 ^ n = m * q.den := by
    have := congrArg (Int.cast : ℤ → ZMod 3) e
    push_cast at this
    exact this
  have dv : (q.den : ℤ) ∣ 2 ^ n := by
    have c : IsCoprime (q.den : ℤ) q.num := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact q.reduced.symm
    exact c.dvd_of_dvd_mul_left ⟨m, by rw [e, mul_comm]⟩
  obtain ⟨k, hk⟩ := dv
  have k3 : (2 : ZMod 3) ^ n = q.den * k := by
    have := congrArg (Int.cast : ℤ → ZMod 3) hk
    push_cast at this
    exact this
  have inv : ∀ a b : ZMod 3, a * b = 1 → a * a = 1 := by decide
  have dd : (q.den : ZMod 3) * q.den = 1 :=
    inv _ (k * 2 ^ n) (by rw [← mul_assoc, ← k3, sq_three])
  linear_combination (-(q.num : ZMod 3) * q.den) * sq_three n + (q.den * 2 ^ n) * e3 + (m * 2 ^ n) * dd

/-- The ring map from `ℤ[½]` to `ℤ/3` that sends `m / 2 ^ n` to `m * 2 ^ n`. -/
def toThree : Half →+* ZMod 3 where
  toFun x := (x.1.num : ZMod 3) * (x.1.den : ZMod 3)
  map_one' := by simp
  map_zero' := by simp
  map_mul' := by
    rintro ⟨x, m, n, hx⟩ ⟨y, m', n', hy⟩
    have h : x * y = ((m * m' : ℤ) : ℚ) / 2 ^ (n + n') := by
      rw [hx, hy]; push_cast; rw [pow_add]; field_simp
    change ((x * y).num : ZMod 3) * ((x * y).den : ZMod 3) = _
    rw [value_three _ _ _ h, value_three x m n hx, value_three y m' n' hy]
    push_cast
    ring
  map_add' := by
    rintro ⟨x, m, n, hx⟩ ⟨y, m', n', hy⟩
    have h : x + y = ((m * 2 ^ n' + m' * 2 ^ n : ℤ) : ℚ) / 2 ^ (n + n') := by
      rw [hx, hy]; push_cast; rw [pow_add]; field_simp
    change ((x + y).num : ZMod 3) * ((x + y).den : ZMod 3) = _
    rw [value_three _ _ _ h, value_three x m n hx, value_three y m' n' hy]
    push_cast
    linear_combination (m * 2 ^ n : ZMod 3) * sq_three n' + (m' * 2 ^ n' : ZMod 3) * sq_three n

/-- `dev.ring.quotient.kill.units/no-ring-map`. There is no ring map from `ℚ` to `ℤ/7`, from `ℤ[½]` to
`ℤ/6`, or from `ℝ` to `ℚ`. There is one from `ℚ` to `ℝ`, each number to itself, and one from `ℤ[½]` to
`ℤ/3`, which sends `m / 2 ^ n` to `m * 2 ^ n`. Also the reasons: every ring map carries units to units and
square roots to square roots; `7` is a unit in `ℚ`, and in `ℤ/7` it is `0`, which is no unit; `2` is a unit in
`ℤ[½]` and not in `ℤ/6`, where `2y` is `0`, `2` or `4`; `1 + 1` is a square in `ℝ` and not in `ℚ`; and
`2 * 2 = 1` in `ℤ/3`. -/
theorem no_ring_map :
    ((∃ f : ℚ →+* ℝ, ∀ q : ℚ, f q = (q : ℝ)) ∧
      IsEmpty (ℚ →+* ZMod 7) ∧
      IsEmpty (Half →+* ZMod 6) ∧
      (∃ f : Half →+* ZMod 3, ∀ (x : Half) (m : ℤ) (n : ℕ), (x : ℚ) = m / 2 ^ n → f x = m * 2 ^ n) ∧
      IsEmpty (ℝ →+* ℚ)) ∧
    (∀ (R : Type u) (S : Type v) [Ring R] [Ring S] (f : R →+* S),
      (∀ a : R, IsUnit a → IsUnit (f a)) ∧ ∀ a b : R, b ^ 2 = a → f b ^ 2 = f a) ∧
    (IsUnit (7 : ℚ) ∧ (7 : ZMod 7) = 0 ∧ ¬ IsUnit (0 : ZMod 7)) ∧
    (IsUnit (2 : Half) ∧ (∀ y : ZMod 6, 2 * y = 0 ∨ 2 * y = 2 ∨ 2 * y = 4) ∧ ¬ IsUnit (2 : ZMod 6)) ∧
    ((∃ r : ℝ, r ^ 2 = 1 + 1) ∧ ¬ ∃ q : ℚ, q ^ 2 = 1 + 1) ∧
    (2 : ZMod 3) * 2 = 1 := by
  have u7 : IsUnit (7 : ℚ) := IsUnit.mk0 _ (by norm_num)
  have n7 : ¬ IsUnit (0 : ZMod 7) := by
    rw [isUnit_zero_iff]; decide
  have z7 : (7 : ZMod 7) = 0 := by decide
  have u2 : IsUnit (2 : Half) := by simpa [twoPow] using (twoPow 1).isUnit
  have n2 : ¬ IsUnit (2 : ZMod 6) := by
    intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    revert b
    decide
  have r2 : ∃ r : ℝ, r ^ 2 = 1 + 1 := ⟨√2, by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩
  have q2 : ¬ ∃ q : ℚ, q ^ 2 = 1 + 1 := by
    rintro ⟨q, hq⟩
    have h : IsSquare (2 : ℚ) := ⟨q, by linarith [sq q]⟩
    have : ¬ IsSquare (2 : ℚ) := by
      rw [Rat.isSquare_iff]
      rintro ⟨⟨a, ha⟩, -⟩
      have h1 : a * a = 2 := ha.symm
      have : a < 2 := by nlinarith
      have : -2 < a := by nlinarith
      interval_cases a <;> omega
    exact this h
  refine ⟨⟨⟨Rat.castHom ℝ, fun _ => rfl⟩, ⟨fun f => ?_⟩, ⟨fun f => ?_⟩,
    ⟨toThree, fun x m n h => value_three x m n h⟩, ⟨fun f => ?_⟩⟩,
    fun R S _ _ f => ⟨fun a h => h.map f, fun a b h => by rw [← map_pow, h]⟩,
    ⟨u7, z7, n7⟩, ⟨u2, by decide, n2⟩, ⟨r2, q2⟩, by decide⟩
  · have h := u7.map f
    rw [map_ofNat] at h
    exact n7 (z7 ▸ h)
  · have h := u2.map f
    rw [map_ofNat] at h
    exact n2 h
  · obtain ⟨r, hr⟩ := r2
    exact q2 ⟨f r, by rw [← map_pow, hr, map_add, map_one]⟩

/-! ### Is a unit in it? -/

/-- `dev.ring.quotient.kill.units/ideal-is-everything`. The ideal generated by `6` and `10` in `ℤ/15`, by
`π` in `ℝ`, and by `(1, -1)` in `ℤ × ℤ` is the whole ring. The one generated by `6` in `ℤ/15`, by `6` in
`ℤ/9`, and by `(1, 2)` in `ℤ × ℤ` is not. Also the reasons: an ideal that contains a unit is everything;
neither `6` nor `10` is a unit in `ℤ/15`, but `10 - 6 = 4` lies in the ideal and `4 * 4 = 1`; every real number
except `0` is a unit; `(1, -1)` is its own inverse; in the two rings of residues the elements of the ideal are
multiples of `3`, and `1` is not; the elements of the last ideal have an even second entry, and `(1, 1)` has
not. -/
theorem ideal_is_everything :
    (Ideal.span {(6 : ZMod 15), 10} = ⊤ ∧
      Ideal.span {(6 : ZMod 15)} ≠ ⊤ ∧
      Ideal.span {Real.pi} = ⊤ ∧
      Ideal.span {(6 : ZMod 9)} ≠ ⊤ ∧
      Ideal.span {((1, -1) : ℤ × ℤ)} = ⊤ ∧
      Ideal.span {((1, 2) : ℤ × ℤ)} ≠ ⊤) ∧
    (∀ (R : Type u) [CommRing R] (I : Ideal R) (a : R), a ∈ I → IsUnit a → I = ⊤) ∧
    (¬ IsUnit (6 : ZMod 15) ∧ ¬ IsUnit (10 : ZMod 15) ∧ (10 - 6 : ZMod 15) = 4 ∧
      (4 : ZMod 15) ∈ Ideal.span {(6 : ZMod 15), 10} ∧ (4 * 4 : ZMod 15) = 1) ∧
    (∀ r : ℝ, r ≠ 0 → IsUnit r) ∧
    ((1, -1) * (1, -1) : ℤ × ℤ) = 1 ∧
    ((∀ x ∈ Ideal.span {(6 : ZMod 15)}, 3 ∣ x) ∧ ¬ (3 : ZMod 15) ∣ 1) ∧
    ((∀ x ∈ Ideal.span {(6 : ZMod 9)}, 3 ∣ x) ∧ ¬ (3 : ZMod 9) ∣ 1) ∧
    ((∀ x ∈ Ideal.span {((1, 2) : ℤ × ℤ)}, Even x.2) ∧ ¬ Even (1 : ℤ × ℤ).2) := by
  have four : (4 : ZMod 15) ∈ Ideal.span {(6 : ZMod 15), 10} := by
    rw [show (4 : ZMod 15) = 10 - 6 by decide]
    exact Ideal.sub_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  have a : ∀ x ∈ Ideal.span {(6 : ZMod 15)}, 3 ∣ x := fun x hx =>
    (Dvd.intro 2 (by decide)).trans (Ideal.mem_span_singleton.1 hx)
  have b : ∀ x ∈ Ideal.span {(6 : ZMod 9)}, 3 ∣ x := fun x hx =>
    (Dvd.intro 2 (by decide)).trans (Ideal.mem_span_singleton.1 hx)
  have c : ∀ x ∈ Ideal.span {((1, 2) : ℤ × ℤ)}, Even x.2 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
    exact ⟨y.2, by rw [Prod.snd_mul]; ring⟩
  have a1 : ¬ (3 : ZMod 15) ∣ 1 := by
    rintro ⟨y, hy⟩
    revert y
    decide
  have b1 : ¬ (3 : ZMod 9) ∣ 1 := by
    rintro ⟨y, hy⟩
    revert y
    decide
  have c1 : ¬ Even (1 : ℤ × ℤ).2 := by decide
  have no : ∀ g : ZMod 15, (∀ y, g * y ≠ 1) → ¬ IsUnit g := fun g h k => by
    obtain ⟨y, hy⟩ := k.exists_right_inv
    exact h y hy
  have unit : ∀ r : ℝ, r ≠ 0 → IsUnit r := fun r hr => IsUnit.mk0 r hr
  have self : ((1, -1) * (1, -1) : ℤ × ℤ) = 1 := by decide
  refine ⟨⟨?_, fun h => ?_, ?_, fun h => ?_, ?_, fun h => ?_⟩,
    fun R _ I x hx hu => Ideal.eq_top_of_isUnit_mem I hx hu,
    ⟨no _ (by decide), no _ (by decide), by decide, four, by decide⟩, unit, self,
    ⟨a, a1⟩, ⟨b, b1⟩, ⟨c, c1⟩⟩
  · exact Ideal.eq_top_of_isUnit_mem _ four (IsUnit.of_mul_eq_one 4 (by decide))
  · exact a1 (a 1 (h ▸ Submodule.mem_top))
  · exact Ideal.span_singleton_eq_top.2 (unit _ Real.pi_ne_zero)
  · exact b1 (b 1 (h ▸ Submodule.mem_top))
  · exact Ideal.span_singleton_eq_top.2 (IsUnit.of_mul_eq_one _ self)
  · exact c1 (c 1 (h ▸ Submodule.mem_top))

/-! ### Onto, or only cancelled? -/

/-- `j` can be cancelled: for any two ring maps `f` and `g` from `B` to the same ring, `f ∘ j = g ∘ j`
implies `f = g`. -/
def Cancels {A : Type u} {B : Type v} [Ring A] [Ring B] (j : A →+* B) : Prop :=
  ∀ (T : Type w) [Ring T] (f g : B →+* T), (∀ a, f (j a) = g (j a)) → f = g

/-- A map that is onto can be cancelled. -/
theorem cancels_of_onto {A : Type u} {B : Type v} [Ring A] [Ring B] (j : A →+* B)
    (h : Function.Surjective j) : Cancels.{u, v, w} j := by
  intro T _ f g e
  ext b
  obtain ⟨a, rfl⟩ := h b
  exact e a

/-- So can a map for which each element of `B` is `j a` times the inverse of some `j d`. -/
theorem cancels_of_fractions {A : Type u} {B : Type v} [Ring A] [Ring B] (j : A →+* B)
    (h : ∀ b : B, ∃ (a d : A) (y : Bˣ), (y : B) = j d ∧ b = j a * (y⁻¹ : Bˣ)) :
    Cancels.{u, v, w} j := by
  intro T _ f g e
  ext b
  obtain ⟨a, d, y, hy, rfl⟩ := h b
  have k : Units.map (f : B →* T) y = Units.map (g : B →* T) y := Units.ext (by
    change f y = g y
    rw [hy, e])
  have k' : f (y⁻¹ : Bˣ) = g (y⁻¹ : Bˣ) := by
    have := congrArg (fun z : Tˣ => ((z⁻¹ : Tˣ) : T)) k
    simpa only [← map_inv, Units.coe_map, MonoidHom.coe_ofClass] using this
  rw [map_mul, map_mul, e, k']

/-- Two different ring maps that agree after `j` show that `j` cannot be cancelled, whatever the size of the
rings allowed as targets. -/
theorem not_cancels {A : Type u} {B : Type v} [Ring A] [Ring B] (j : A →+* B) {T : Type} [Ring T]
    (f g : B →+* T) (e : ∀ a, f (j a) = g (j a)) (ne : f ≠ g) : ¬ Cancels.{u, v, w} j := by
  intro h
  let up : T →+* ULift.{w} T := (ULift.ringEquiv (R := T)).symm.toRingHom
  apply ne
  ext b
  have := DFunLike.congr_fun (h (ULift.{w} T) (up.comp f) (up.comp g)
    fun a => congrArg up (e a)) b
  exact congrArg ULift.down this

/-- `n ↦ (n, n)` from `ℤ` to the pairs of integers. -/
def diagonal : ℤ →+* ℤ × ℤ := (RingHom.id ℤ).prod (RingHom.id ℤ)

/-- `dev.ring.quotient.kill.units/can-it-be-cancelled`. The maps from `ℤ` to `ℤ/6`, from `ℤ` to `ℤ[½]` and
from `ℤ[½]` to `ℚ` can be cancelled. The maps `n ↦ (n, n)` from `ℤ` to `ℤ × ℤ` and from `ℚ` to the
constants of `ℚ[x]` cannot. The targets of `f` and `g` are all rings, commutative or not. Also the reasons:
what is onto can be cancelled, and the first map is onto; in the second and the fifth case each element is
`j a` times the inverse of `j d`, and the map is not onto; the two entries agree at all `(n, n)` and not at
`(1, 0)`; to put `0` and to put `1` in the place of `x` both leave the constants as they are, and they differ
at `x`. -/
theorem can_it_be_cancelled :
    (Cancels.{0, 0, w} (Int.castRingHom (ZMod 6)) ∧
      Cancels.{0, 0, w} (Int.castRingHom Half) ∧
      ¬ Cancels.{0, 0, w} diagonal ∧
      ¬ Cancels.{0, 0, w} (Polynomial.C : ℚ →+* Polynomial ℚ) ∧
      Cancels.{0, 0, w} Half.subtype) ∧
    ((∀ n : ℤ, ((Int.castRingHom Half n : Half) : ℚ) = n) ∧ (∀ x : Half, Half.subtype x = (x : ℚ)) ∧
      ∀ n : ℤ, diagonal n = (n, n)) ∧
    ((∀ (A : Type u) (B : Type v) [Ring A] [Ring B] (j : A →+* B), Function.Surjective j →
      Cancels.{u, v, w} j) ∧ Function.Surjective (Int.castRingHom (ZMod 6))) ∧
    ((∀ b : Half, ∃ (a d : ℤ) (y : Halfˣ),
        (y : Half) = Int.castRingHom Half d ∧ b = Int.castRingHom Half a * (y⁻¹ : Halfˣ)) ∧
      ¬ Function.Surjective (Int.castRingHom Half)) ∧
    ((∀ b : ℚ, ∃ (a d : Half) (y : ℚˣ),
        (y : ℚ) = Half.subtype d ∧ b = Half.subtype a * (y⁻¹ : ℚˣ)) ∧
      ¬ Function.Surjective Half.subtype) ∧
    ((∀ n : ℤ, RingHom.fst ℤ ℤ (diagonal n) = RingHom.snd ℤ ℤ (diagonal n)) ∧
      RingHom.fst ℤ ℤ (1, 0) ≠ RingHom.snd ℤ ℤ (1, 0)) ∧
    ((∀ q : ℚ, Polynomial.evalRingHom 0 (Polynomial.C q) = q ∧
        Polynomial.evalRingHom 1 (Polynomial.C q) = q) ∧
      Polynomial.evalRingHom (0 : ℚ) Polynomial.X = 0 ∧
      Polynomial.evalRingHom (1 : ℚ) Polynomial.X = 1) := by
  have s : Function.Surjective (Int.castRingHom (ZMod 6)) := ZMod.intCast_surjective
  have p : ∀ b : Half, ∃ (a d : ℤ) (y : Halfˣ),
      (y : Half) = Int.castRingHom Half d ∧ b = Int.castRingHom Half a * (y⁻¹ : Halfˣ) := by
    rintro ⟨x, m, n, hx⟩
    refine ⟨m, 2 ^ n, twoPow n, by simp [twoPow], Subtype.ext ?_⟩
    change x = ((m : Half) : ℚ) * (1 / 2 ^ n)
    rw [hx]
    push_cast
    ring
  have q : ∀ b : ℚ, ∃ (a d : Half) (y : ℚˣ),
      (y : ℚ) = Half.subtype d ∧ b = Half.subtype a * (y⁻¹ : ℚˣ) := by
    intro b
    refine ⟨(b.num : Half), (b.den : Half), Units.mk0 b.den (Nat.cast_ne_zero.2 b.den_ne_zero),
      by simp, ?_⟩
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Subring.subtype_apply]
    push_cast
    rw [← div_eq_mul_inv, Rat.num_div_den]
  have ns : ¬ Function.Surjective (Int.castRingHom Half) := by
    intro h
    obtain ⟨n, hn⟩ := h ⟨1 / 2, 1, 1, by norm_num⟩
    have h1 : (n : ℚ) = 1 / 2 := by simpa using congrArg (Subtype.val : Half → ℚ) hn
    have h2 : (2 * n : ℤ) = 1 := by
      have : (2 * n : ℚ) = 1 := by rw [h1]; norm_num
      exact_mod_cast this
    omega
  have nq : ¬ Function.Surjective Half.subtype := by
    intro h
    obtain ⟨⟨x, m, n, hx⟩, h3⟩ := h (1 / 3)
    have h1 : (1 / 3 : ℚ) = m / 2 ^ n := by rw [← hx]; exact h3.symm
    rw [div_eq_div_iff (by norm_num) (by positivity)] at h1
    have h2 : (2 : ℤ) ^ n = 3 * m := by
      have : (2 : ℚ) ^ n = 3 * m := by linarith
      exact_mod_cast this
    have h4 : (3 : ℤ) ∣ 2 := Int.prime_three.dvd_of_dvd_pow ⟨m, h2⟩
    omega
  have c : ∀ q : ℚ, Polynomial.evalRingHom 0 (Polynomial.C q) = q ∧
      Polynomial.evalRingHom 1 (Polynomial.C q) = q := fun q => by simp
  refine ⟨⟨cancels_of_onto _ s, cancels_of_fractions _ p, ?_, ?_, cancels_of_fractions _ q⟩,
    ⟨fun n => by simp, fun _ => rfl, fun _ => rfl⟩,
    ⟨fun A B _ _ j => cancels_of_onto j, s⟩, ⟨p, ns⟩, ⟨q, nq⟩,
    ⟨fun _ => rfl, by decide⟩, c, by simp, by simp⟩
  · exact not_cancels _ (RingHom.fst ℤ ℤ) (RingHom.snd ℤ ℤ) (fun _ => rfl) fun h =>
      absurd (DFunLike.congr_fun h ((1, 0) : ℤ × ℤ)) (by decide)
  · exact not_cancels _ (Polynomial.evalRingHom 0) (Polynomial.evalRingHom 1)
      (fun a => (c a).1.trans (c a).2.symm) fun h => by
        have := DFunLike.congr_fun h (Polynomial.X : Polynomial ℚ)
        simp at this

/-! ### How many ring maps? -/

/-- A ring map from the pairs of integers to `ℤ` sends `(1, 0)` to `0` and `(0, 1)` to `1`, or the other way
round. In the first case it takes the second entry, in the other case the first. -/
theorem from_pairs (f : ℤ × ℤ →+* ℤ) :
    (f (1, 0) = 0 ∧ f (0, 1) = 1 ∧ ∀ a b, f (a, b) = b) ∨
    (f (1, 0) = 1 ∧ f (0, 1) = 0 ∧ ∀ a b, f (a, b) = a) := by
  have square : f (1, 0) * f (1, 0) = f (1, 0) := (map_mul f (1, 0) (1, 0)).symm
  have total : f (1, 0) + f (0, 1) = 1 := by
    rw [← map_add]
    exact map_one f
  have formula : ∀ a b : ℤ, f (a, b) = a * f (1, 0) + b * f (0, 1) := fun a b => by
    have split : ((a, b) : ℤ × ℤ) = a • (1, 0) + b • (0, 1) := by simp
    rw [split, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
  have either : f (1, 0) = 0 ∨ f (1, 0) = 1 := by
    have : f (1, 0) * (f (1, 0) - 1) = 0 := by linear_combination square
    rcases mul_eq_zero.mp this with h | h
    · exact .inl h
    · exact .inr (by omega)
  rcases either with h | h
  · have k : f (0, 1) = 1 := by omega
    exact .inl ⟨h, k, fun a b => by rw [formula, h, k]; ring⟩
  · have k : f (0, 1) = 0 := by omega
    exact .inr ⟨h, k, fun a b => by rw [formula, h, k]; ring⟩

/-- `dev.ring.quotient.kill.units/count-ring-maps`. The numbers of ring maps are `1`, `0`, `1` and `2`. Also:
a ring map from `ℚ` to `ℚ` leaves every number as it is; `5` is a unit in `ℚ`, and in `ℤ/5` it is `0`, which is
no unit; a ring map from `ℤ` to the pairs sends `n` to `(n, n)`; one from the pairs to `ℤ` sends `(1, 0)` to
`0` or `1` and `(0, 1)` to the other, and then it is `(a, b) ↦ b` or `(a, b) ↦ a`, and both of these occur. -/
theorem count_ring_maps :
    (Nat.card (ℚ →+* ℚ) = 1 ∧ Nat.card (ℚ →+* ZMod 5) = 0 ∧ Nat.card (ℤ →+* ℤ × ℤ) = 1 ∧
      Nat.card (ℤ × ℤ →+* ℤ) = 2) ∧
    (∀ (f : ℚ →+* ℚ) (q : ℚ), f q = q) ∧
    (IsEmpty (ℚ →+* ZMod 5) ∧ IsUnit (5 : ℚ) ∧ (5 : ZMod 5) = 0 ∧ ¬ IsUnit (0 : ZMod 5)) ∧
    (∀ (f : ℤ →+* ℤ × ℤ) (n : ℤ), f n = (n, n)) ∧
    (∀ f : ℤ × ℤ →+* ℤ,
      (f (1, 0) = 0 ∧ f (0, 1) = 1 ∧ ∀ a b, f (a, b) = b) ∨
      (f (1, 0) = 1 ∧ f (0, 1) = 0 ∧ ∀ a b, f (a, b) = a)) ∧
    ((∃ f : ℤ × ℤ →+* ℤ, ∀ a b, f (a, b) = b) ∧ ∃ f : ℤ × ℤ →+* ℤ, ∀ a b, f (a, b) = a) := by
  have u5 : IsUnit (5 : ℚ) := IsUnit.mk0 _ (by norm_num)
  have n5 : ¬ IsUnit (0 : ZMod 5) := by
    rw [isUnit_zero_iff]; decide
  have z5 : (5 : ZMod 5) = 0 := by decide
  have e5 : IsEmpty (ℚ →+* ZMod 5) := ⟨fun f => by
    have h := u5.map f
    rw [map_ofNat] at h
    exact n5 (z5 ▸ h)⟩
  have qq : ∀ (f : ℚ →+* ℚ) (q : ℚ), f q = q := fun f q => by simp
  have zz : ∀ (f : ℤ →+* ℤ × ℤ) (n : ℤ), f n = (n, n) := fun f n => by
    rw [eq_intCast]
    ext <;> simp
  refine ⟨⟨?_, ?_, ?_, ?_⟩, qq, ⟨e5, u5, z5, n5⟩, zz, from_pairs,
    ⟨RingHom.snd ℤ ℤ, fun _ _ => rfl⟩, ⟨RingHom.fst ℤ ℤ, fun _ _ => rfl⟩⟩
  · exact Nat.card_eq_one_iff_exists.2 ⟨RingHom.id ℚ, fun f => RingHom.ext (qq f)⟩
  · exact Nat.card_of_isEmpty
  · exact Nat.card_eq_one_iff_exists.2 ⟨diagonal, fun f => RingHom.ext (zz f)⟩
  · rw [Nat.card_eq_two_iff]
    refine ⟨RingHom.snd ℤ ℤ, RingHom.fst ℤ ℤ, fun h =>
      absurd (DFunLike.congr_fun h ((1, 0) : ℤ × ℤ)) (by decide), ?_⟩
    refine Set.eq_univ_of_forall fun f => ?_
    rcases from_pairs f with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact Or.inl (RingHom.ext fun x => h x.1 x.2)
    · exact Or.inr (RingHom.ext fun x => h x.1 x.2)

end Arche.Drills.Items.UnitsCarried

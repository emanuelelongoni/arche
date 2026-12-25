import Arche.Developments.ThreeBooks.Claim4
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Rat.Cast.CharZero

set_option autoImplicit false

namespace Arche.Developments.ThreeBooks.Claim6

open Claim4

/-!
Certificate for the claim `m6` of `dev.set.numbers.unique.three-books`, the problem "How many ways to
compare?", by the arguments of its solution. The laws of an ordered field are `Claim4.IsFieldOrder`,
for an arbitrary relation on a field. The field of the numbers `a + b √2` is `Claim4.Small`, the
exchange is `Claim4.tau`.
-/

universe u

section
variable {F : Type u} [Field F] {lt : F → F → Prop} (h : IsFieldOrder lt)
include h

theorem asymm {x y : F} (h1 : lt x y) : ¬ lt y x := fun h2 => h.irrefl _ (h.trans _ _ _ h1 h2)

theorem or_of_ne {x y : F} (hne : x ≠ y) : lt x y ∨ lt y x :=
  (h.one_smaller x y hne).imp And.left And.left

theorem neg_pos {x : F} (hx : lt x 0) : lt 0 (-x) := by simpa using h.add _ _ (-x) hx

theorem mul_pos {x y : F} (hx : lt 0 x) (hy : lt 0 y) : lt 0 (x * y) := by
  simpa using h.mul _ _ _ hy hx

theorem add_pos {x y : F} (hx : lt 0 x) (hy : lt 0 y) : lt 0 (x + y) :=
  h.trans _ _ _ hy (by simpa using h.add _ _ y hx)

/-- Part 1. -/
theorem sq_pos {x : F} (hx : x ≠ 0) : lt 0 (x ^ 2) := by
  rcases or_of_ne h hx with l | l
  · have h1 := mul_pos h (neg_pos h l) (neg_pos h l)
    rwa [neg_mul_neg, ← sq] at h1
  · rw [sq]
    exact mul_pos h l l

theorem nat_pos (n : ℕ) : lt 0 ((n + 1 : ℕ) : F) := by
  have one : lt 0 (1 : F) := by simpa using sq_pos h (one_ne_zero (α := F))
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [Nat.cast_succ]
    exact add_pos h ih one

/-- Positive fractions are positive in every order: `1 / n = n (1 / n)²`. -/
theorem rat_pos {q : ℚ} (hq : 0 < q) : lt 0 (q : F) := by
  have nat {n : ℕ} (hn : 0 < n) : lt 0 (n : F) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hn
    exact nat_pos h m
  have hd := nat q.den_pos
  have hd0 : (q.den : F) ≠ 0 := fun h0 => h.irrefl 0 (by rwa [h0] at hd)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hq).le
  have hm0 : 0 < m := by
    have := Rat.num_pos.2 hq
    omega
  have e : (q : F) = m * (q.den * (1 / q.den) ^ 2) := by
    rw [Rat.cast_def, hm]
    push_cast
    field_simp
  rw [e]
  exact mul_pos h (nat hm0) (mul_pos h hd (sq_pos h (one_div_ne_zero hd0)))

theorem lt_iff (x y : F) : lt x y ↔ lt 0 (y - x) := by
  constructor
  · intro l
    simpa [sub_eq_add_neg] using h.add _ _ (-x) l
  · intro l
    simpa using h.add _ _ x l

/-- It is enough to know which elements are positive, and one inclusion suffices. -/
theorem eq_of_pos {lt' : F → F → Prop} (h' : IsFieldOrder lt') (hp : ∀ x, lt' 0 x → lt 0 x) :
    lt = lt' := by
  have imp (x y : F) (l : lt' x y) : lt x y := (lt_iff h x y).2 (hp _ ((lt_iff h' x y).1 l))
  funext x y
  refine propext ⟨fun l => ?_, imp x y⟩
  have hne : x ≠ y := by
    rintro rfl
    exact h.irrefl _ l
  exact (or_of_ne h' hne).resolve_right fun l' => asymm h l (imp y x l')

end

/-- Part 2. -/
theorem rat_unique {lt : ℚ → ℚ → Prop} (h : IsFieldOrder lt) : lt = fun x y => x < y :=
  eq_of_pos h usual fun x hx => by simpa using rat_pos h hx

section
variable {lt : Small → Small → Prop} (h : IsFieldOrder lt)
include h

/-- If the fractions `a`, `b` are not negative and not both `0`, the sign of `a + b √2` is known. -/
theorem el_pos (hr : lt 0 root) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : ¬ (a = 0 ∧ b = 0)) :
    lt 0 (el a b) := by
  have e : el a b = (a : Small) + b * root := by
    rw [← el_rat, ← el_rat, root, el_mul, el_add]
    congr 1 <;> ring
  rw [e]
  rcases ha.eq_or_lt with rfl | ha
  · have hb' : 0 < b := lt_of_le_of_ne hb fun h0 => hab ⟨rfl, h0.symm⟩
    simpa using mul_pos h (rat_pos h hb') hr
  · rcases hb.eq_or_lt with rfl | hb
    · simpa using rat_pos h ha
    · exact add_pos h (rat_pos h ha) (mul_pos h (rat_pos h hb) hr)

/-- If the signs are different, the product with `w = ±(a - b √2)` is a fraction. -/
theorem pos_of_product (hr : lt 0 root) {x : Small} (hx : 0 < x) {c d q : ℚ} (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hcd : ¬ (c = 0 ∧ d = 0)) (hq : x * el c d = (q : Small)) : lt 0 x := by
  have hw : 0 < el c d := el_pos usual root_pos hc hd hcd
  have hq' : 0 < q := by
    have h1 := _root_.mul_pos hx hw
    rw [hq] at h1
    exact Rat.cast_pos.1 h1
  have h1 := rat_pos h hq'
  rw [← hq] at h1
  refine (or_of_ne h hx.ne).resolve_right fun hneg => ?_
  have h2 := mul_pos h (neg_pos h hneg) (el_pos h hr hc hd hcd)
  have h3 := add_pos h h1 h2
  rw [neg_mul, add_neg_cancel] at h3
  exact h.irrefl _ h3

/-- There is at most one order with `√2 > 0`, the usual one. -/
theorem small_unique (hr : lt 0 root) : lt = fun x y => x < y := by
  refine eq_of_pos h usual fun x hx => ?_
  obtain ⟨a, b, rfl⟩ := el_surj x
  have hab : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    rw [el_rat, Rat.cast_zero] at hx
    exact lt_irrefl _ hx
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · exact el_pos h hr ha hb hab
  · refine pos_of_product h hr hx (q := a ^ 2 - 2 * b ^ 2) ha (neg_nonneg.2 hb)
      (by simpa using hab) ?_
    rw [el_mul, ← el_rat]
    congr 1 <;> ring
  · refine pos_of_product h hr hx (q := 2 * b ^ 2 - a ^ 2) (neg_nonneg.2 ha) hb
      (by simpa using hab) ?_
    rw [el_mul, ← el_rat]
    congr 1 <;> ring
  · have h1 : 0 < el (-a) (-b) :=
      el_pos usual root_pos (neg_nonneg.2 ha) (neg_nonneg.2 hb) (by simpa using hab)
    have h2 := _root_.add_pos hx h1
    rw [el_add, add_neg_cancel, add_neg_cancel, el_rat, Rat.cast_zero] at h2
    exact absurd h2 (lt_irrefl _)

/-- Part 3: an order with `√2 < 0` becomes one with `√2 > 0` if one compares `τ x` and `τ y`. -/
theorem small_two : lt = (fun x y => x < y) ∨ lt = fun x y => tau x < tau y := by
  have hne : (0 : Small) ≠ root := root_pos.ne
  refine (or_of_ne h hne).imp (small_unique h) fun hr => ?_
  have h1 := small_unique (h.comap tau) (by
    rw [map_zero, tau_root]
    exact neg_pos h hr)
  funext x y
  have h2 := congrFun (congrFun h1 (tau x)) (tau y)
  simpa only [tau_tau] using h2

end

theorem different : (fun x y : Small => x < y) ≠ fun x y => tau x < tau y := by
  intro h
  have h1 : tau 0 < tau root := (congrFun (congrFun h 0) root).mp root_pos
  exact lt_asymm h1 (by simpa only [Second] using second_root)

/-- Part 4. -/
theorem complex_none (lt : ℂ → ℂ → Prop) : ¬ IsFieldOrder lt := by
  intro h
  have h1 := sq_pos h (one_ne_zero (α := ℂ))
  have h2 := sq_pos h Complex.I_ne_zero
  have h3 := add_pos h h1 h2
  rw [Complex.I_sq, one_pow, add_neg_cancel] at h3
  exact h.irrefl _ h3

/-- The claim `m6`. -/
theorem certificate :
    -- in every ordered field the squares of the elements that are not `0` are positive
    (∀ (F : Type u) [Field F] (lt : F → F → Prop), IsFieldOrder lt → ∀ x, x ≠ 0 → lt 0 (x ^ 2)) ∧
    -- the usual order is the only one on the fractions
    (∀ lt : ℚ → ℚ → Prop, IsFieldOrder lt ↔ lt = fun x y => x < y) ∧
    -- on the field of the `a + b √2` there are exactly two: the usual one and the one by `tau`
    ((∀ lt : Small → Small → Prop,
        IsFieldOrder lt ↔ lt = (fun x y => x < y) ∨ lt = fun x y => tau x < tau y) ∧
      (fun x y : Small => x < y) ≠ (fun x y => tau x < tau y) ∧
      {lt : Small → Small → Prop | IsFieldOrder lt}.ncard = 2) ∧
    -- on the complex numbers there is none
    ¬ ∃ lt : ℂ → ℂ → Prop, IsFieldOrder lt := by
  have two (lt : Small → Small → Prop) :
      IsFieldOrder lt ↔ lt = (fun x y => x < y) ∨ lt = fun x y => tau x < tau y := by
    refine ⟨small_two, ?_⟩
    rintro (rfl | rfl)
    · exact usual
    · exact second_order
  refine ⟨fun F _ lt h x => sq_pos h, fun lt => ⟨rat_unique, ?_⟩, ⟨two, different, ?_⟩,
    fun ⟨lt, h⟩ => complex_none lt h⟩
  · rintro rfl
    exact usual
  · rw [show {lt : Small → Small → Prop | IsFieldOrder lt}
      = {fun x y => x < y, fun x y => tau x < tau y} from Set.ext two]
    exact Set.ncard_pair different

end Arche.Developments.ThreeBooks.Claim6

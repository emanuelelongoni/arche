import Arche.Developments.NinePlayers.Claim11
import Arche.Developments.NinePlayers.Claim5
import Arche.Developments.NinePlayers.Claim8
import Arche.Drills.Items.HalfOfGlass
import Arche.Lessons.Designs.Latin
import Arche.Lessons.GeoCoordinates.Finite
import Arche.Lessons.ProjectivePlanes.BruckRyser
import Arche.Lessons.ProjectivePlanes.Order
import Arche.Lessons.ProjectivePlanes.OverField

set_option autoImplicit false

namespace Arche.Drills.Items.OnePicture

/-!
Certificates for the drills of
`library/drills/dev.geo.projective.order.one-picture-in-common.yaml`.

A deck of cards, or a plane, is a relation `I p l`: the point (picture) `p` is on the line (card) `l`.
`IsPlane I` of the certificates for `dev.geo.projective.moulton.half-of-glass` is the definition of the
drills: two different points are on exactly one common line, two different lines have exactly one common
point, and there are four points, no three of them on a line. No numbers are assumed, and finiteness is
stated where it is used.
-/

open Arche.Lessons.ProjectivePlanes
open HalfOfGlass (IsPlane Figure)

/-! ### Counting a plane -/

section Counting
variable {P L : Type*} {I : P → L → Prop}

/-- For every point there is a line without it. -/
theorem exists_off (h : IsPlane I) (p : P) : ∃ l, ¬ I p l := by
  obtain ⟨a, b, c, d, F⟩ := h.four
  have : ∃ q, q ≠ p := by
    by_contra! H
    exact F.1 ((H a).trans (H b).symm)
  obtain ⟨q, hq⟩ := this
  obtain ⟨l, -, hl⟩ := h.sep q p hq
  exact ⟨l, hl⟩

/-- A line of a plane is determined by the points on it. -/
theorem lines_ext (h : IsPlane I) : Function.Injective fun l => {p | I p l} := by
  intro l m e
  by_contra n
  have e' : ∀ p, I p l ↔ I p m := fun p => Set.ext_iff.mp e p
  obtain ⟨x, ⟨xl, -⟩, u⟩ := h.meet l m n
  have only : ∀ p, I p l → p = x := fun p hp => u p ⟨hp, (e' p).1 hp⟩
  -- every line with two points contains `x`
  have key : ∀ {p q r}, p ≠ q → I p r → I q r → I x r := fun {p q r} pq hp hq => by
    have rl : r ≠ l := fun e => pq ((only p (e ▸ hp)).trans (only q (e ▸ hq)).symm)
    obtain ⟨y, ⟨yr, yl⟩, -⟩ := h.meet r l rl
    exact only y yl ▸ yr
  obtain ⟨a, b, c, d, ab, ac, -, bc, -, -, t⟩ := h.four
  obtain ⟨r, ⟨ar, br⟩, -⟩ := h.join a b ab
  obtain ⟨s, ⟨as, cs⟩, -⟩ := h.join a c ac
  obtain ⟨k, ⟨bk, ck⟩, -⟩ := h.join b c bc
  have rs : r ≠ s := fun e => (t r).1 ⟨ar, br, e ▸ cs⟩
  have xa : x = a := (h.meet r s rs).unique ⟨key ab ar br, key ac as cs⟩ ⟨ar, as⟩
  exact (t k).1 ⟨xa ▸ key bc bk ck, bk, ck⟩

/-- The numbers of a plane with finitely many points: there is `n ≥ 2` with `n + 1` points on every line,
`n + 1` lines through every point, and `n² + n + 1` points and lines. -/
theorem order_exists (h : IsPlane I) [Finite P] :
    ∃ n : ℕ, 2 ≤ n ∧ (∀ l, Nat.card {p // I p l} = n + 1) ∧
      (∀ p, Nat.card {l // I p l} = n + 1) ∧ Nat.card P = n ^ 2 + n + 1 ∧
      Nat.card L = n ^ 2 + n + 1 :=
  Order.certificate h.join h.meet (lines_ext h) h.four

/-- Any two lines of a plane have the same number of points. -/
theorem lines_same (h : IsPlane I) (l m : L) :
    Nat.card {p // I p l} = Nat.card {p // I p m} := by
  obtain ⟨a, b, c, d, F⟩ := h.four
  obtain ⟨p, h1, h2⟩ := Order.outside h.join h.meet F l m
  exact (Order.project h.join h.meet p l h1).symm.trans (Order.project h.join h.meet p m h2)

/-- A plane whose lines are finite and all have `n + 1` points has finitely many points and lines, and
`n` gives all its numbers. -/
theorem order_of_lines (h : IsPlane I) {n : ℕ} (hl : ∀ l, Nat.card {p // I p l} = n + 1) :
    Finite P ∧ Finite L ∧ 2 ≤ n ∧ (∀ p, Nat.card {l // I p l} = n + 1) ∧
      Nat.card P = n ^ 2 + n + 1 ∧ Nat.card L = n ^ 2 + n + 1 := by
  obtain ⟨a, -⟩ := h.four
  obtain ⟨l, off⟩ := exists_off h a
  have fa : Finite {l // I a l} := Nat.finite_of_card_ne_zero (by
    rw [Order.project h.join h.meet a l off, hl]; omega)
  have fl : ∀ l, Finite {p // I p l} := fun l => Nat.finite_of_card_ne_zero (by rw [hl]; omega)
  have fP : Finite P := by
    let f : (Σ l : {l // I a l}, {p // I p l.1}) → P := fun x => x.2.1
    refine Finite.of_surjective f fun p => ?_
    by_cases e : p = a
    · obtain ⟨b, hb⟩ : ∃ b, b ≠ a := by
        obtain ⟨x, y, -, -, xy, -⟩ := h.four
        by_contra! H
        exact xy ((H x).trans (H y).symm)
      obtain ⟨k, ⟨-, ak⟩, -⟩ := h.join b a hb
      exact ⟨⟨⟨k, ak⟩, ⟨p, e ▸ ak⟩⟩, rfl⟩
    · obtain ⟨k, ⟨pk, ak⟩, -⟩ := h.join p a e
      exact ⟨⟨⟨k, ak⟩, ⟨p, pk⟩⟩, rfl⟩
  obtain ⟨m, m2, h1, h2, h3, h4⟩ := order_exists h
  obtain rfl : m = n := by have := h1 l; rw [hl] at this; omega
  exact ⟨fP, Finite.of_injective _ (lines_ext h), m2, h2, h3, h4⟩

end Counting

section FieldPlane
open scoped LinearAlgebra.Projectivization

/-- The points and the lines of the projective plane over the field `K` are both the classes of non-zero
triples; the point `[x, y, z]` is on the line `[a, b, c]` if `ax + by + cz = 0`. -/
def FieldInc (K : Type*) [Field K] (p l : ℙ K (Fin 3 → K)) : Prop := p.orthogonal l

theorem fieldInc_isPlane (K : Type*) [Field K] : IsPlane (FieldInc K) := by
  obtain ⟨-, j, m, a, b, c, d, t1, t2, t3, t4⟩ := OverField.certificate K
  -- some line contains a given point, since that point is orthogonal to a second one
  have one : ∀ u : ℙ K (Fin 3 → K), ∃ l, u.orthogonal l := fun u => by
    by_cases e : u = Projectivization.mk K ![1, 0, 0] (by simp)
    · exact ⟨Projectivization.mk K ![0, 1, 0] (by simp), by
        subst e; simp [Projectivization.orthogonal_mk]⟩
    · exact (j _ _ e).exists.imp fun _ h => h.1
  have two : ∀ u v : ℙ K (Fin 3 → K), ∃ l, u.orthogonal l ∧ v.orthogonal l := fun u v => by
    by_cases e : u = v
    · exact (one u).imp fun _ h => ⟨h, e ▸ h⟩
    · exact (j u v e).exists
  have ne : ∀ {x y z : ℙ K (Fin 3 → K)}, OverField.triangle x y z → x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    intro x y z t
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · obtain ⟨l, h1, h2⟩ := two x z; exact t l h1 h1 h2
    · obtain ⟨l, h1, h2⟩ := two x y; exact t l h1 h2 h1
    · obtain ⟨l, h1, h2⟩ := two x y; exact t l h1 h2 h2
  exact ⟨j, m, a, b, c, d, (ne t1).1, (ne t1).2.1, (ne t2).2.1, (ne t1).2.2, (ne t2).2.2, (ne t3).2.2,
    fun l => ⟨fun h => t1 l h.1 h.2.1 h.2.2, fun h => t2 l h.1 h.2.1 h.2.2,
      fun h => t3 l h.1 h.2.1 h.2.2, fun h => t4 l h.1 h.2.1 h.2.2⟩⟩

/-- Over a field with `q` elements every line has `q + 1` points. -/
theorem fieldInc_lines (K : Type*) [Field K] [Finite K] :
    (∀ l, Nat.card {p // FieldInc K p l} = Nat.card K + 1) ∧
      Nat.card (ℙ K (Fin 3 → K)) = Nat.card K ^ 2 + Nat.card K + 1 := by
  have fin : Finite (ℙ K (Fin 3 → K)) := inferInstance
  obtain ⟨n, -, h1, -, h3, -⟩ := order_exists (fieldInc_isPlane K)
  have c := Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at c
  obtain rfl : n = Nat.card K := by
    rw [h3] at c
    generalize Nat.card K = q at *
    rcases lt_trichotomy n q with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  exact ⟨h1, h3⟩

/-- For every power `q` of a prime there is a plane with `q + 1` points on every line. -/
theorem exists_plane {q : ℕ} (hq : IsPrimePow q) :
    ∃ (P L : Type) (I : P → L → Prop), IsPlane I ∧ Finite P ∧
      (∀ l, Nat.card {p // I p l} = q + 1) ∧ Nat.card P = q ^ 2 + q + 1 := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  have c := GaloisField.card p k hk.ne'
  obtain ⟨h1, h2⟩ := fieldInc_lines (GaloisField p k)
  rw [c] at h1 h2
  exact ⟨_, _, FieldInc (GaloisField p k), fieldInc_isPlane _, inferInstance, h1, h2⟩

end FieldPlane

/-- Drill `dev.geo.projective.order.one-picture-in-common/ten-pictures`. The pictures are the points and
the cards are the lines. In every deck with the rules of the drill and `10` pictures on every card there
are `91` cards, and every picture is on `10` cards. It is not assumed that the deck is finite.
The other parts are the explanation: there are `91` pictures, every picture is missing on some card, and
if `p` is not on the card `c`, then each card with `p` shares exactly one picture with `c`, and each
picture of `c` is on exactly one card with `p`. The last part shows that there is such a deck. -/
theorem ten_pictures :
    (∀ (Picture Card : Type*) (I : Picture → Card → Prop), IsPlane I →
      (∀ c, Nat.card {p // I p c} = 10) →
      Nat.card Card = 91 ∧ (∀ p, Nat.card {c // I p c} = 10) ∧ Nat.card Picture = 91 ∧
      (∀ p, ∃ c, ¬ I p c) ∧
      ∀ p c, ¬ I p c → (∀ d, I p d → ∃! q, I q d ∧ I q c) ∧ ∀ q, I q c → ∃! d, I p d ∧ I q d) ∧
    1 + 10 * 9 = 91 ∧
    ∃ (Picture Card : Type) (I : Picture → Card → Prop), IsPlane I ∧
      ∀ c, Nat.card {p // I p c} = 10 := by
  refine ⟨fun P C I h ten => ?_, by norm_num, ?_⟩
  · obtain ⟨-, -, -, h1, h2, h3⟩ := order_of_lines h (n := 9) ten
    refine ⟨h3, h1, h2, exists_off h, fun p c off => ⟨fun d hd => ?_, fun q hq => ?_⟩⟩
    · exact h.meet d c fun e => off (e ▸ hd)
    · exact h.join p q fun e => off (e ▸ hq)
  · obtain ⟨P, L, I, h, -, h1, -⟩ := exists_plane (q := 9)
      ((isPrimePow_nat_iff 9).mpr ⟨3, 2, by norm_num, by norm_num, by norm_num⟩)
    exact ⟨P, L, I, h, h1⟩

/-- The number `m` is the number of points of a projective plane with finitely many points. -/
def IsNumberOfPoints (m : ℕ) : Prop :=
  ∃ (P L : Type) (I : P → L → Prop), IsPlane I ∧ Finite P ∧ Nat.card P = m

/-- The number `n² + n + 1` is odd. -/
theorem odd_order (n : ℕ) : Odd (n ^ 2 + n + 1) := by
  have := (Nat.even_mul_succ_self n).add_one
  rwa [show n ^ 2 + n + 1 = n * (n + 1) + 1 by ring]

/-- A plane with finitely many points has an odd number of points. -/
theorem card_odd {P L : Type*} {I : P → L → Prop} (h : IsPlane I) (_ : Finite P) :
    Odd (Nat.card P) := by
  obtain ⟨n, -, -, -, e, -⟩ := order_exists h
  rw [e]; exact odd_order n

/-- Drill `dev.geo.projective.order.one-picture-in-common/impossible-numbers`. The first part is the
reason: a projective plane with finitely many points has `n² + n + 1` points for some `n ≥ 2`, where
`n + 1` is the number of points on each line, and so it has an odd number of points. Hence no plane, in
any universe, has `50` or `100` points (options 1 and 3). The numbers `21`, `73` and `91` do occur, with
`n = 4`, `8` and `9`. The last part is the list of the explanation, for `n = 2, …, 10`. -/
theorem impossible_numbers :
    (∀ (P L : Type*) (I : P → L → Prop), IsPlane I → Finite P →
      (∃ n, 2 ≤ n ∧ (∀ l, Nat.card {p // I p l} = n + 1) ∧ Nat.card P = n ^ 2 + n + 1) ∧
      Odd (Nat.card P) ∧ Nat.card P ≠ 50 ∧ Nat.card P ≠ 100) ∧
    (IsNumberOfPoints 21 ∧ ¬ IsNumberOfPoints 50 ∧ IsNumberOfPoints 73 ∧ ¬ IsNumberOfPoints 100 ∧
      IsNumberOfPoints 91) ∧
    (21 = 4 ^ 2 + 4 + 1 ∧ 73 = 8 ^ 2 + 8 + 1 ∧ 91 = 9 ^ 2 + 9 + 1) ∧
    (∀ n : ℕ, Odd (n ^ 2 + n + 1)) ∧
    [2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun n => n ^ 2 + n + 1) =
      [7, 13, 21, 31, 43, 57, 73, 91, 111] := by
  have yes : ∀ q : ℕ, IsPrimePow q → IsNumberOfPoints (q ^ 2 + q + 1) := fun q hq => by
    obtain ⟨P, L, I, h, f, -, e⟩ := exists_plane hq
    exact ⟨P, L, I, h, f, e⟩
  have p4 : IsPrimePow 4 := (isPrimePow_nat_iff 4).mpr ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
  have p8 : IsPrimePow 8 := (isPrimePow_nat_iff 8).mpr ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
  have p9 : IsPrimePow 9 := (isPrimePow_nat_iff 9).mpr ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
  refine ⟨fun P L I h f => ⟨?_, card_odd h f, fun e => ?_, fun e => ?_⟩,
    ⟨yes 4 p4, ?_, yes 8 p8, ?_, yes 9 p9⟩, by norm_num, odd_order, by decide⟩
  · obtain ⟨n, n2, h1, -, e, -⟩ := order_exists h
    exact ⟨n, n2, h1, e⟩
  · have := card_odd h f; rw [e] at this; exact absurd this (by decide)
  · have := card_odd h f; rw [e] at this; exact absurd this (by decide)
  · rintro ⟨P, L, I, h, f, e⟩
    have := card_odd h f; rw [e] at this; exact absurd this (by decide)
  · rintro ⟨P, L, I, h, f, e⟩
    have := card_odd h f; rw [e] at this; exact absurd this (by decide)

/-! ### Squares and cards -/

/-- Drill `dev.geo.projective.order.one-picture-in-common/find-the-place`. Rows and columns have the
numbers `0, …, 6`. The first table has the entry `1` and the second the entry `4` at the place in the row
`3` and the column `2`, and at no other place. The other parts are the explanation: the difference of the
two entries leaves the same remainder as `x`, the number `-5 = 1 - 2 · 3` leaves the remainder `2`, and
the test. The last part answers the wrong belief: every pair of entries stands at exactly one place. -/
theorem find_the_place :
    (∀ x y : Fin 7, (2 * x.1 + y.1) % 7 = 1 ∧ (3 * x.1 + y.1) % 7 = 4 ↔ x = 3 ∧ y = 2) ∧
    (∀ x y : ℕ, (((3 * x + y) % 7 : ℕ) - ((2 * x + y) % 7 : ℕ) : ℤ) ≡ x [ZMOD 7]) ∧
    ((1 - 2 * 3 : ℤ) = -5 ∧ (-5 : ℤ) % 7 = 2) ∧
    ((2 * 3 + 2 = 8 ∧ 8 % 7 = 1) ∧ 3 * 3 + 2 = 11 ∧ 11 % 7 = 4) ∧
    ∀ a b : Fin 7, ∃ x y : Fin 7, ∀ u v : Fin 7,
      ((2 * u.1 + v.1) % 7 = a.1 ∧ (3 * u.1 + v.1) % 7 = b.1) ↔ u = x ∧ v = y := by
  refine ⟨by decide +kernel, fun x y => ?_, by decide, by decide, by decide +kernel⟩
  unfold Int.ModEq
  omega

/-- The table with `n` rows and `n` columns, numbered from `0` to `n - 1`, that has the remainder of
`mx + y` after division by `n` in the row `x` and the column `y`, is a Latin square: every remainder
occurs once in each row and once in each column. -/
def IsLatin (n m : ℕ) : Prop :=
  (∀ x < n, ∀ r < n, ∃! y, y < n ∧ (m * x + y) % n = r) ∧
    ∀ y < n, ∀ r < n, ∃! x, x < n ∧ (m * x + y) % n = r

/-- Drill `dev.geo.projective.order.one-picture-in-common/which-are-latin`. The options 0, 3 and 4 are
Latin squares, the options 1 and 2 are not. The other parts are the explanation, for every `n > 0` and
every `m`: in a row every remainder occurs once; two entries of a column are equal exactly if `n` divides
`m(x - x')`; the table is a Latin square exactly if `m` and `n` have no common divisor except `1`; and
for a common divisor `d > 1` the row `n/d` is different from the row `0` and has the same entries. The
last part is what stands in the column `y = 0` for the two wrong options. -/
theorem which_are_latin :
    (IsLatin 6 5 ∧ ¬ IsLatin 6 2 ∧ ¬ IsLatin 9 3 ∧ IsLatin 9 4 ∧ IsLatin 8 3) ∧
    (∀ n m : ℕ, 0 < n →
      (∀ x < n, ∀ r < n, ∃! y, y < n ∧ (m * x + y) % n = r) ∧
      (∀ x x' y : ℕ, (m * x + y) % n = (m * x' + y) % n ↔ (n : ℤ) ∣ m * (x - x')) ∧
      (IsLatin n m ↔ Nat.Coprime m n) ∧
      ∀ d, 1 < d → d ∣ m → d ∣ n → 0 < n / d ∧ n / d < n ∧
        ∀ y, (m * (n / d) + y) % n = (m * 0 + y) % n) ∧
    (List.range 6).map (fun x => (2 * x + 0) % 6) = [0, 2, 4, 0, 2, 4] ∧
    (List.range 9).map (fun x => (3 * x + 0) % 9) = [0, 3, 6, 0, 3, 6, 0, 3, 6] := by
  have row : ∀ n m : ℕ, 0 < n → ∀ x < n, ∀ r < n, ∃! y, y < n ∧ (m * x + y) % n = r := by
    intro n m hn x _ r hr
    have fin : Function.Injective fun y : Fin n => (⟨(m * x + y) % n, Nat.mod_lt _ hn⟩ : Fin n) := by
      intro y z e
      have e' : m * x + y ≡ m * x + z [MOD n] := congrArg Fin.val e
      exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ e') y.2 z.2)
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective fin ⟨r, hr⟩
    refine ⟨y, ⟨y.2, congrArg Fin.val hy⟩, fun z hz => ?_⟩
    exact congrArg Fin.val (fin (a₁ := ⟨z, hz.1⟩) (a₂ := y)
      (Fin.ext (hz.2.trans (congrArg Fin.val hy).symm)))
  have col : ∀ n m x x' y : ℕ, (m * x + y) % n = (m * x' + y) % n ↔ (n : ℤ) ∣ m * (x - x') := by
    intro n m x x' y
    change m * x + y ≡ m * x' + y [MOD n] ↔ _
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd]
    push_cast
    rw [show (m : ℤ) * x + y - (m * x' + y) = m * (x - x') by ring]
  have zero : ∀ n m : ℕ, 0 < n → ∀ d, 1 < d → d ∣ m → d ∣ n → 0 < n / d ∧ n / d < n ∧
      ∀ y, (m * (n / d) + y) % n = (m * 0 + y) % n := by
    rintro n m hn d hd ⟨k, rfl⟩ ⟨t, rfl⟩
    have d0 : 0 < d := by omega
    have t0 : 0 < t := Nat.pos_of_mul_pos_left hn
    rw [Nat.mul_div_cancel_left _ d0]
    refine ⟨t0, by nlinarith, fun y => ?_⟩
    rw [show d * k * t + y = y + d * t * k by ring, Nat.add_mul_mod_self_left]
    simp
  have iff : ∀ n m : ℕ, 0 < n → (IsLatin n m ↔ Nat.Coprime m n) := by
    intro n m hn
    constructor
    · intro h
      by_contra c
      have g : 1 < Nat.gcd m n := by
        have := Nat.gcd_pos_of_pos_right m hn
        unfold Nat.Coprime at c
        omega
      obtain ⟨h1, h2, h3⟩ := zero n m hn _ g (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n)
      have := (h.2 0 hn ((m * 0 + 0) % n) (Nat.mod_lt _ hn)).unique ⟨h2, h3 0⟩ ⟨hn, rfl⟩
      omega
    · intro c
      refine ⟨row n m hn, fun y _ r hr => ?_⟩
      have fin : Function.Injective
          fun x : Fin n => (⟨(m * x + y) % n, Nat.mod_lt _ hn⟩ : Fin n) := by
        intro x z e
        have e' : m * x + y ≡ m * z + y [MOD n] := congrArg Fin.val e
        exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime
          c.symm (Nat.ModEq.add_right_cancel' _ e')) x.2 z.2)
      obtain ⟨x, hx⟩ := Finite.surjective_of_injective fin ⟨r, hr⟩
      refine ⟨x, ⟨x.2, congrArg Fin.val hx⟩, fun z hz => ?_⟩
      exact congrArg Fin.val (fin (a₁ := ⟨z, hz.1⟩) (a₂ := x)
        (Fin.ext (hz.2.trans (congrArg Fin.val hx).symm)))
  refine ⟨?_, fun n m hn => ⟨row n m hn, col n m, iff n m hn, zero n m hn⟩, by decide, by decide⟩
  rw [iff 6 5 (by norm_num), iff 6 2 (by norm_num), iff 9 3 (by norm_num), iff 9 4 (by norm_num),
    iff 8 3 (by norm_num)]
  decide

section Deck

/-- The six classes of cards: `none` is the class of the rows, `some none` the class of the columns, and
`some (some k)` the class of the square with the number `k`. -/
abbrev Cls : Type := Option (Option (Fin 4))

/-- The pictures of the deck: the `25` places, and one new picture for each class. -/
abbrev Picture : Type := (Fin 5 × Fin 5) ⊕ Cls

/-- The number that the place `(x, y)` has in a class: its row, its column, or its entry in a square. -/
def number (sq : Fin 4 → Fin 5 → Fin 5 → Fin 5) : Cls → Fin 5 × Fin 5 → Fin 5
  | none, q => q.1
  | some none, q => q.2
  | some (some k), q => sq k q.1 q.2

/-- The places on the card with the number `s` in the class `c`: a row, a column, or the places of one
entry in one of the squares. -/
def places (sq : Fin 4 → Fin 5 → Fin 5 → Fin 5) (c : Cls) (s : Fin 5) : Set (Fin 5 × Fin 5) :=
  {q | number sq c q = s}

/-- The finished cards, as sets of pictures: the places of a row, of a column, or of an entry, with the new
picture of the class; and one more card with all new pictures. -/
def deck (sq : Fin 4 → Fin 5 → Fin 5 → Fin 5) : Set (Set Picture) :=
  {A | (∃ c s, A = insert (Sum.inr c) (Sum.inl '' places sq c s)) ∨ A = Set.range Sum.inr}

/-- A table with `5` rows and `5` columns is a Latin square: every entry occurs exactly once in each row
and exactly once in each column. -/
def Latin5 (t : Fin 5 → Fin 5 → Fin 5) : Prop :=
  (∀ x e, ∃! y, t x y = e) ∧ ∀ y e, ∃! x, t x y = e

/-- If one lays the two tables on each other, every pair of entries occurs exactly once. -/
def Orthogonal5 (t u : Fin 5 → Fin 5 → Fin 5) : Prop :=
  ∀ e f, ∃! q : Fin 5 × Fin 5, t q.1 q.2 = e ∧ u q.1 q.2 = f

variable {sq : Fin 4 → Fin 5 → Fin 5 → Fin 5}

open Arche.Lessons.Designs in
/-- Cards of different classes have exactly one place in common, and two places are together on a card. -/
theorem net (lat : ∀ k, Latin5 (sq k)) (ort : ∀ k k', k ≠ k' → Orthogonal5 (sq k) (sq k')) :
    (∀ c d, c ≠ d → Function.Bijective fun q => (number sq c q, number sq d q)) ∧
    ∀ p q, p ≠ q → ∃ c, number sq c p = number sq c q := by
  let M : Latin.MOLS (Fin 5) (Fin 4) :=
    { entry := sq
      row := fun k x y y' e => ((lat k).1 x (sq k x y')).unique e rfl
      col := fun k y x x' e => ((lat k).2 y (sq k x' y)).unique e rfl
      orth := fun k k' n x y u v e f => by
        have := (ort k k' n (sq k u v) (sq k' u v)).unique (y₁ := (x, y)) (y₂ := (u, v))
          ⟨e, f⟩ ⟨rfl, rfl⟩
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩ }
  have e : (Latin.grid M).label = number sq := by
    funext c q
    rcases c with _ | _ | k <;> rfl
  have a := (Latin.grid M).cross
  have b : Latin.Joined (Latin.grid M) := Latin.fill _ (by simp) (by simp)
  unfold Latin.Joined at b
  rw [e] at a b
  exact ⟨a, b⟩

/-- The cards of the deck, numbered. -/
def cardOf (sq : Fin 4 → Fin 5 → Fin 5 → Fin 5) : Option (Cls × Fin 5) → Set Picture
  | none => Set.range Sum.inr
  | some (c, s) => insert (Sum.inr c) (Sum.inl '' places sq c s)

theorem deck_eq (sq : Fin 4 → Fin 5 → Fin 5 → Fin 5) : deck sq = Set.range (cardOf sq) := by
  ext A
  constructor
  · rintro (⟨c, s, rfl⟩ | rfl)
    · exact ⟨some (c, s), rfl⟩
    · exact ⟨none, rfl⟩
  · rintro ⟨_ | ⟨c, s⟩, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨c, s, rfl⟩

@[simp] theorem inl_some {q : Fin 5 × Fin 5} {c : Cls} {s : Fin 5} :
    Sum.inl q ∈ cardOf sq (some (c, s)) ↔ number sq c q = s := by simp [cardOf, places]
@[simp] theorem inr_some {d c : Cls} {s : Fin 5} :
    Sum.inr d ∈ cardOf sq (some (c, s)) ↔ d = c := by simp [cardOf]
@[simp] theorem inl_none {q : Fin 5 × Fin 5} : Sum.inl q ∉ cardOf sq none := by simp [cardOf]
@[simp] theorem inr_none {d : Cls} : Sum.inr d ∈ cardOf sq none := by simp [cardOf]

theorem cardOf_isPlane (lat : ∀ k, Latin5 (sq k))
    (ort : ∀ k k', k ≠ k' → Orthogonal5 (sq k) (sq k')) :
    IsPlane fun (p : Picture) (l : Option (Cls × Fin 5)) => p ∈ cardOf sq l := by
  obtain ⟨cross, joined⟩ := net lat ort
  have only : ∀ {p q c d}, p ≠ q → number sq c p = number sq c q → number sq d p = number sq d q →
      c = d := fun {p q c d} n h1 h2 => by
    by_contra e
    exact n ((cross c d e).1 (Prod.ext h1 h2))
  refine ⟨?_, ?_, ?_⟩
  · rintro (p | c) (q | d) n
    · obtain ⟨c, hc⟩ := joined p q (by simpa using n)
      refine ⟨some (c, number sq c p), by simp [hc], ?_⟩
      rintro (_ | ⟨d, s⟩) ⟨h1, h2⟩
      · exact (inl_none h1).elim
      · rw [inl_some] at h1 h2
        obtain rfl := only (by simpa using n) hc (h1.trans h2.symm)
        rw [h1]
    · refine ⟨some (d, number sq d p), by simp, ?_⟩
      rintro (_ | ⟨e, s⟩) ⟨h1, h2⟩
      · exact (inl_none h1).elim
      · rw [inl_some] at h1; rw [inr_some] at h2
        subst h2; rw [h1]
    · refine ⟨some (c, number sq c q), by simp, ?_⟩
      rintro (_ | ⟨e, s⟩) ⟨h1, h2⟩
      · exact (inl_none h2).elim
      · rw [inl_some] at h2; rw [inr_some] at h1
        subst h1; rw [h2]
    · refine ⟨none, by simp, ?_⟩
      rintro (_ | ⟨e, s⟩) ⟨h1, h2⟩
      · rfl
      · rw [inr_some] at h1 h2
        exact (n (by rw [h1, h2])).elim
  · rintro (_ | ⟨c, s⟩) (_ | ⟨d, t⟩) n
    · exact (n rfl).elim
    · refine ⟨.inr d, by simp, ?_⟩
      rintro (q | e) ⟨h1, h2⟩
      · exact (inl_none h1).elim
      · rw [inr_some.1 h2]
    · refine ⟨.inr c, by simp, ?_⟩
      rintro (q | e) ⟨h1, h2⟩
      · exact (inl_none h2).elim
      · rw [inr_some.1 h1]
    · by_cases e : c = d
      · subst e
        refine ⟨.inr c, by simp, ?_⟩
        rintro (q | e) ⟨h1, h2⟩
        · rw [inl_some] at h1 h2
          exact (n (by rw [← h1, ← h2])).elim
        · rw [inr_some.1 h1]
      · obtain ⟨q, hq⟩ := (cross c d e).2 (s, t)
        obtain ⟨h1, h2⟩ := Prod.mk.inj hq
        refine ⟨.inl q, by simp [h1, h2], ?_⟩
        rintro (p | f) ⟨h3, h4⟩
        · rw [inl_some] at h3 h4
          exact congrArg Sum.inl ((cross c d e).1 (Prod.ext (h3.trans h1.symm) (h4.trans h2.symm)))
        · exact (e ((inr_some.1 h3).symm.trans (inr_some.1 h4))).elim
  · -- two places of one row are only on the card of this row
    have row : ∀ x l, Sum.inl (x, 0) ∈ cardOf sq l → Sum.inl (x, 1) ∈ cardOf sq l →
        l = some (none, x) := by
      rintro x (_ | ⟨c, s⟩) h1 h2
      · exact (inl_none h1).elim
      · rw [inl_some] at h1 h2
        obtain rfl := only (c := c) (d := none) (p := (x, 0)) (q := (x, 1)) (by simp)
          (h1.trans h2.symm) rfl
        rw [← h1]; rfl
    have off : ∀ x z y l, x ≠ z → Sum.inl (x, 0) ∈ cardOf sq l → Sum.inl (x, 1) ∈ cardOf sq l →
        Sum.inl (z, y) ∉ cardOf sq l := by
      intro x z y l n h1 h2 h3
      rw [row x l h1 h2, inl_some] at h3
      exact n (Eq.symm h3)
    refine ⟨.inl (0, 0), .inl (0, 1), .inl (1, 0), .inl (1, 1), by simp, by simp, by simp, by simp,
      by simp, by simp, fun l => ⟨?_, ?_, ?_, ?_⟩⟩
    · exact fun h => off 0 1 0 l (by simp) h.1 h.2.1 h.2.2
    · exact fun h => off 0 1 1 l (by simp) h.1 h.2.1 h.2.2
    · exact fun h => off 1 0 0 l (by simp) h.2.1 h.2.2 h.1
    · exact fun h => off 1 0 1 l (by simp) h.2.1 h.2.2 h.1

/-- Drill `dev.geo.projective.order.one-picture-in-common/from-squares-to-cards`. For any four Latin
squares with `5` rows and `5` columns, any two of them orthogonal, the finished deck has `31` cards, and
each card shows `6` pictures. The other parts are the explanation: there are `6` classes of `5` cards, a card
shows `5` places before the new picture is printed on it, two different cards have no place in common exactly
if they are of the same class, there are `31` pictures, and the deck is a projective plane. The last part
shows that there are four such squares: the remainders of `mx + y` for `m = 1, 2, 3, 4`. -/
theorem from_squares_to_cards :
    (∀ sq : Fin 4 → Fin 5 → Fin 5 → Fin 5, (∀ k, Latin5 (sq k)) →
      (∀ k k', k ≠ k' → Orthogonal5 (sq k) (sq k')) →
      ((deck sq).ncard = 31 ∧ ∀ A ∈ deck sq, A.ncard = 6) ∧
      (Nat.card Cls = 6 ∧ (∀ c, (Set.range (places sq c)).ncard = 5) ∧
        (∀ c s, (places sq c s).ncard = 5) ∧
        ∀ c s d t, places sq c s ≠ places sq d t →
          (Disjoint (places sq c s) (places sq d t) ↔ c = d)) ∧
      Nat.card Picture = 31 ∧ IsPlane fun (p : Picture) (A : deck sq) => p ∈ A.1) ∧
    (2 + 4 = 6 ∧ 6 * 5 + 1 = 31 ∧ 25 + 5 + 1 = 31) ∧
    ∃ sq : Fin 4 → Fin 5 → Fin 5 → Fin 5, (∀ k x y, (sq k x y).1 = ((k.1 + 1) * x.1 + y.1) % 5) ∧
      (∀ k, Latin5 (sq k)) ∧ ∀ k k', k ≠ k' → Orthogonal5 (sq k) (sq k') := by
  refine ⟨fun sq lat ort => ?_, by norm_num, ?_⟩
  · have h := cardOf_isPlane lat ort
    obtain ⟨cross, -⟩ := net lat ort
    have cP : Nat.card Picture = 31 := by simp [Nat.card_eq_fintype_card]
    obtain ⟨n, -, h1, -, h3, h4⟩ := order_exists h
    obtain rfl : n = 5 := by rw [cP] at h3; nlinarith
    have inj : Function.Injective (cardOf sq) := lines_ext h
    have six : ∀ l, (cardOf sq l).ncard = 6 := fun l => h1 l
    have five : ∀ c s, (places sq c s).ncard = 5 := fun c s => by
      have := six (some (c, s))
      change (insert (Sum.inr c) (Sum.inl '' places sq c s) : Set Picture).ncard = 6 at this
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _ Sum.inl_injective]
        at this
      omega
    refine ⟨⟨?_, ?_⟩, ⟨by simp [Nat.card_eq_fintype_card], fun c => ?_, five, ?_⟩, cP, ?_⟩
    · rw [deck_eq, ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ]
      exact h4
    · rw [deck_eq]; rintro _ ⟨l, rfl⟩; exact six l
    · have : Function.Injective (places sq c) := fun s t e => by
        obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero (s := places sq c s) (by rw [five]; simp)
        exact (Eq.symm hq).trans (e ▸ hq : q ∈ places sq c t)
      rw [← Set.image_univ, Set.ncard_image_of_injective _ this, Set.ncard_univ]; simp
    · intro c s d t n
      constructor
      · intro dis
        by_contra e
        obtain ⟨q, hq⟩ := (cross c d e).2 (s, t)
        obtain ⟨a, b⟩ := Prod.mk.inj hq
        exact Set.disjoint_left.1 dis a b
      · rintro rfl
        exact Set.disjoint_left.2 fun q a b => n (by rw [← show _ = s from a, ← show _ = t from b])
    · rw [deck_eq]
      let e := Equiv.ofInjective _ inj
      refine ⟨fun p q n => ?_, fun A B n => ?_, ?_⟩
      · obtain ⟨l, hl, u⟩ := h.join p q n
        refine ⟨e l, hl, fun B hB => ?_⟩
        obtain ⟨m, rfl⟩ := e.surjective B
        rw [u m hB]
      · obtain ⟨l, rfl⟩ := e.surjective A
        obtain ⟨m, rfl⟩ := e.surjective B
        exact h.meet l m fun k => n (by rw [k])
      · obtain ⟨a, b, c, d, n1, n2, n3, n4, n5, n6, t⟩ := h.four
        refine ⟨a, b, c, d, n1, n2, n3, n4, n5, n6, fun A => ?_⟩
        obtain ⟨l, rfl⟩ := e.surjective A
        exact t l
  · refine ⟨fun k x y => ⟨((k.1 + 1) * x.1 + y.1) % 5, Nat.mod_lt _ (by norm_num)⟩,
      fun _ _ _ => rfl, ?_, ?_⟩
    · unfold Latin5 ExistsUnique; decide +kernel
    · unfold Orthogonal5 ExistsUnique; decide +kernel

end Deck

/-! ### What the squares forbid -/

section Exclude
variable {P L : Type*} {I : P → L → Prop}

/-- There is a projective plane with `n + 1` points on each line. -/
def PlaneOfOrder (n : ℕ) : Prop :=
  ∃ (P L : Type) (I : P → L → Prop), IsPlane I ∧ ∀ l, Nat.card {p // I p l} = n + 1

/-- The number `n` is a sum of two squares of whole numbers. The number `0` is allowed. -/
def TwoSquares (n : ℕ) : Prop := ∃ a b : ℤ, (n : ℤ) = a ^ 2 + b ^ 2

open Configuration in
/-- The theorem of Bruck and Ryser, as the drills state it. -/
theorem bruck_ryser (h : IsPlane I) {n : ℕ} (hl : ∀ l, Nat.card {p // I p l} = n + 1)
    (rem : n % 4 = 1 ∨ n % 4 = 2) : TwoSquares n := by
  classical
  obtain ⟨fP, fL, -, -, -, -⟩ := order_of_lines h hl
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  let _ : Membership P L := ⟨fun l p => I p l⟩
  obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, t⟩ := h.four
  let _ : ProjectivePlane P L :=
    { exists_point := fun l => by
        by_contra! H
        exact (t l).1 ⟨H a, H b, H c⟩
      exists_line := exists_off h
      eq_or_eq := fun {p q l m} h1 h2 h3 h4 => by
        by_contra! e
        exact e.2 ((h.join p q e.1).unique ⟨h1, h2⟩ ⟨h3, h4⟩)
      mkPoint := fun {l m} n => (h.meet l m n).choose
      mkPoint_ax := fun {l m} n => (h.meet l m n).choose_spec.1
      mkLine := fun {p q} n => (h.join p q n).choose
      mkLine_ax := fun {p q} n => (h.join p q n).choose_spec.1
      exists_config := by
        obtain ⟨r, ⟨ar, br⟩, -⟩ := h.join a b ab
        obtain ⟨s, ⟨bs, cs⟩, -⟩ := h.join b c bc
        obtain ⟨k, ⟨ck, dk⟩, -⟩ := h.join c d cd
        -- `b` is on `ab` and `bc`, and `c` on `bc` but not on `ab`
        obtain ⟨u, ⟨au, du⟩, -⟩ := h.join a d ad
        exact ⟨d, b, c, u, s, r, fun x => (t s).2.2.2 ⟨bs, cs, x⟩, fun x => (t r).2.1 ⟨ar, br, x⟩,
          fun x => (t u).2.1 ⟨au, x, du⟩, bs, br, fun x => (t u).2.2.1 ⟨au, x, du⟩, cs,
          fun x => (t r).1 ⟨ar, br, x⟩⟩ }
  have ord : ProjectivePlane.order P L = n := by
    obtain ⟨r₀, -⟩ := exists_off h a
    have e : Nat.card {p // I p r₀} = _ := ProjectivePlane.pointCount_eq (P := P) r₀
    rw [hl] at e; omega
  exact BruckRyser.integerSquares P L n ord rem

/-- No plane has `n + 1` points on each line, if `n` leaves the remainder `1` or `2` after division by `4`
and is not a sum of two squares. This is what the theorem of Bruck and Ryser excludes. -/
def Excluded (n : ℕ) : Prop := (n % 4 = 1 ∨ n % 4 = 2) ∧ ¬ TwoSquares n

theorem not_twoSquares {n : ℕ} (hn : n < 25) (h : ∀ a < 5, ∀ b < 5, n ≠ a ^ 2 + b ^ 2) :
    ¬ TwoSquares n := by
  rintro ⟨a, b, e⟩
  have e' : n = a.natAbs ^ 2 + b.natAbs ^ 2 := by zify; simpa using e
  have small : ∀ x : ℕ, x ^ 2 < 25 → x < 5 := fun x hx => by nlinarith
  exact h _ (small _ (by omega)) _ (small _ (by omega)) e'

/-- Drill `dev.geo.projective.order.one-picture-in-common/which-are-excluded`. The first part is the theorem
as the drill quotes it, and the second its use: it excludes the numbers `n` with the remainder `1` or `2`
that are not sums of two squares. Among the five numbers these are exactly `14` and `21`. The other parts
are the explanation: `25 = 25 + 0` and `18 = 9 + 9` satisfy the condition, `12` leaves the remainder `0`,
although it is no sum of two squares. For `n = 25` there even is a plane. -/
theorem which_are_excluded :
    (∀ (P L : Type*) (I : P → L → Prop), IsPlane I → ∀ n, (∀ l, Nat.card {p // I p l} = n + 1) →
      (n % 4 = 1 ∨ n % 4 = 2 → TwoSquares n) ∧ ¬ Excluded n) ∧
    (¬ Excluded 25 ∧ ¬ Excluded 12 ∧ Excluded 14 ∧ ¬ Excluded 18 ∧ Excluded 21) ∧
    (¬ PlaneOfOrder 14 ∧ ¬ PlaneOfOrder 21) ∧
    ((14 % 4 = 2 ∧ ¬ TwoSquares 14) ∧ (21 % 4 = 1 ∧ ¬ TwoSquares 21) ∧
      (25 = 5 ^ 2 + 0 ^ 2 ∧ TwoSquares 25) ∧ (18 = 3 ^ 2 + 3 ^ 2 ∧ TwoSquares 18) ∧
      12 % 4 = 0 ∧ ¬ TwoSquares 12) ∧
    PlaneOfOrder 25 := by
  have t14 : ¬ TwoSquares 14 := not_twoSquares (by norm_num) (by decide)
  have t21 : ¬ TwoSquares 21 := not_twoSquares (by norm_num) (by decide)
  have t12 : ¬ TwoSquares 12 := not_twoSquares (by norm_num) (by decide)
  have t25 : TwoSquares 25 := ⟨5, 0, by norm_num⟩
  have t18 : TwoSquares 18 := ⟨3, 3, by norm_num⟩
  have e14 : Excluded 14 := ⟨by norm_num, t14⟩
  have e21 : Excluded 21 := ⟨by norm_num, t21⟩
  refine ⟨fun P L I h n hl => ⟨bruck_ryser h hl, fun e => e.2 (bruck_ryser h hl e.1)⟩,
    ⟨fun e => e.2 t25, fun e => by simp [Excluded] at e, e14, fun e => e.2 t18, e21⟩,
    ⟨?_, ?_⟩, ⟨⟨by norm_num, t14⟩, ⟨by norm_num, t21⟩, ⟨by norm_num, t25⟩, ⟨by norm_num, t18⟩,
      by norm_num, t12⟩, ?_⟩
  · rintro ⟨P, L, I, h, hl⟩; exact e14.2 (bruck_ryser h hl e14.1)
  · rintro ⟨P, L, I, h, hl⟩; exact e21.2 (bruck_ryser h hl e21.1)
  · obtain ⟨P, L, I, h, -, h1, -⟩ := exists_plane (q := 25)
      ((isPrimePow_nat_iff 25).mpr ⟨5, 2, by norm_num, by norm_num, by norm_num⟩)
    exact ⟨P, L, I, h, h1⟩

open Classical in
/-- Add up the numbers `x` along each line, and square: the sum of the squares is `n` times the sum of the
squares of the numbers, plus the square of their sum. -/
theorem sum_squares [Fintype P] [Fintype L] (j : ∀ p q, p ≠ q → ∃! l, I p l ∧ I q l) {n : ℕ}
    (hp : ∀ p, Nat.card {l // I p l} = n + 1) (x : P → ℤ) :
    ∑ l, (∑ p with I p l, x p) ^ 2 = n * ∑ p, x p ^ 2 + (∑ p, x p) ^ 2 := by
  have gram : ∀ p q, ∑ l, (if I p l ∧ I q l then (1 : ℤ) else 0) = (if p = q then (n : ℤ) else 0) + 1 := by
    intro p q
    by_cases e : p = q
    · subst e
      have := hp p
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
      simp [this]
    · obtain ⟨l, hl, u⟩ := j p q e
      rw [Finset.sum_eq_single l (fun m _ hm => ite_eq_right fun h => hm (u m h)) (by simp)]
      simp [hl, e]
  calc ∑ l, (∑ p with I p l, x p) ^ 2
      = ∑ l, ∑ p, ∑ q, (if I p l ∧ I q l then (1 : ℤ) else 0) * (x p * x q) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_filter, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        by_cases h1 : I p l <;> by_cases h2 : I q l <;> simp [h1, h2]
    _ = ∑ p, ∑ q, ((if p = q then (n : ℤ) else 0) + 1) * (x p * x q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_mul, gram]
    _ = _ := by
        simp only [add_mul, one_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        rw [sq (∑ p, x p), Finset.sum_mul_sum, Finset.mul_sum]
        simp only [sq]

open Classical in
/-- Drill `dev.geo.projective.order.one-picture-in-common/two-pictures-count`. In every projective plane
with `13` points, where `p` has the number `2`, a different point `q` the number `1` and all others `0`, the
sum of the squares of the sums along the lines is `24`. Such a plane has `13` lines, `4` points on every line
and `4` lines through every point, so these need not be assumed. The other parts are the explanation: one
line has the sum `3`, three have `2`, three have `1` and six have `0`; and the general formula, for every
plane with `n + 1` points on each line and all whole numbers. The last part shows that there is such a
plane. -/
theorem two_pictures_count :
    (∀ (P L : Type*) [Fintype P] [Fintype L] (I : P → L → Prop), IsPlane I → Nat.card P = 13 →
      (Nat.card L = 13 ∧ (∀ l, Nat.card {p // I p l} = 4) ∧ ∀ p, Nat.card {l // I p l} = 4) ∧
      ∀ (p q : P) (x : P → ℤ), p ≠ q → x p = 2 → x q = 1 → (∀ r, r ≠ p → r ≠ q → x r = 0) →
        ∑ l, (∑ r with I r l, x r) ^ 2 = 24 ∧
        (∀ l, ∑ r with I r l, x r = (if I p l then 2 else 0) + if I q l then 1 else 0) ∧
        Nat.card {l // I p l ∧ I q l} = 1 ∧ Nat.card {l // I p l ∧ ¬ I q l} = 3 ∧
        Nat.card {l // ¬ I p l ∧ I q l} = 3 ∧ Nat.card {l // ¬ I p l ∧ ¬ I q l} = 6) ∧
    (∀ (P L : Type*) [Fintype P] [Fintype L] (I : P → L → Prop), IsPlane I → ∀ n : ℕ,
      (∀ l, Nat.card {p // I p l} = n + 1) → ∀ x : P → ℤ,
        ∑ l, (∑ p with I p l, x p) ^ 2 = n * ∑ p, x p ^ 2 + (∑ p, x p) ^ 2) ∧
    (9 + 3 * 4 + 3 * 1 = 24 ∧ 3 * (4 + 1) + 3 ^ 2 = 24) ∧
    ∃ (P L : Type) (I : P → L → Prop), IsPlane I ∧ Finite P ∧ Nat.card P = 13 := by
  refine ⟨fun P L _ _ I h c => ?_, fun P L _ _ I h n hl x => ?_, by norm_num, ?_⟩
  · obtain ⟨n, -, h1, h2, h3, h4⟩ := order_exists h
    obtain rfl : n = 3 := by rw [c] at h3; nlinarith
    refine ⟨⟨h4, h1, h2⟩, fun p q x n xp xq x0 => ?_⟩
    have split : ∀ f : P → ℤ, (∀ r, r ≠ p → r ≠ q → f r = 0) → ∑ r, f r = f p + f q := fun f hf => by
      rw [← Finset.sum_pair n]
      refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact hf r hr.1 hr.2
    have both : Nat.card {l // I p l ∧ I q l} = 1 := by
      obtain ⟨l, hl, u⟩ := h.join p q n
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext ((u _ a.2).trans (u _ b.2).symm)⟩, ⟨l, hl⟩⟩
    have cp := h2 p
    have cq := h2 q
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at both cp cq h4 ⊢
    have s1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (I p)) (I q)
    have s2 : (Finset.univ.filter fun l => I p l ∧ I q l).card +
        (Finset.univ.filter fun l => ¬ I p l ∧ I q l).card = (Finset.univ.filter (I q)).card := by
      rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (I q)) (I p)]
      simp only [Finset.filter_filter, and_comm]
    have s3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L)) (I p)
    have s4 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun l => ¬ I p l) (I q)
    simp only [Finset.filter_filter] at s1 s3 s4
    rw [Finset.card_univ] at s3
    have cp : (Finset.univ.filter (I p)).card = 3 + 1 := cp
    have cq : (Finset.univ.filter (I q)).card = 3 + 1 := cq
    refine ⟨?_, fun l => ?_, both, by omega, by omega, by omega⟩
    · rw [sum_squares h.join h2, split x x0, split _ fun r a b => by rw [x0 r a b]; rfl, xp, xq]
      norm_num
    · rw [Finset.sum_filter, split _ fun r a b => by rw [x0 r a b]; simp, xp, xq]
  · obtain ⟨-, -, -, h2, -, -⟩ := order_of_lines h hl
    exact sum_squares h.join h2 x
  · obtain ⟨P, L, I, h, f, -, h2⟩ := exists_plane (q := 3) Nat.prime_three.isPrimePow
    exact ⟨P, L, I, h, f, h2⟩

/-- The theorem of Bruck and Ryser, read as a statement on the property `Q n`, "there is a plane with
`n + 1` points on each line". -/
def Theorem (Q : ℕ → Prop) : Prop := ∀ n, Q n → n % 4 = 1 ∨ n % 4 = 2 → TwoSquares n

/-- Drill `dev.geo.projective.order.one-picture-in-common/what-does-it-say`. The theorem is true. For
`n = 26 = 25 + 1`, which leaves the remainder `2`, its condition is satisfied. Nothing follows from it on a
plane with `27` points on each line: the statement of the theorem stays true if one takes such a plane as
given, and also if one takes it as not given, and nothing is changed for the other numbers. So neither the
option 0 nor the option 1 follows. The last part is the end of the explanation: `26` is not a power of a
prime, no field has `26` elements, and no projective plane over a field has `27` points on each line.
Whether there is a plane with `27` points on each line is not decided here. -/
theorem what_does_it_say :
    Theorem PlaneOfOrder ∧
    (26 = 25 + 1 ∧ 26 % 4 = 2 ∧ TwoSquares 26) ∧
    ((∃ Q : ℕ → Prop, Theorem Q ∧ (∀ n, n ≠ 26 → (Q n ↔ PlaneOfOrder n)) ∧ Q 26) ∧
      ∃ Q : ℕ → Prop, Theorem Q ∧ (∀ n, n ≠ 26 → (Q n ↔ PlaneOfOrder n)) ∧ ¬ Q 26) ∧
    ¬ IsPrimePow 26 ∧
    ∀ (K : Type*) [Field K], Nat.card K ≠ 26 ∧ ∀ l, Nat.card {p // FieldInc K p l} ≠ 27 := by
  have t : Theorem PlaneOfOrder := by
    rintro n ⟨P, L, I, h, hl⟩ rem
    exact bruck_ryser h hl rem
  have t26 : TwoSquares 26 := ⟨5, 1, by norm_num⟩
  have np : ¬ IsPrimePow 26 := by
    intro h
    obtain ⟨r, k, hr, -, e⟩ := (isPrimePow_nat_iff 26).mp h
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp
      (Nat.prime_two.dvd_of_dvd_pow (e ▸ (by norm_num : 2 ∣ 26)))
    have h13 := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 13) hr).mp
      ((by norm_num : Nat.Prime 13).dvd_of_dvd_pow (e ▸ (by norm_num : 13 ∣ 26)))
    omega
  have nf : ∀ (K : Type _) [Field K], Nat.card K ≠ 26 := fun K _ e => by
    have : Finite K := Nat.finite_of_card_ne_zero (by rw [e]; norm_num)
    let _ : Fintype K := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card] at e
    exact np (e ▸ FiniteField.isPrimePow_card K)
  refine ⟨t, ⟨by norm_num, by norm_num, t26⟩, ⟨⟨fun n => n = 26 ∨ PlaneOfOrder n, ?_, ?_, Or.inl rfl⟩,
    ⟨fun n => n ≠ 26 ∧ PlaneOfOrder n, fun n h => t n h.2, fun n hn => by simp [hn], by simp⟩⟩, np,
    fun K _ => ⟨nf K, fun l e => ?_⟩⟩
  · rintro n (rfl | h) rem
    · exact t26
    · exact t n h rem
  · exact fun n hn => by simp [hn]
  · obtain ⟨fin, -⟩ := order_of_lines (fieldInc_isPlane K) (n := 26) fun m =>
      (lines_same (fieldInc_isPlane K) m l).trans e
    have : Finite K := by
      refine Finite.of_injective
        (fun k : K => Projectivization.mk K ![1, k, 0] (by simp)) fun x y h => ?_
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp h
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      simp at h0 h1
      rw [← h1, h0, one_mul]
    rw [(fieldInc_lines K).1] at e
    exact nf K (by omega)

end Exclude

/-! ### With and without numbers -/

section Coordinates
open Arche.Lessons.GeoCoordinates Arche.Lessons.GeoCoordinates.Plane
open Arche.Lessons.GeoCoordinates.Plane.AffinePlane

/-- The bijection `φ` names the points of the affine plane `A` by pairs of elements of the division ring
`K`, so that the lines are the sets `p + Kv` with `v ≠ 0`. -/
def Names {P : Type*} (A : AffinePlane P) (K : Type*) [DivisionRing K] (φ : P ≃ K × K) : Prop :=
  ∀ l : Set P, l ∈ A.lines ↔ ∃ p v : K × K, v ≠ 0 ∧ φ '' l = {x | ∃ t : K, x = p + t • v}

theorem names_iff {P : Type*} {A : AffinePlane P} {K : Type*} [DivisionRing K] {φ : P ≃ K × K} :
    Names A K φ ↔ Coll A (coord K) φ := Iff.rfl

/-- The figure of Desargues with a centre passes along a bijection that respects lines. -/
theorem d2_transfer {P Q : Type*} {A : AffinePlane P} {B : AffinePlane Q} {φ : P ≃ Q}
    (h : Coll A B φ) [D2 B] : D2 A where
  out := by
    intro O a ha b hb c hc ab ac bc Oa Ob Oc X hX X' hX' Y hY Y' hY' Z hZ Z' hZ' x x' y y' z z' h1 h2
    have ne : ∀ {l m : Set P}, l ∈ A.lines → m ∈ A.lines → l ≠ m → O ∈ l → O ∈ m →
        ∀ {x y}, x ∈ l → y ∈ m → x ≠ O → x ≠ y := fun {l m} hl hm n o o' {x y} hx hy k e =>
      k (AffinePlane.one hl hm n hx (e ▸ hy) o o')
    have up : ∀ {p q r s}, p ≠ q → r ≠ s → Par (A.ln p q) (A.ln r s) →
        Par (B.ln (φ p) (φ q)) (B.ln (φ r) (φ s)) := fun {p q r s} n k e => by
      rw [← h.ln n, ← h.ln k]; exact par_image e
    have inj := φ.injective.image_injective
    have i := φ.injective
    have := D2.out (A := B) (φ O) _ ((h a).mp ha) _ ((h b).mp hb) _ ((h c).mp hc) (inj.ne ab)
      (inj.ne ac) (inj.ne bc) ⟨O, Oa, rfl⟩ ⟨O, Ob, rfl⟩ ⟨O, Oc, rfl⟩ _ ⟨X, hX, rfl⟩ _ ⟨X', hX', rfl⟩
      _ ⟨Y, hY, rfl⟩ _ ⟨Y', hY', rfl⟩ _ ⟨Z, hZ, rfl⟩ _ ⟨Z', hZ', rfl⟩ (i.ne x) (i.ne x') (i.ne y)
      (i.ne y') (i.ne z) (i.ne z')
      (up (ne ha hb ab Oa Ob hX hY x) (ne ha hb ab Oa Ob hX' hY' x') h1)
      (up (ne ha hc ac Oa Oc hX hZ x) (ne ha hc ac Oa Oc hX' hZ' x') h2)
    rw [← h.ln (ne hb hc bc Ob Oc hY hZ y), ← h.ln (ne hb hc bc Ob Oc hY' hZ' y')] at this
    have := par_image (φ := φ.symm) this
    rwa [φ.symm_image_image, φ.symm_image_image] at this

/-- The theorem of Desargues holds in the affine plane `A`: both figures close, the one with three
parallel lines and the one with three lines through a point. -/
def Desargues {P : Type*} (A : AffinePlane P) : Prop := D1 A ∧ D2 A

/-- A plane whose points are named by pairs from a division ring has the theorem of Desargues. -/
theorem Names.desargues {P : Type*} {A : AffinePlane P} {K : Type*} [DivisionRing K] {φ : P ≃ K × K}
    (h : Names A K φ) : Desargues A :=
  ⟨Developments.NinePlayers.Claim5.d1_transfer (names_iff.1 h), d2_transfer (names_iff.1 h)⟩

/-- A finite affine plane with the theorem of Desargues has names from a finite field, whose number of
elements is a power of a prime. -/
theorem Desargues.names.{u} {P : Type u} [Finite P] {A : AffinePlane P} (h : Desargues A) :
    ∃ (K : Type u) (_ : Field K) (φ : P ≃ K × K), Names A K φ ∧ IsPrimePow (Nat.card K) ∧
      Nat.card P = Nat.card K ^ 2 := by
  obtain ⟨_, _⟩ := h
  obtain ⟨o, e₁, e₂, n1, n2, -, t⟩ := A.triangle
  obtain ⟨φ, col, -⟩ := coordinates n1 n2 fun k =>
    t _ (ln_line n1) ⟨ln_left n1, ln_right n1, k⟩
  have : Finite A.K := Finite.of_injective (fun k : A.K => φ.symm (k, k)) fun x y e =>
    congrArg Prod.fst (φ.symm.injective e)
  let F : Field A.K := { (inferInstance : DivisionRing A.K) with
    mul_comm := Arche.Lessons.NoncommutativeRings.WedderburnLittle.commutative A.K }
  refine ⟨A.K, F, φ, col, ?_, by rw [Nat.card_congr φ, Nat.card_prod, sq]⟩
  let _ : Fintype A.K := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact FiniteField.isPrimePow_card A.K

/-- Drill `dev.geo.projective.order.one-picture-in-common/eighty-one-points`. For every affine plane with
`81` points: every line has `9` points (option 0), and if the theorem of Desargues holds, then the points can
be named by the pairs from a field with `9` elements, so that the lines are the sets `p + Kv` with `v ≠ 0`
(option 3). The options 1 and 2 do not follow: there is an affine plane with `81` points in which the
theorem of Desargues does not hold, and whose points cannot be named in this way by pairs from any field, nor
from any division ring. The last parts are the explanation: a finite affine plane has as many points as the
square of the number of points on a line; a plane with such names has the theorem of Desargues; and a finite
division ring is a field. -/
theorem eighty_one_points.{u} :
    (∀ (P : Type u) (A : AffinePlane P), Nat.card P = 81 → (∀ l ∈ A.lines, l.ncard = 9) ∧
      (Desargues A → ∃ (K : Type u) (_ : Field K) (φ : P ≃ K × K), Nat.card K = 9 ∧ Names A K φ)) ∧
    (∃ (P : Type) (A : AffinePlane P), Nat.card P = 81 ∧ ¬ Desargues A ∧
      (∀ (K : Type*) [Field K] (φ : P ≃ K × K), ¬ Names A K φ) ∧
      ∀ (K : Type*) [DivisionRing K] (φ : P ≃ K × K), ¬ Names A K φ) ∧
    (∀ (P : Type*) (A : AffinePlane P), Finite P → ∀ l ∈ A.lines, Nat.card P = l.ncard ^ 2) ∧
    (∀ (P : Type*) (A : AffinePlane P) (K : Type*) [DivisionRing K] (φ : P ≃ K × K),
      Names A K φ → Desargues A) ∧
    ∀ (K : Type*) [DivisionRing K], Finite K → ∀ x y : K, x * y = y * x := by
  refine ⟨fun P A c => ?_, ?_, fun P A _ l hl => Developments.NinePlayers.Claim8.card_plane hl,
    fun P A K _ φ h => h.desargues,
    fun K _ _ => Arche.Lessons.NoncommutativeRings.WedderburnLittle.commutative K⟩
  · have : Finite P := Nat.finite_of_card_ne_zero (by rw [c]; norm_num)
    have sqr : ∀ n : ℕ, 81 = n ^ 2 → n = 9 := fun n h =>
      (Nat.pow_left_injective (by norm_num : 2 ≠ 0) (show 9 ^ 2 = n ^ 2 from h)).symm
    refine ⟨fun l hl => sqr _ (c ▸ Developments.NinePlayers.Claim8.card_plane hl), fun h => ?_⟩
    obtain ⟨K, F, φ, nm, -, e⟩ := h.names
    exact ⟨K, F, φ, sqr _ (c ▸ e), nm⟩
  · have no : ¬ Desargues Developments.NinePlayers.Claim11.plane :=
      Developments.NinePlayers.Claim11.certificate.2.2.2.2.2.2.2
    exact ⟨_, Developments.NinePlayers.Claim11.plane, by simp [Nat.card_eq_fintype_card, ZMod.card], no,
      fun K _ φ h => no h.desargues, fun K _ φ h => no h.desargues⟩

/-! #### The affine plane that is left when a line is taken away -/

variable {P L : Type*} {I : P → L → Prop}

/-- What is left of the line `l` when the line `m` and its points are taken away. -/
def rest (I : P → L → Prop) (m l : L) : Set {p // ¬ I p m} := {x | I x.1 l}

/-- Every line except `m` has two different points that are not on `m`. This holds in every plane, and here
it is proved for finite ones, see `two_left`. -/
def TwoLeft (I : P → L → Prop) (m : L) : Prop :=
  ∀ l, l ≠ m → ∃ x y : {p // ¬ I p m}, x ≠ y ∧ I x.1 l ∧ I y.1 l

theorem two_left (h : IsPlane I) [Finite P] (m : L) : TwoLeft I m := by
  intro l n
  obtain ⟨k, k2, h1, -⟩ := order_exists h
  obtain ⟨z, -, u⟩ := h.meet l m n
  have c : 2 < ({p | I p l} : Set P).ncard := by
    have : ({p | I p l} : Set P).ncard = k + 1 := h1 l
    omega
  obtain ⟨x, hx, xz⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < ({p | I p l} : Set P).ncard by omega) z
  have c' : 1 < ({p | I p l} \ {z} : Set P).ncard := by
    have := Set.pred_ncard_le_ncard_sdiff_singleton {p | I p l} z
    omega
  obtain ⟨y, ⟨hy, yz⟩, yx⟩ := Set.exists_ne_of_one_lt_ncard c' x
  exact ⟨⟨x, fun k => xz (u x ⟨hx, k⟩)⟩, ⟨y, fun k => yz (u y ⟨hy, k⟩)⟩,
    fun e => yx (congrArg Subtype.val e).symm, hx, hy⟩

section Cut
variable (h : IsPlane I) {m : L}
include h

theorem line_eq {p q : P} {l k : L} (n : p ≠ q) (h1 : I p l) (h2 : I q l) (h3 : I p k) (h4 : I q k) :
    l = k := (h.join p q n).unique ⟨h1, h2⟩ ⟨h3, h4⟩

theorem point_eq {p q : P} {l k : L} (n : l ≠ k) (h1 : I p l) (h2 : I p k) (h3 : I q l) (h4 : I q k) :
    p = q := (h.meet l k n).unique ⟨h1, h2⟩ ⟨h3, h4⟩

/-- Two remaining lines are parallel exactly if the lines have a common point on `m`. -/
theorem par_rest (t : TwoLeft I m) {l k : L} (hl : l ≠ m) (_ : k ≠ m) :
    Par (rest I m l) (rest I m k) ↔ ∃ z, I z m ∧ I z l ∧ I z k := by
  constructor
  · intro par
    by_cases e : l = k
    · obtain ⟨z, ⟨h1, h2⟩, -⟩ := h.meet l m hl
      exact ⟨z, h2, h1, e ▸ h1⟩
    · obtain ⟨z, ⟨h1, h2⟩, -⟩ := h.meet l k e
      refine ⟨z, ?_, h1, h2⟩
      by_contra off
      have same := par.eq (x := ⟨z, off⟩) h1 h2
      obtain ⟨x, y, n, hx, hy⟩ := t l hl
      exact e (line_eq h (fun e => n (Subtype.ext e)) hx hy (same ▸ hx : x ∈ rest I m k)
        (same ▸ hy : y ∈ rest I m k))
  · rintro ⟨z, zm, zl, zk⟩
    by_cases e : l = k
    · exact Or.inl (by rw [e])
    · exact Or.inr fun x hx hy => x.2 (point_eq h e hx hy zl zk ▸ zm)

/-- The affine plane that is left when the line `m` and its points are taken away. -/
def cut (m : L) (t : TwoLeft I m) : AffinePlane {p // ¬ I p m} where
  lines := {s | ∃ l, l ≠ m ∧ s = rest I m l}
  join x y n := by
    obtain ⟨l, ⟨h1, h2⟩, u⟩ := h.join x.1 y.1 fun e => n (Subtype.ext e)
    refine ⟨rest I m l, ⟨⟨l, fun e => x.2 (e ▸ h1), rfl⟩, h1, h2⟩, ?_⟩
    rintro _ ⟨⟨k, -, rfl⟩, h3, h4⟩
    rw [u k ⟨h3, h4⟩]
  playfair := by
    rintro _ ⟨l, hl, rfl⟩ p off
    obtain ⟨z, ⟨zl, zm⟩, u⟩ := h.meet l m hl
    have pz : p.1 ≠ z := fun e => p.2 (e ▸ zm)
    obtain ⟨k, ⟨pk, zk⟩, v⟩ := h.join p.1 z pz
    have kl : k ≠ l := fun e => off (e ▸ pk : I p.1 l)
    refine ⟨rest I m k, ⟨⟨k, fun e => p.2 (e ▸ pk), rfl⟩, pk, fun x h1 h2 => ?_⟩, ?_⟩
    · exact x.2 (point_eq h kl h1 h2 zk zl ▸ zm)
    · rintro _ ⟨⟨j, -, rfl⟩, pj, dis⟩
      have jl : j ≠ l := fun e => off (e ▸ pj : I p.1 l)
      obtain ⟨y, ⟨yj, yl⟩, -⟩ := h.meet j l jl
      have ym : I y m := by
        by_contra off'
        exact dis ⟨y, off'⟩ yj yl
      rw [v j ⟨pj, u y ⟨yl, ym⟩ ▸ yj⟩]
  triangle := by
    obtain ⟨a, b, c, d, F⟩ := h.four
    obtain ⟨p, pm, -⟩ := Order.outside h.join h.meet F m m
    obtain ⟨l, hl⟩ : ∃ l, I p l := by
      by_cases e : p = a
      · exact (h.join a b F.1).exists.imp fun _ k => e ▸ k.1
      · exact (h.join p a e).exists.imp fun _ k => k.1
    have lm : l ≠ m := fun e => pm (e ▸ hl)
    obtain ⟨x, y, n, hx, hy⟩ := t l lm
    obtain ⟨z, zl, zm⟩ := Order.outside h.join h.meet F l m
    refine ⟨x, y, ⟨z, zm⟩, n, ?_, ?_, ?_⟩
    · rintro rfl; exact zl hx
    · rintro rfl; exact zl hy
    · rintro _ ⟨k, -, rfl⟩ ⟨h1, h2, h3⟩
      exact zl (line_eq h (fun e => n (Subtype.ext e)) h1 h2 hx hy ▸ h3)

/-- If all figures of Desargues close, and two pairs of corresponding sides meet on the line `m`, then so
does the third pair. Here `m` contains none of the corners, and it may contain `O`. -/
theorem third_side (D : ∀ F : Figure I, F.Closes) {O X Y Z X' Y' Z' R S : P}
    {a b c xy xz yz xy' xz' yz' : L} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hO : I O a ∧ I O b ∧ I O c) (hX : I X a ∧ I X' a) (hY : I Y b ∧ I Y' b) (hZ : I Z c ∧ I Z' c)
    (nX : X ≠ O ∧ X' ≠ O) (nY : Y ≠ O ∧ Y' ≠ O) (nZ : Z ≠ O ∧ Z' ≠ O)
    (mX : ¬ I X m ∧ ¬ I X' m) (mY : ¬ I Y m ∧ ¬ I Y' m)
    (h1 : I X xy ∧ I Y xy ∧ I R xy) (h1' : I X' xy' ∧ I Y' xy' ∧ I R xy') (hR : I R m)
    (h2 : I X xz ∧ I Z xz ∧ I S xz) (h2' : I X' xz' ∧ I Z' xz' ∧ I S xz') (hS : I S m)
    (h3 : I Y yz ∧ I Z yz) (h3' : I Y' yz' ∧ I Z' yz') :
    ∃ Q, I Q m ∧ I Q yz ∧ I Q yz' := by
  by_cases e : yz = yz'
  · obtain ⟨Q, ⟨q1, q2⟩, -⟩ := h.meet yz m fun k => mY.1 (k ▸ h3.1)
    exact ⟨Q, q2, q1, e ▸ q1⟩
  -- a corner is on only one of the lines through `O`
  have off : ∀ {l k : L} {p : P}, l ≠ k → I O l → I O k → I p l → p ≠ O → ¬ I p k :=
    fun n o o' hp np hk => np (point_eq h n hp hk o o')
  have Xb := off ab hO.1 hO.2.1 hX.1 nX.1
  have Xc := off ac hO.1 hO.2.2 hX.1 nX.1
  have X'b := off ab hO.1 hO.2.1 hX.2 nX.2
  have X'c := off ac hO.1 hO.2.2 hX.2 nX.2
  have Ya := off ab.symm hO.2.1 hO.1 hY.1 nY.1
  have Yc := off bc hO.2.1 hO.2.2 hY.1 nY.1
  have Y'c := off bc hO.2.1 hO.2.2 hY.2 nY.2
  have Za := off ac.symm hO.2.2 hO.1 hZ.1 nZ.1
  have XY : X ≠ Y := fun k => Ya (k ▸ hX.1)
  have XZ : X ≠ Z := fun k => Za (k ▸ hX.1)
  have YZ : Y ≠ Z := fun k => Yc (k ▸ hZ.1)
  have XY' : X' ≠ Y' := fun k => X'b (k ▸ hY.2)
  have XZ' : X' ≠ Z' := fun k => X'c (k ▸ hZ.2)
  have YZ' : Y' ≠ Z' := fun k => Y'c (k ▸ hZ.2)
  have XR : X ≠ R := fun k => mX.1 (k ▸ hR)
  have XS : X ≠ S := fun k => mX.1 (k ▸ hS)
  have X'R : X' ≠ R := fun k => mX.2 (k ▸ hR)
  -- if a side and its partner are the same line, then so are the other two pairs
  have n1 : xy ≠ xy' := by
    rintro rfl
    have x : X = X' := point_eq h (l := xy) (k := a) (fun k => Ya (k ▸ h1.2.1)) h1.1 hX.1 h1'.1 hX.2
    have y : Y = Y' := point_eq h (l := xy) (k := b) (fun k => Xb (k ▸ h1.1)) h1.2.1 hY.1 h1'.2.1 hY.2
    have k : xz = xz' := line_eq h XS h2.1 h2.2.2 (x ▸ h2'.1) h2'.2.2
    subst k
    have z : Z = Z' := point_eq h (l := xz) (k := c) (fun k => Xc (k ▸ h2.1)) h2.2.1 hZ.1 h2'.2.1 hZ.2
    exact e (line_eq h YZ h3.1 h3.2 (y ▸ h3'.1) (z ▸ h3'.2))
  have n2 : xz ≠ xz' := by
    rintro rfl
    have x : X = X' := point_eq h (l := xz) (k := a) (fun k => Za (k ▸ h2.2.1)) h2.1 hX.1 h2'.1 hX.2
    exact n1 (line_eq h XR h1.1 h1.2.2 (x ▸ h1'.1) h1'.2.2)
  by_cases rs : R = S
  · -- the corners are in line, and the third sides are the same lines
    subst rs
    have k : xy = xz := line_eq h XR h1.1 h1.2.2 h2.1 h2.2.2
    have k' : xy' = xz' := line_eq h X'R h1'.1 h1'.2.2 h2'.1 h2'.2.2
    refine ⟨R, hR, ?_, ?_⟩
    · rw [line_eq h YZ h3.1 h3.2 h1.2.1 (k ▸ h2.2.1)]; exact h1.2.2
    · rw [line_eq h YZ' h3'.1 h3'.2 h1'.2.1 (k' ▸ h2'.2.1)]; exact h1'.2.2
  · obtain ⟨Q, ⟨q1, q2⟩, -⟩ := h.meet yz yz' e
    have tri : ¬ ∃ l, I X l ∧ I Y l ∧ I Z l := by
      rintro ⟨l, x, y, z⟩
      have k1 := line_eq h XY x y h1.1 h1.2.1
      have k2 := line_eq h XZ x z h2.1 h2.2.1
      subst k1; subst k2
      exact rs (point_eq h (k := m) (fun k => mX.1 (k ▸ x)) h1.2.2 hR h2.2.2 hS)
    have tri' : ¬ ∃ l, I X' l ∧ I Y' l ∧ I Z' l := by
      rintro ⟨l, x, y, z⟩
      have k1 := line_eq h XY' x y h1'.1 h1'.2.1
      have k2 := line_eq h XZ' x z h2'.1 h2'.2.1
      subst k1; subst k2
      exact rs (point_eq h (k := m) (fun k => mX.2 (k ▸ x)) h1'.2.2 hR h2'.2.2 hS)
    obtain ⟨l, r, q, s⟩ := D ⟨O, X, Y, Z, X', Y', Z', R, Q, S, a, b, c, xy, yz, xz, xy', yz', xz',
      ⟨hO.1, hX⟩, ⟨hO.2.1, hY⟩, ⟨hO.2.2, hZ⟩, h1, h1', ⟨h3.1, h3.2, q1⟩, ⟨h3'.1, h3'.2, q2⟩,
      ⟨h2.2.1, h2.1, h2.2.2⟩, ⟨h2'.2.1, h2'.1, h2'.2.2⟩, n1, e, n2, tri, tri'⟩
    exact ⟨Q, line_eq h rs r s hR hS ▸ q, q1, q2⟩

/-- The line through two remaining points. -/
theorem ln_cut (t : TwoLeft I m) {x y : {p // ¬ I p m}} (n : x ≠ y) :
    ∃ l, l ≠ m ∧ (cut h m t).ln x y = rest I m l ∧ I x.1 l ∧ I y.1 l := by
  obtain ⟨l, hl, e⟩ := ln_line (A := cut h m t) n
  exact ⟨l, hl, e, (e ▸ ln_left n : x ∈ rest I m l), (e ▸ ln_right n : y ∈ rest I m l)⟩

/-- If all figures of Desargues close in a projective plane, then the theorem of Desargues holds in the
affine plane that is left when a line is taken away. -/
theorem desargues_cut (D : ∀ F : Figure I, F.Closes) (t : TwoLeft I m) : Desargues (cut h m t) := by
  -- both cases, with the common point `O` of the three lines on `m` or not
  have both : ∀ {O : P} {a b c : L} {X X' Y Y' Z Z' : {p // ¬ I p m}}, a ≠ b → a ≠ c → b ≠ c →
      I O a ∧ I O b ∧ I O c → I X.1 a ∧ I X'.1 a → I Y.1 b ∧ I Y'.1 b → I Z.1 c ∧ I Z'.1 c →
      X.1 ≠ O ∧ X'.1 ≠ O → Y.1 ≠ O ∧ Y'.1 ≠ O → Z.1 ≠ O ∧ Z'.1 ≠ O →
      Par ((cut h m t).ln X Y) ((cut h m t).ln X' Y') →
      Par ((cut h m t).ln X Z) ((cut h m t).ln X' Z') →
      Par ((cut h m t).ln Y Z) ((cut h m t).ln Y' Z') := by
    intro O a b c X X' Y Y' Z Z' ab ac bc hO hX hY hZ nX nY nZ p1 p2
    have ne : ∀ {l k : L} {x y : {p // ¬ I p m}}, l ≠ k → I O l → I O k → I x.1 l → I y.1 k →
        x.1 ≠ O → x ≠ y := fun n o o' hx hy nx e => nx (point_eq h n hx (e ▸ hy) o o')
    obtain ⟨xy, m1, e1, h1⟩ := ln_cut h t (ne ab hO.1 hO.2.1 hX.1 hY.1 nX.1)
    obtain ⟨xy', m1', e1', h1'⟩ := ln_cut h t (ne ab hO.1 hO.2.1 hX.2 hY.2 nX.2)
    obtain ⟨xz, m2, e2, h2⟩ := ln_cut h t (ne ac hO.1 hO.2.2 hX.1 hZ.1 nX.1)
    obtain ⟨xz', m2', e2', h2'⟩ := ln_cut h t (ne ac hO.1 hO.2.2 hX.2 hZ.2 nX.2)
    obtain ⟨yz, m3, e3, h3⟩ := ln_cut h t (ne bc hO.2.1 hO.2.2 hY.1 hZ.1 nY.1)
    obtain ⟨yz', m3', e3', h3'⟩ := ln_cut h t (ne bc hO.2.1 hO.2.2 hY.2 hZ.2 nY.2)
    rw [e1, e1', par_rest h t m1 m1'] at p1
    rw [e2, e2', par_rest h t m2 m2'] at p2
    rw [e3, e3', par_rest h t m3 m3']
    obtain ⟨R, r, r1, r2⟩ := p1
    obtain ⟨S, s, s1, s2⟩ := p2
    exact third_side h D ab ac bc hO hX hY hZ nX nY nZ ⟨X.2, X'.2⟩ ⟨Y.2, Y'.2⟩ ⟨h1.1, h1.2, r1⟩
      ⟨h1'.1, h1'.2, r2⟩ r ⟨h2.1, h2.2, s1⟩ ⟨h2'.1, h2'.2, s2⟩ s h3 h3'
  constructor
  · constructor
    rintro _ ⟨a, am, rfl⟩ _ ⟨b, bm, rfl⟩ _ ⟨c, cm, rfl⟩ ab ac bc pab pac - X hX X' hX' Y hY Y' hY'
      Z hZ Z' hZ' p1 p2
    obtain ⟨O, o, oa, ob⟩ := (par_rest h t am bm).1 pab
    obtain ⟨O', o', oa', oc⟩ := (par_rest h t am cm).1 pac
    obtain rfl : O = O' := point_eq h am oa o oa' o'
    have n : ∀ x : {p // ¬ I p m}, x.1 ≠ O := fun x e => x.2 (e ▸ o)
    exact both (fun e => ab (by rw [e])) (fun e => ac (by rw [e])) (fun e => bc (by rw [e]))
      ⟨oa, ob, oc⟩ ⟨hX, hX'⟩ ⟨hY, hY'⟩ ⟨hZ, hZ'⟩ ⟨n _, n _⟩ ⟨n _, n _⟩ ⟨n _, n _⟩ p1 p2
  · constructor
    rintro O _ ⟨a, am, rfl⟩ _ ⟨b, bm, rfl⟩ _ ⟨c, cm, rfl⟩ ab ac bc oa ob oc X hX X' hX' Y hY Y' hY'
      Z hZ Z' hZ' x x' y y' z z' p1 p2
    have n : ∀ {x : {p // ¬ I p m}}, x ≠ O → x.1 ≠ O.1 := fun n e => n (Subtype.ext e)
    exact both (fun e => ab (by rw [e])) (fun e => ac (by rw [e])) (fun e => bc (by rw [e]))
      ⟨oa, ob, oc⟩ ⟨hX, hX'⟩ ⟨hY, hY'⟩ ⟨hZ, hZ'⟩ ⟨n x, n x'⟩ ⟨n y, n y'⟩ ⟨n z, n z'⟩ p1 p2

end Cut

/-- When a line is taken away from a plane with `n + 1` points on each line, `n²` points are left. -/
theorem card_left (h : IsPlane I) {n : ℕ} (hl : ∀ l, Nat.card {p // I p l} = n + 1) (m : L) :
    Nat.card {p // ¬ I p m} = n ^ 2 := by
  classical
  obtain ⟨_, -, -, -, h3, -⟩ := order_of_lines h hl
  have := Nat.card_congr (Equiv.sumCompl fun p => I p m)
  rw [Nat.card_sum, hl, h3] at this
  omega

/-- If the theorem of Desargues holds in the affine plane that is left, then its points have names from a
field with `n` elements, and `n` is a power of a prime. -/
theorem names_cut.{u, v} {P : Type u} {L : Type v} {I : P → L → Prop} (h : IsPlane I) (_ : Finite P)
    {n : ℕ} (hl : ∀ l, Nat.card {p // I p l} = n + 1) (m : L)
    (D : Desargues (cut h m (two_left h m))) :
    IsPrimePow n ∧ ∃ (K : Type u) (_ : Field K) (φ : {p // ¬ I p m} ≃ K × K),
      Nat.card K = n ∧ Names (cut h m (two_left h m)) K φ := by
  obtain ⟨K, F, φ, nm, pp, c⟩ := D.names
  rw [card_left h hl m] at c
  have e : n = Nat.card K := Nat.pow_left_injective (by norm_num : 2 ≠ 0) c
  exact ⟨e ▸ pp, K, F, φ, e.symm, nm⟩

/-- Drill `dev.geo.projective.order.one-picture-in-common/a-deck-without-numbers`. Let a finite projective
plane have `n + 1` points on each line, where `n` is not a power of a prime. Then some figure of Desargues in
it does not close (option 1), any two different lines meet (so option 0 is wrong), and it has `n² + n + 1`
points (so option 2 is wrong). The second part is the explanation, for every finite projective plane with
`n + 1` points on each line and every line `m`: when `m` and its points are taken away, an affine plane is
left; if the theorem of Desargues holds in it, its points have names from a field with `n` elements, and `n`
is a power of a prime. The theorem holds in it if all figures of Desargues in the projective plane close.
That nobody has found such a plane is not a statement of this theorem. -/
theorem a_deck_without_numbers.{u} :
    (∀ (P L : Type*) (I : P → L → Prop), IsPlane I → Finite P → ∀ n : ℕ,
      (∀ l, Nat.card {p // I p l} = n + 1) → ¬ IsPrimePow n →
        (¬ ∃ l k, l ≠ k ∧ ¬ ∃ p, I p l ∧ I p k) ∧ (∃ F : Figure I, ¬ F.Closes) ∧
        Nat.card P = n ^ 2 + n + 1) ∧
    ∀ (P : Type u) (L : Type*) (I : P → L → Prop), IsPlane I → Finite P → ∀ n : ℕ,
      (∀ l, Nat.card {p // I p l} = n + 1) → ∀ m : L, ∃ A : AffinePlane {p // ¬ I p m},
        A.lines = {s | ∃ l, l ≠ m ∧ s = {x | I x.1 l}} ∧
        (Desargues A → IsPrimePow n ∧ ∃ (K : Type u) (_ : Field K) (φ : {p // ¬ I p m} ≃ K × K),
          Nat.card K = n ∧ Names A K φ) ∧
        ((∀ F : Figure I, F.Closes) → Desargues A) := by
  refine ⟨fun P L I h f n hl np => ⟨?_, ?_, (order_of_lines h hl).2.2.2.2.1⟩, fun P L I h f n hl m =>
    ⟨cut h m (two_left h m), rfl, names_cut h f hl m, fun D => desargues_cut h D _⟩⟩
  · rintro ⟨l, k, e, no⟩
    exact no (h.meet l k e).exists
  · by_contra! D
    obtain ⟨a, -⟩ := h.four
    obtain ⟨m, -⟩ := exists_off h a
    exact np (names_cut h f hl m (desargues_cut h D _)).1

end Coordinates

end Arche.Drills.Items.OnePicture

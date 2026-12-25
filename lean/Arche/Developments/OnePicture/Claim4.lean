import Arche.Drills.Items.HalfOfGlass
import Arche.Lessons.ProjectivePlanes.BruckRyser

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.geo.projective.order.one-picture-in-common`, stated in the
exercise "The end of the deck" and in the paragraphs after it.

A deck is a relation `I` between pictures and cards with the three rules of the page. The theorem of
Bruck and Ryser is taken from the lesson, where it is proved with the sums of squares of the page.
-/

namespace Arche.Developments.OnePicture.Claim4
open Arche.Lessons.ProjectivePlanes Arche.Drills.Items.HalfOfGlass

section Planes
variable {X Y : Type*} {I : X → Y → Prop}

/-- For every point of a projective plane there is a line without it. -/
theorem exists_line_off (h : IsPlane I) (p : X) : ∃ l, ¬ I p l := by
  obtain ⟨a, b, -, -, ab, -⟩ := h.four
  by_cases e : a = p
  · obtain ⟨l, -, hl⟩ := h.sep b p (fun k => ab (e.trans k.symm))
    exact ⟨l, hl⟩
  · obtain ⟨l, -, hl⟩ := h.sep a p e
    exact ⟨l, hl⟩

/-- In a projective plane different lines have different sets of points. -/
theorem lines_ext (h : IsPlane I) : Function.Injective fun l => {p | I p l} := by
  intro l k e
  by_contra n
  have e : ∀ x, I x l ↔ I x k := fun x => Set.ext_iff.mp e x
  obtain ⟨p, ⟨pl, -⟩, u⟩ := h.meet l k n
  obtain ⟨m, hm⟩ := exists_line_off h p
  obtain ⟨x, ⟨xm, xl⟩, -⟩ := h.meet m l (fun k => hm (k ▸ pl))
  exact hm (u x ⟨xl, (e x).1 xl⟩ ▸ xm)

/-- The plane has the order `n`: finitely many points, and `n + 1` of them on every line. -/
def HasOrder (I : X → Y → Prop) (n : ℕ) : Prop :=
  IsPlane I ∧ Finite X ∧ ∀ l, Nat.card {p // I p l} = n + 1

/-- The numbers of points and lines, from the lesson. -/
theorem HasOrder.counts {n : ℕ} (h : HasOrder I n) : 2 ≤ n ∧
    (∀ p, Nat.card {l // I p l} = n + 1) ∧ Nat.card X = n ^ 2 + n + 1 ∧
    Nat.card Y = n ^ 2 + n + 1 := by
  obtain ⟨h, fin, hl⟩ := h
  obtain ⟨m, m2, h1, h2, h3, h4⟩ := Order.certificate h.join h.meet (lines_ext h) h.four
  obtain ⟨a, b, -, -, ab, -⟩ := h.four
  obtain ⟨l, -⟩ := (h.join a b ab).exists
  obtain rfl : m = n := by have := h1 l; have := hl l; omega
  exact ⟨m2, h2, h3, h4⟩

/-- The number of points determines the order. -/
theorem order_of_card {n : ℕ} (h : IsPlane I) (c : Nat.card X = n ^ 2 + n + 1) : HasOrder I n := by
  have fin : Finite X := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨m, -, h1, -, h3, -⟩ := Order.certificate h.join h.meet (lines_ext h) h.four
  obtain rfl : m = n := by
    rw [h3] at c
    rcases lt_trichotomy m n with k | k | k
    · nlinarith
    · exact k
    · nlinarith
  exact ⟨h, fin, h1⟩

/-- The theorem of Bruck and Ryser, for the relation `I`. -/
theorem bruck_ryser {n : ℕ} (h : HasOrder I n) (rem : n % 4 = 1 ∨ n % 4 = 2) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  classical
  obtain ⟨h, fin, hl⟩ := h
  have finY : Finite Y := Finite.of_injective _ (lines_ext h)
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ : Membership X Y := ⟨fun l p => I p l⟩
  obtain ⟨a, b, c, d, F⟩ := h.four
  let _ : Configuration.ProjectivePlane X Y :=
    { exists_point := fun l => (Order.outside h.join h.meet F l l).imp fun _ k => k.1
      exists_line := exists_line_off h
      eq_or_eq := fun {p q l m} h1 h2 h3 h4 => by
        by_contra! k
        exact k.2 ((h.join p q k.1).unique ⟨h1, h2⟩ ⟨h3, h4⟩)
      mkPoint := fun {l m} k => (h.meet l m k).choose
      mkPoint_ax := fun {l m} k => (h.meet l m k).choose_spec.1
      mkLine := fun {p q} k => (h.join p q k).choose
      mkLine_ax := fun {p q} k => (h.join p q k).choose_spec.1
      exists_config := by
        obtain ⟨-, -, ad, bc, bd, -, t⟩ := F
        obtain ⟨l₁, ⟨x1, x2⟩, -⟩ := h.join a d ad
        obtain ⟨l₂, ⟨y1, y2⟩, -⟩ := h.join b c bc
        obtain ⟨l₃, ⟨z1, z2⟩, -⟩ := h.join b d bd
        exact ⟨a, b, c, l₁, l₂, l₃, fun k => (t l₂).1 ⟨k, y1, y2⟩, fun k => (t l₃).2.1 ⟨k, z1, z2⟩,
          fun k => (t l₁).2.1 ⟨x1, k, x2⟩, y1, z1, fun k => (t l₁).2.2.1 ⟨x1, k, x2⟩, y2,
          fun k => (t l₃).2.2.2 ⟨z1, k, z2⟩⟩ }
  obtain ⟨l, -⟩ := (h.join a b F.1).exists
  have ord : Configuration.ProjectivePlane.order X Y = n := by
    have h1 := Configuration.ProjectivePlane.pointCount_eq X l
    have h2 : Configuration.pointCount X l = n + 1 := hl l
    omega
  exact BruckRyser.certificate X Y n ord rem

end Planes

/-- The remainder step: a sum of two squares is divisible by `3` only if both numbers are. -/
theorem three_dvd {s t : ℤ} (h : 3 ∣ s ^ 2 + t ^ 2) : 3 ∣ s ∧ 3 ∣ t := by
  have hs : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  have ht : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  have key := Int.emod_eq_zero_of_dvd h
  rcases hs with a | a | a <;> rcases ht with b | b | b <;>
    simp [Int.add_emod, pow_two, Int.mul_emod, a, b] at key
  exact ⟨Int.dvd_of_emod_eq_zero a, Int.dvd_of_emod_eq_zero b⟩

/-- The descent step: all three numbers are divisible by `3`. -/
theorem descent {r s t : ℤ} (h : 6 * r ^ 2 = s ^ 2 + t ^ 2) : 3 ∣ r ∧ 3 ∣ s ∧ 3 ∣ t := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := three_dvd (s := s) (t := t) ⟨2 * r ^ 2, by rw [← h]; ring⟩
  have h1 : (3 : ℤ) ∣ r ^ 2 := by
    have : 2 * r ^ 2 = 3 * (a ^ 2 + b ^ 2) := by linarith
    omega
  exact ⟨Int.prime_three.dvd_of_dvd_pow h1, ⟨a, rfl⟩, b, rfl⟩

/-- There is no solution with `t ≠ 0`: a smallest one would give a smaller one. -/
theorem no_solution : ∀ (m : ℕ) (r s t : ℤ), t.natAbs = m → 6 * r ^ 2 = s ^ 2 + t ^ 2 → t = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r s t hm h
    by_contra t0
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, c, rfl⟩ := descent h
    exact t0 (by rw [ih c.natAbs (by omega) a b c rfl (by linarith), mul_zero])

theorem integers (r s t : ℤ) : 6 * r ^ 2 = s ^ 2 + t ^ 2 ↔ r = 0 ∧ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    have ht := no_solution _ r s t rfl h
    have hs := no_solution _ r t s rfl (by rw [h]; ring)
    subst ht hs
    exact ⟨by simpa using h, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; norm_num

/-- With a common denominator the rational equation becomes one in whole numbers. -/
theorem rationals (x w : ℚ) : 6 * x ^ 2 ≠ 1 + w ^ 2 := by
  intro h
  have q : 6 * (x.num * w.den : ℤ) ^ 2 = (w.num * x.den) ^ 2 + (x.den * w.den : ℤ) ^ 2 := by
    have : 6 * ((x.num : ℚ) * w.den) ^ 2 = ((w.num : ℚ) * x.den) ^ 2 + ((x.den : ℚ) * w.den) ^ 2 := by
      rw [← x.mul_den_eq_num, ← w.mul_den_eq_num]
      linear_combination ((x.den : ℚ) * w.den) ^ 2 * h
    exact_mod_cast this
  have := ((integers _ _ _).1 q).2.2
  have h1 := x.den_pos
  have h2 := w.den_pos
  exact (mul_pos (Int.natCast_pos.2 h1) (Int.natCast_pos.2 h2)).ne' this

/-- The theorem of Bruck and Ryser excludes the order `n`. -/
def Excluded (n : ℕ) : Prop := (n % 4 = 1 ∨ n % 4 = 2) ∧ ¬ ∃ a b : ℕ, n = a ^ 2 + b ^ 2

theorem not_sum {n : ℕ} (hn : n = 6 ∨ n = 14 ∨ n = 21 ∨ n = 22) :
    ¬ ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  rintro ⟨a, b, h⟩
  have ha : a ≤ 4 := by by_contra k; have : 25 ≤ a ^ 2 := by nlinarith
                        omega
  have hb : b ≤ 4 := by by_contra k; have : 25 ≤ b ^ 2 := by nlinarith
                        omega
  interval_cases a <;> interval_cases b <;> omega

theorem not_order {X Y : Type*} {I : X → Y → Prop} {n : ℕ} (e : Excluded n) : ¬ HasOrder I n :=
  fun h => e.2 (bruck_ryser h e.1)

theorem prime_powers : IsPrimePow 2 ∧ IsPrimePow 3 ∧ IsPrimePow 4 ∧ IsPrimePow 5 ∧ ¬ IsPrimePow 6 ∧
    IsPrimePow 7 ∧ IsPrimePow 8 ∧ IsPrimePow 9 ∧ ¬ IsPrimePow 10 := by
  simp only [isPrimePow_nat_iff_bounded]
  decide

/-- The claim `m4`. -/
theorem certificate :
    -- the equation at the end of the page has no rational solution
    (∀ x w : ℚ, 6 * x ^ 2 ≠ 1 + w ^ 2) ∧
    -- the descent: a solution in whole numbers is divisible by `3`, and one third of it is a solution
    (∀ s t : ℤ, 3 ∣ s ^ 2 + t ^ 2 → 3 ∣ s ∧ 3 ∣ t) ∧
    (∀ r s t : ℤ, 6 * r ^ 2 = s ^ 2 + t ^ 2 → ∃ r' s' t' : ℤ, r = 3 * r' ∧ s = 3 * s' ∧ t = 3 * t' ∧
      6 * r' ^ 2 = s' ^ 2 + t' ^ 2) ∧
    -- `6` times a square is a sum of two squares only for `0`
    (∀ r s t : ℤ, 6 * r ^ 2 = s ^ 2 + t ^ 2 ↔ r = 0 ∧ s = 0 ∧ t = 0) ∧
    -- there is no deck with `43` cards, or with `43` pictures, or with `7` pictures on each card
    (∀ (X Y : Type*) (I : X → Y → Prop), IsPlane I →
      Nat.card Y ≠ 43 ∧ Nat.card X ≠ 43 ∧ (Finite X → ¬ ∀ c, Nat.card {p // I p c} = 7)) ∧
    -- when `n ^ 2 + n + 2` is divisible by `4`
    (∀ n : ℕ, 4 ∣ n ^ 2 + n + 2 ↔ n % 4 = 1 ∨ n % 4 = 2) ∧
    -- the theorem of Bruck and Ryser, and the orders that it excludes
    (∀ (X Y : Type*) (I : X → Y → Prop) (n : ℕ), HasOrder I n → (n % 4 = 1 ∨ n % 4 = 2) →
      ∃ a b : ℕ, n = a ^ 2 + b ^ 2) ∧
    (∀ (X Y : Type*) (I : X → Y → Prop),
      ¬ HasOrder I 6 ∧ ¬ HasOrder I 14 ∧ ¬ HasOrder I 21 ∧ ¬ HasOrder I 22) ∧
    -- `10` is the first number after `6` that is no power of a prime, leaves the remainder `1` or `2`
    -- and is a sum of two squares
    10 = 3 ^ 2 + 1 ^ 2 ∧
    IsLeast {n : ℕ | 6 < n ∧ ¬ IsPrimePow n ∧ (n % 4 = 1 ∨ n % 4 = 2) ∧ ∃ a b, n = a ^ 2 + b ^ 2} 10 ∧
    -- among the numbers from `2` on that are no powers of a prime, `6` is excluded by the theorem, and
    -- `10` is the first one that is not
    (¬ IsPrimePow 6 ∧ Excluded 6) ∧ IsLeast {n : ℕ | 2 ≤ n ∧ ¬ IsPrimePow n ∧ ¬ Excluded n} 10 := by
  have ex6 : Excluded 6 := ⟨by decide, not_sum (by decide)⟩
  have ten : ∃ a b : ℕ, 10 = a ^ 2 + b ^ 2 := ⟨3, 1, rfl⟩
  obtain ⟨p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := prime_powers
  refine ⟨rationals, fun s t => three_dvd, fun r s t h => ?_, integers, fun X Y I h => ?_,
    fun n => ?_, fun X Y I n => bruck_ryser, fun X Y I => ⟨not_order ex6,
      not_order ⟨by decide, not_sum (by decide)⟩, not_order ⟨by decide, not_sum (by decide)⟩,
      not_order ⟨by decide, not_sum (by decide)⟩⟩, rfl, ⟨⟨by norm_num, p10, by decide, ten⟩, ?_⟩,
    ⟨p6, ex6⟩, ⟨by norm_num, p10, fun h => h.2 ten⟩, ?_⟩
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, c, rfl⟩ := descent h
    exact ⟨a, b, c, rfl, rfl, rfl, by linarith⟩
  · have hX : Nat.card X ≠ 43 := fun c => not_order ex6 (order_of_card (n := 6) h c)
    refine ⟨fun c => ?_, hX, fun fin k => not_order ex6 ⟨h, fin, k⟩⟩
    -- the dual plane has the lines as points, so the number of points is finite as well
    have finY : Finite Y := Nat.finite_of_card_ne_zero (by omega)
    have inj : Function.Injective fun p => {l | I p l} := by
      intro p q e
      by_contra n
      obtain ⟨l, h1, h2⟩ := h.sep p q n
      exact h2 ((Set.ext_iff.mp e l).1 h1)
    have finX : Finite X := Finite.of_injective _ inj
    obtain ⟨m, -, -, -, h3, h4⟩ := Order.certificate h.join h.meet (lines_ext h) h.four
    exact hX (h3.trans (h4.symm.trans c))
  · have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rw [Nat.dvd_iff_mod_eq_zero]
    rcases this with r | r | r | r <;> simp [Nat.add_mod, Nat.pow_mod, r]
  · rintro n ⟨h6, hp, -, -⟩
    by_contra k
    push Not at k
    interval_cases n
    exacts [hp p7, hp p8, hp p9]
  · rintro n ⟨h2, hp, hx⟩
    by_contra k
    push Not at k
    interval_cases n
    exacts [hp p2, hp p3, hp p4, hp p5, hx ex6, hp p7, hp p8, hp p9]

end Arche.Developments.OnePicture.Claim4

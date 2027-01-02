import Arche.Lessons.Next.N1Gaussian.FiveForms
import Arche.Lessons.Next.N1Gaussian.NoSize
import Arche.Lessons.Reciprocity.MinusOne
import Arche.Lessons.Reciprocity.TwoHalves

/-!
# Primes of the form `x² + 7y²`
-/

namespace Arche.Lessons.Next.N1Gaussian.Seven

open QuadraticAlgebra Shared

/-! ## Step 1: two factorisations of `8` in `ℤ[√-7]` -/

theorem norm_seven (z : R 0 7) : norm z = z.re ^ 2 + 7 * z.im ^ 2 := by rw [norm_eq]; ring

/-- The norm does not take the value `2`, and it takes the value `1` only at `±1`. -/
theorem small_values (z : R 0 7) : norm z ≠ 2 ∧ (norm z = 1 ↔ z = 1 ∨ z = -1) := by
  constructor
  · intro h
    rcases NoSize.small (by norm_num) (h.trans_le (by norm_num)) with e | e | e <;>
      rw [e, norm_seven] at h <;> simp at h
  · constructor
    · intro h
      rcases NoSize.small (by norm_num) (h.trans_le (by norm_num)) with e | e | e
      · rw [e, norm_seven] at h; simp at h
      · exact Or.inl e
      · exact Or.inr e
    · rintro (rfl | rfl) <;> rw [norm_seven] <;> simp

/-! ## Step 2: from one form to the other -/

/-- If `x² + xy + 2y²` is an odd number, then `y` is even, and with `y = 2v` the number is
`(x + v)² + 7v²`. -/
theorem change_form {x y : ℤ} (h : ¬ 2 ∣ x ^ 2 + x * y + 2 * y ^ 2) :
    ∃ v : ℤ, y = 2 * v ∧ x ^ 2 + x * y + 2 * y ^ 2 = (x + v) ^ 2 + 7 * v ^ 2 := by
  have hy : Even y := by
    by_contra hy
    apply h
    -- `x(x + y)` is a product of two numbers of different parity
    have : Even (x * (x + y)) := by
      rw [Int.even_mul, Int.even_add]
      tauto
    obtain ⟨c, hc⟩ := this
    exact ⟨c + y ^ 2, by linear_combination hc⟩
  obtain ⟨v, hv⟩ := hy
  exact ⟨v, by omega, by rw [hv]; ring⟩

/-- (b) -/
theorem form_iff_square {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 7 * y ^ 2) ↔ IsSquare ((-7 : ℤ) : ZMod p) := by
  constructor
  · rintro ⟨x, y, h⟩
    have := Fact.mk hp
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    -- `p` does not divide `y`
    have hy : ¬ (p : ℤ) ∣ y := by
      rintro ⟨v, rfl⟩
      obtain ⟨u, rfl⟩ := hp'.dvd_of_dvd_pow (n := 2) (a := x)
        ⟨1 - 7 * p * v ^ 2, by linear_combination -h⟩
      have : (p : ℤ) * (p * (u ^ 2 + 7 * v ^ 2)) = p * 1 := by linear_combination -h
      exact hp'.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hp'.ne_zero this))
    have hy' : (y : ZMod p) ≠ 0 := fun e => hy ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 e)
    refine ⟨x / y, ?_⟩
    have h0 : ((x ^ 2 + 7 * y ^ 2 : ℤ) : ZMod p) = 0 := by rw [← h]; simp
    push_cast at h0 ⊢
    field_simp
    linear_combination -h0
  · intro h
    obtain ⟨x, y, e⟩ := ((FiveForms.five_forms.1 p hp).2.2.2.1.2 h2).2 h
    simp only at e
    obtain ⟨v, _, hv⟩ := change_form (x := x) (y := y) (by
      rw [e]
      intro h
      exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (by exact_mod_cast h)).symm)
    exact ⟨x + v, v, by rw [← e, hv]⟩

/-! ## Step 3: remainders modulo `7` -/

theorem prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
attribute [local instance] prime_seven

/-- `(-7/p) = (p/7)` for an odd prime number `p ≠ 7`. -/
theorem symbol {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) (h7 : p ≠ 7) :
    legendreSym p (-7) = legendreSym 7 p := by
  have odd := (Fact.out : p.Prime).odd_of_ne_two h2
  have e1 := (Reciprocity.MinusOne.byPairs (p := p) odd).2
  have e2 := Reciprocity.TwoHalves.reciprocity (p := p) (q := 7) h2 (by norm_num) h7
  have hhalf : p / 2 = (p - 1) / 2 := by have := Nat.odd_iff.1 odd; omega
  set s : ℤ := (-1) ^ ((p - 1) / 2) with hs
  have hss : s * s = 1 := by rw [hs, ← mul_pow]; simp
  -- `(7 - 1)/2 = 3` is odd
  have e2' : legendreSym 7 p * legendreSym p 7 = s := by
    have h3 : (-1 : ℤ) ^ (p / 2 * (7 / 2)) = s := by
      rw [pow_mul, hhalf, ← hs]
      norm_num
      linear_combination s * hss
    exact_mod_cast e2.trans h3
  have hne : ((p : ℤ) : ZMod 7) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff p 7).1 (by exact_mod_cast h)
    exact h7 ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 this).symm
  have sq := legendreSym.sq_one 7 hne
  have e3 : legendreSym p (-7) = legendreSym p (-1) * legendreSym p 7 := by
    rw [← legendreSym.mul]; norm_num
  -- `(-7/p) = s (7/p) = s s (p/7) = (p/7)`
  have e4 : legendreSym p 7 = s * legendreSym 7 p := by
    linear_combination legendreSym 7 p * e2' - legendreSym p 7 * sq
  rw [e3, e1, e4, ← mul_assoc, hss, one_mul]

/-- The nonzero squares modulo `7` are `1, 2, 4`. -/
theorem squares_mod_seven :
    ∀ c : ZMod 7, c ≠ 0 → (IsSquare c ↔ c = 1 ∨ c = 2 ∨ c = 4) := by decide

/-- (c), the squares: `-7` is a square modulo the odd prime `p` exactly if `p = 7` or
`p ≡ 1, 2, 4` modulo `7`. -/
theorem square_iff {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    IsSquare ((-7 : ℤ) : ZMod p) ↔ p = 7 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by
  have := Fact.mk hp
  by_cases h7 : p = 7
  · subst h7
    exact ⟨fun _ => Or.inl rfl, fun _ => ⟨0, by
      rw [mul_zero]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 (by norm_num)⟩⟩
  have hne : ((p : ℤ) : ZMod 7) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff p 7).1 (by exact_mod_cast h)
    exact h7 ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 this).symm
  have hne' : ((-7 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have h1 : ((7 : ℕ) : ZMod p) = 0 := by
      push_cast at h ⊢
      linear_combination -h
    exact h7 ((Nat.prime_dvd_prime_iff_eq hp Fact.out).1 ((ZMod.natCast_eq_zero_iff 7 p).1 h1))
  rw [← legendreSym.eq_one_iff p hne', symbol h2 h7, legendreSym.eq_one_iff 7 hne,
    squares_mod_seven _ hne]
  have cast (r : ℕ) (hr : r < 7) : ((p : ℤ) : ZMod 7) = (r : ZMod 7) ↔ p % 7 = r := by
    rw [Int.cast_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
  have c1 := cast 1 (by norm_num)
  have c2 := cast 2 (by norm_num)
  have c4 := cast 4 (by norm_num)
  push_cast at c1 c2 c4 ⊢
  rw [c1, c2, c4]
  simp [h7]

/-- `x.ring.quadratic.seven.solution`. The ring `ℤ[√-7]` is `R 0 7`, with `u = √-7`.
(a) `8 = 2 · 2 · 2 = (1 + u)(1 - u)`, all these factors are irreducible, and the two factorisations
do not agree up to order and associates (one has three factors, the other two).
(b) An odd prime number `p` has the form `x² + 7y²` if and only if `-7` is a square modulo `p`.
(c) These are `p = 7` and the prime numbers `p ≡ 1, 2, 4` modulo `7` other than `2`. -/
theorem seven :
    (let u := theta 0 7
     let F : Multiset (R 0 7) := {2, 2, 2}
     let G : Multiset (R 0 7) := {1 + u, 1 - u}
     u ^ 2 = -7 ∧ F.prod = 8 ∧ G.prod = 8 ∧ (∀ z ∈ F, Irreducible z) ∧ (∀ z ∈ G, Irreducible z) ∧
      ¬ Multiset.Rel Associated F G) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      ((∃ x y : ℤ, (p : ℤ) = x ^ 2 + 7 * y ^ 2) ↔ IsSquare ((-7 : ℤ) : ZMod p))) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      ((∃ x y : ℤ, (p : ℤ) = x ^ 2 + 7 * y ^ 2) ↔
        p = 7 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)) := by
  refine ⟨?_, fun p hp h2 => form_iff_square hp h2,
    fun p hp h2 => (form_iff_square hp h2).trans (square_iff hp h2)⟩
  intro u F G
  have irr {z : R 0 7} (h : norm z = 4 ∨ norm z = 8) : Irreducible z :=
    NoSize.irreducible (by norm_num) (fun z => (small_values z).1) h
  have n1 : norm (1 + u) = 8 := by rw [norm_seven]; simp [u]
  have n2 : norm (1 - u) = 8 := by rw [norm_seven]; simp [u]
  have hu : u ^ 2 = -7 := by simp [u, theta_sq]
  refine ⟨hu, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · simp [F]; norm_num
  · simp only [G, Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
    linear_combination -hu
  · simpa [F] using irr (Or.inl (NoSize.norm_two 0 7))
  · simpa [G] using ⟨irr (Or.inr n1), irr (Or.inr n2)⟩
  · have := Multiset.card_eq_card_of_rel h
    simp [F, G] at this

end Arche.Lessons.Next.N1Gaussian.Seven

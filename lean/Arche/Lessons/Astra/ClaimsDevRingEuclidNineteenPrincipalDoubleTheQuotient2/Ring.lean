import Arche.Lessons.Rings.MinusNineteen

namespace Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient2.Ring

open Arche.Minus19 Arche.Lessons.Rings.Euclid

noncomputable def reduce := Ideal.Quotient.mk (Ideal.span ({2} : Set R))

private lemma modTwo (x y : R) : reduce x = reduce y ↔ 2 ∣ x - y := by
  rw [reduce, Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- The three candidate products in R/(2), and existence of an inverse. -/
theorem inverseModuloTwo :
    reduce θ * 1 ≠ 1 ∧
    reduce θ * reduce θ ≠ 1 ∧
    reduce θ * (1 + reduce θ) = 1 ∧
    (∃ x, reduce θ * x = 1) ∧
    reduce θ * reduce θ = 1 + reduce θ ∧ θ * (1 + θ) = 2 * θ - 5 := by
  have inv : reduce θ * (1 + reduce θ) = 1 := by
    rw [← map_one reduce, ← map_add, ← map_mul, modTwo]
    exact ⟨θ - 3, by linear_combination coordinates.1⟩
  have sq : reduce θ * reduce θ = 1 + reduce θ := by
    rw [← map_one reduce, ← map_add, ← map_mul, modTwo]
    exact ⟨-3, by linear_combination coordinates.1⟩
  refine ⟨?_, ?_, inv, ⟨_, inv⟩, sq, by linear_combination coordinates.1⟩
  · rw [mul_one, ← map_one reduce, ne_eq, modTwo]
    rintro ⟨q, h⟩
    have hi := congrArg QuadraticAlgebra.im h
    norm_num [θ, two_mul] at hi
    change (1 : ℤ) - 0 = q.im + q.im at hi
    omega
  · rw [sq, ← map_one reduce, ← map_add, ne_eq, modTwo]
    rintro ⟨q, h⟩
    have hi := congrArg QuadraticAlgebra.im h
    norm_num [θ, two_mul] at hi
    omega

/-- Even without monotonicity, a smallest nonzero nonunit would have
only zero and units as remainders. -/
private lemma impossible : ¬ ∃ s : Nonzero R → ℕ, HasDivision s := by
  classical
  rintro ⟨s, div⟩
  let P := fun n => ∃ a : Nonzero R, ¬ IsUnit a.val ∧ s a = n
  have two := arithmetic.2.2.1
  have hp : ∃ n, P n := ⟨_, ⟨2, two.ne_zero⟩, two.not_isUnit, rfl⟩
  obtain ⟨a, hu, e⟩ := Nat.find_spec hp
  apply noSide
  refine ⟨a.val, a.property, hu, fun b => ?_⟩
  obtain ⟨q, r, eq, hr⟩ := div a b
  refine ⟨q, r, eq, ?_⟩
  rcases hr with hz | ⟨hn, lt⟩
  · exact Or.inl hz
  right
  by_contra h
  rw [e] at lt
  exact lt.not_ge (Nat.find_min' hp ⟨⟨r, hn⟩, h, rfl⟩)

/-- The five assertions in question order, with the first and fourth negated. -/
theorem trueAboutTheRing :
    (¬ ∃ s : Nonzero R → ℕ, HasDivision s) ∧
    (∀ I : Ideal R, ∃ a, I = Ideal.span {a}) ∧
    (∀ p : R, Irreducible p → Prime p) ∧
    (¬ ∃ x y : R, 2 = x * y ∧ ¬ IsUnit x ∧ ¬ IsUnit y) ∧
    (∀ a : R, ∃ x y : R, a = 2 * x + θ * y) := by
  let : IsPrincipalIdealRing R := principal
  refine ⟨impossible, fun I => ⟨_, I.span_singleton_generator.symm⟩,
    fun _ hp => hp.prime, ?_, ?_⟩
  · rintro ⟨x, y, h, hx, hy⟩
    exact (arithmetic.2.2.1.isUnit_or_isUnit h).elim hx hy
  · intro a
    exact ⟨-2 * a, (1 - θ) * a, by linear_combination a * coordinates.1⟩

end Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient2.Ring

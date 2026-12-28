import Arche.Lessons.Next.N2Self.AllAlike

/-!
# How many elements a finite division ring has

Certificate for `grp.self.division-sizes.proof`, by `grp.self.all-alike`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N2Self.DivisionSizes

variable {R : Type*} [Ring R]

/-- Step 1: with `c = b a⁻¹` the map `x ↦ c x` is an automorphism of the additive group, and it
sends `a` to `b`. -/
theorem multiply [Nontrivial R] (inv : ∀ a : R, a ≠ 0 → ∃ a' : R, a * a' = 1 ∧ a' * a = 1)
    (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (c : R) (α : R ≃+ R), (∀ x, α x = c * x) ∧ α a = b := by
  obtain ⟨a', -, h'⟩ := inv a ha
  have cab : b * a' * a = b := by rw [mul_assoc, h', mul_one]
  have c0 : b * a' ≠ 0 := fun h => hb (by rw [← cab, h, zero_mul])
  obtain ⟨d, cd, dc⟩ := inv _ c0
  exact ⟨b * a',
    { toFun := fun x => b * a' * x
      invFun := fun x => d * x
      left_inv := fun x => (mul_assoc _ _ _).symm.trans (by rw [dc, one_mul])
      right_inv := fun x => (mul_assoc _ _ _).symm.trans (by rw [cd, one_mul])
      map_add' := mul_add _ }, fun _ => rfl, cab⟩

/-- Step 2: by `grp.self.all-alike` the additive group is trivial or `C_p^n`, and it is not trivial
as `1 ≠ 0`. -/
theorem sizes (R : Type*) [Ring R] [Finite R] (one : (1 : R) ≠ 0)
    (inv : ∀ a : R, a ≠ 0 → ∃ a' : R, a * a' = 1 ∧ a' * a = 1) :
    ∃ p n : ℕ, p.Prime ∧ 1 ≤ n ∧ Nonempty (R ≃+ (Fin n → ZMod p)) ∧ Nat.card R = p ^ n := by
  have : Nontrivial R := ⟨1, 0, one⟩
  have alike : AllAlike.Alike (Multiplicative R) := fun a b ha hb => by
    obtain ⟨-, α, -, h⟩ := multiply inv a.toAdd b.toAdd ha hb
    exact ⟨AddEquiv.toMultiplicative α, h⟩
  rcases AllAlike.alike_iff.mp alike with t | ⟨p, n, hp, hn, ⟨e⟩⟩
  · exact (one (t.elim (Multiplicative.ofAdd (1 : R)) (Multiplicative.ofAdd (0 : R)))).elim
  · let e' : R ≃+ (Fin n → ZMod p) := AddEquiv.toMultiplicative.symm e
    refine ⟨p, n, hp, hn, ⟨e'⟩, ?_⟩
    rw [Nat.card_congr e'.toEquiv]
    simp [Nat.card_pi]

/-- **`grp.self.division-sizes.proof`.** A finite ring with `1 ≠ 0` in which every `a ≠ 0` has an
inverse has the additive group `C_p^n` with `p` prime and `n ≥ 1`, and `p^n` elements. No field has
6, 10 or 12 elements. -/
theorem certificate :
    (∀ (R : Type*) [Ring R] [Finite R], (1 : R) ≠ 0 →
      (∀ a : R, a ≠ 0 → ∃ a' : R, a * a' = 1 ∧ a' * a = 1) →
      ∃ p n : ℕ, p.Prime ∧ 1 ≤ n ∧ Nonempty (R ≃+ (Fin n → ZMod p)) ∧ Nat.card R = p ^ n) ∧
    (∀ (K : Type*) [Field K], Nat.card K ≠ 6 ∧ Nat.card K ≠ 10 ∧ Nat.card K ≠ 12) := by
  refine ⟨fun R _ _ => sizes R, fun K _ => ?_⟩
  -- Two different primes cannot both divide the number of elements.
  have no : ∀ q m : ℕ, q.Prime → m ≠ 0 → 2 ∣ m → q ∣ m → q ≠ 2 → Nat.card K ≠ m := by
    intro q m hq m0 two hqm hq2 card
    have : Finite K := Nat.finite_of_card_ne_zero (card ▸ m0)
    obtain ⟨p, n, hp, -, -, h⟩ := sizes K one_ne_zero fun a ha =>
      ⟨a⁻¹, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha⟩
    rw [card] at h
    have a := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.prime_two.dvd_of_dvd_pow (h ▸ two))
    have b := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (h ▸ hqm))
    exact hq2 (b.trans a.symm)
  exact ⟨no 3 6 Nat.prime_three (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    no 5 10 Nat.prime_five (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    no 3 12 Nat.prime_three (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Arche.Lessons.Next.N2Self.DivisionSizes

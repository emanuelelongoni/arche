import Arche.Lessons.Rings.Witt
import Arche.Lessons.Rings.WittClasses

set_option autoImplicit false

namespace Arche.Witt

/-- x.ring.witt.conclude.solution step 1 and ring.witt.wedderburn.proof step 3. -/
theorem dimensionOne {R : Type*} [Ring R] [Finite R] (hne : (0 : R) ≠ 1)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) (C : Subring R)
    (hC : ∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c)
    {n : ℕ} (card : Nat.card R = Nat.card C ^ n) : n = 1 := by
  let : Nontrivial R := ⟨0, 1, hne⟩
  have big : 1 < Nat.card C := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have positive : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hn
    rw [hn, pow_zero] at card
    exact (Finite.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial R)).ne' card
  have classes := wittClasses hne inv C hC card
  obtain ⟨_, _, d, _, _, _, _, _, _, bounds, exactDiv, _, eq, _⟩ := classes
  exact (classEquation big positive d bounds exactDiv eq).2

/-- x.ring.witt.conclude.solution step 2, also used in x.ring.witt.solution
and ring.witt.wedderburn.proof. The inclusion is a bijection by finite counting. -/
theorem centreWhole {R : Type*} [Ring R] [Finite R] (C : Subring R)
    (card : Nat.card R = Nat.card C) : ∀ r : R, r ∈ C := by
  let := Fintype.ofFinite R
  let := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at card
  let e : C ≃ R := Fintype.equivOfCardEq card.symm
  have onto : Function.Surjective (Subtype.val : C → R) :=
    (Finite.injective_iff_surjective_of_equiv e).mp Subtype.val_injective
  intro r
  obtain ⟨c, rfl⟩ := onto r
  exact c.property

/-- x.ring.witt.conclude.solution, all three steps. -/
theorem conclude {R : Type*} [Ring R] [Finite R] (hne : (0 : R) ≠ 1)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) (C : Subring R)
    (hC : ∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c) :
    Module.finrank C R = 1 ∧
    (∀ n : ℕ, Nat.card R = Nat.card C ^ n → n = 1) ∧
    (∀ r : R, r ∈ C) ∧ ∀ r s : R, r * s = s * r := by
  obtain ⟨_, _, n, _, _, _, _, _, _, rank, card⟩ := wittCentre hne inv C hC
  -- Step 1. Apply the numerical conclusion to the actual dimension.
  have dimension : ∀ n : ℕ, Nat.card R = Nat.card C ^ n → n = 1 :=
    fun _ => dimensionOne hne inv C hC
  have one := rank.trans (dimension n card)
  -- Step 2. Equal finite sizes give equality.
  have whole : ∀ r : R, r ∈ C := by
    apply centreWhole C
    rw [dimension n card, pow_one] at card
    exact card
  -- Step 3. Every element is central.
  have commutative : ∀ r s : R, r * s = s * r := fun r => (hC r).mp (whole r)
  exact ⟨one, dimension, whole, commutative⟩

/-- x.ring.witt.solution, the five parts with one common exponent. -/
theorem wittExercise {R : Type*} [Ring R] [Finite R] (hne : (0 : R) ≠ 1)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) (C : Subring R)
    (hC : ∀ c : R, c ∈ C ↔ ∀ r : R, c * r = r * c) :
    ∃ (p k n : ℕ) (_ : Fact p.Prime),
      (0 < k ∧ 0 < n ∧ Nat.card C = p ^ k ∧
        (∃ residue : ZMod p →+* C, Function.Injective residue ∧
          (∀ m : ℕ, residue (m : ZMod p) = (m : C)) ∧
          (letI := residue.toModule; Module.finrank (ZMod p) C = k)) ∧
        Nonempty (C ≃+* GaloisField p k) ∧ Module.finrank C R = n ∧
        Nat.card R = Nat.card C ^ n) ∧
      (∀ x : R, ∃ d : ℕ, 0 < d ∧ d ≤ n ∧
        (∃ Z : Submodule C R, (∀ r, r ∈ Z ↔ x * r = r * x) ∧
          Module.finrank C Z = d ∧ Nat.card Z = Nat.card C ^ d) ∧
        ∃ U : Subgroup Rˣ,
        (∀ u : Rˣ, u ∈ U ↔ x * u = u * x) ∧ Nat.card U = Nat.card C ^ d - 1) ∧
      (∃ (r : ℕ) (x : Fin r → Rˣ) (d : Fin r → ℕ),
        Nat.card {u : Rˣ // ∀ v : Rˣ, u * v = v * u} = Nat.card C - 1 ∧
        (∀ i, ¬ ∀ v : Rˣ, x i * v = v * x i) ∧
        (∀ u : Rˣ, (¬ ∀ v : Rˣ, u * v = v * u) → ∃! i, IsConj (x i) u) ∧
        (∀ i, ∃ Z : Submodule C R, (∀ r, r ∈ Z ↔ (x i : R) * r = r * x i) ∧
          Module.finrank C Z = d i) ∧
        (∀ i, Nat.card {u : Rˣ // x i * u = u * x i} = Nat.card C ^ d i - 1) ∧
        (∀ i, 0 < d i ∧ d i < n) ∧
        (∀ i, (Nat.card C : ℤ) ^ d i - 1 ∣ (Nat.card C : ℤ) ^ n - 1) ∧
        (∀ i, (Nat.card {u : Rˣ // IsConj (x i) u} : ℤ) =
          ((Nat.card C : ℤ) ^ n - 1) / ((Nat.card C : ℤ) ^ d i - 1)) ∧
        (Nat.card C : ℤ) ^ n - 1 = ((Nat.card C : ℤ) - 1) +
          ∑ i, ((Nat.card C : ℤ) ^ n - 1) / ((Nat.card C : ℤ) ^ d i - 1)) ∧
      ((Polynomial.cyclotomic n ℤ).eval (Nat.card C : ℤ) ∣ (Nat.card C : ℤ) - 1 ∧ n = 1) ∧
      (Module.finrank C R = 1 ∧ (∀ r : R, r ∈ C) ∧ ∀ r s : R, r * s = s * r) := by
  -- Part 1. Fix the centre and dimensions.
  have centre := wittCentre hne inv C hC
  obtain ⟨p, k, n, hp, hk, hn, size, residue, iso, rank, card⟩ := centre
  -- Part 2. Count commuting elements.
  have centralisers := wittCentralisers hne inv C hC card
  -- Part 3. Form the class equation.
  have classes := wittClasses hne inv C hC card
  obtain ⟨r, x, d, _, count, nc, reps, spaces, orders, bounds, exactDiv, sizes, eq, _⟩ := classes
  let : Nontrivial R := ⟨0, 1, hne⟩
  -- Part 4. Apply the cyclotomic argument.
  have cyclotomic := classEquation (q := Nat.card C)
    (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) hn d bounds exactDiv eq
  -- Part 5. Recover dimension one and equality with the centre.
  have one := rank.trans cyclotomic.2
  have whole : ∀ r : R, r ∈ C := by
    apply centreWhole C
    rw [cyclotomic.2, pow_one] at card
    exact card
  exact ⟨p, k, n, hp, ⟨hk, hn, size, residue, iso, rank, card⟩, centralisers,
    ⟨r, x, d, count, nc, reps, spaces, orders, bounds, exactDiv, sizes, eq⟩,
    cyclotomic, one, whole, fun r => (hC r).mp (whole r)⟩

/-- ring.witt.wedderburn.proof, including the one-element ring. -/
theorem wedderburn {R : Type*} [Ring R] [Finite R]
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) : ∀ r s : R, r * s = s * r := by
  -- Step 1. The zero ring.
  by_cases hne : (0 : R) = 1
  · have zero (r : R) : r = 0 := calc
      r = r * 1 := (mul_one r).symm
      _ = r * 0 := by rw [hne]
      _ = 0 := mul_zero r
    exact fun r s => (zero (r * s)).trans (zero (s * r)).symm
  -- Step 2. Measure R over its centre.
  obtain ⟨C, hC⟩ := centreSubring R
  have centre := wittCentre hne inv C hC
  obtain ⟨_, _, n, _, _, _, _, _, _, _, card⟩ := centre
  -- Step 3. Apply the class equation and cyclotomic argument.
  have dimension := dimensionOne hne inv C hC card
  -- Step 4. Every element belongs to the centre.
  have whole : ∀ r : R, r ∈ C := by
    rw [dimension, pow_one] at card
    exact centreWhole C card
  exact fun r => (hC r).mp (whole r)

end Arche.Witt

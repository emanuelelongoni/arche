import Arche.Lessons.Rings.FactorPowers

set_option autoImplicit false

namespace Arche.Developments.OddNumber.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.circle.gcd.odd-number`, the box "Take the smaller
exponents".
-/

/-- In an integral domain with unique factorisation let `p₁, …, pₙ` be irreducible elements, no two of
which differ by a unit, and let `a = u ∏ pᵢ^eᵢ` and `b = v ∏ pᵢ^fᵢ` with units `u` and `v` and
exponents `≥ 0`. Then `∏ pᵢ^min(eᵢ, fᵢ)` divides `a` and `b`, and every common divisor of `a` and
`b` divides it. -/
theorem certificate (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (n : ℕ)
    (p : Fin n → R) (hp : ∀ i, Irreducible (p i)) (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (u v : Rˣ) (e f : Fin n → ℕ) (a b : R) (ha : a = u * ∏ i, p i ^ e i)
    (hb : b = v * ∏ i, p i ^ f i) :
    ∏ i, p i ^ min (e i) (f i) ∣ a ∧ ∏ i, p i ^ min (e i) (f i) ∣ b ∧
      ∀ d, d ∣ a → d ∣ b → d ∣ ∏ i, p i ^ min (e i) (f i) := by
  classical
  have inj : Function.Injective p := fun i j h => by
    by_contra hij
    exact hd i j hij (h ▸ Associated.refl _)
  let s : Finset R := Finset.univ.image p
  have hs : FactorPowers.Base s := by
    constructor
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hp i
    · intro x hx y hy h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      by_contra hij
      exact hd i j (fun h => hij (h ▸ rfl)) h
  -- the exponents as functions of the irreducible element
  let ex (e : Fin n → ℕ) (x : R) : ℕ := Function.extend p e 0 x
  have hex (e : Fin n → ℕ) (i : Fin n) : ex e (p i) = e i := inj.extend_apply e 0 i
  have hv (w : Rˣ) (e : Fin n → ℕ) (g : R → ℕ) (hg : ∀ i, g (p i) = e i) :
      FactorPowers.value s w g = w * ∏ i, p i ^ e i := by
    rw [FactorPowers.value, Finset.prod_image fun i _ j _ h => inj h, mul_comm]
    simp only [hg]
  have h := (FactorPowers.extrema hs u v (ex e) (ex f)).1
  rw [hv u e _ (hex e), hv v f _ (hex f), hv 1 (fun i => min (e i) (f i)) _
    fun i => by rw [hex, hex], Units.val_one, one_mul, ← ha, ← hb] at h
  exact h

end Arche.Developments.OddNumber.Claim2

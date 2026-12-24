import Mathlib

/-! Certificates for the claims of `library/pages/grp.actions.orbit-stabiliser-bijection.md`. -/

set_option autoImplicit false

open Pointwise MulAction

namespace Arche.Drills.Claims.OrbitStabiliser

/-- The claim `sizes-multiply`. It is enough that one point of the orbit has a stabiliser with 4
elements, and the group is not assumed to be finite. -/
theorem sizes_multiply {G X : Type*} [Group G] [MulAction G X] (x : X)
    (orb : Nat.card (orbit G x) = 6) (stab : Nat.card (stabilizer G x) = 4) :
    Nat.card G = 24 := by
  rw [← Nat.card_congr (orbitProdStabilizerEquivGroup G x), Nat.card_prod, orb, stab]

/-- The claim `two-names`. -/
theorem two_names {G X : Type*} [Group G] [MulAction G X] (x y : X) (h : G) (hy : y = h • x) :
    {g : G | g • x = y} = {g : G | ∃ s ∈ stabilizer G x, g = h * s} ∧
    {g : G | g • x = y} = {g : G | ∃ t ∈ stabilizer G y, g = t * h} ∧
    ∀ t : G, t ∈ stabilizer G y ↔ ∃ s ∈ stabilizer G x, t = h * s * h⁻¹ := by
  subst hy
  simp only [mem_stabilizer_iff]
  refine ⟨?_, ?_, fun t => ⟨fun ht => ⟨h⁻¹ * t * h, ?_, by group⟩, ?_⟩⟩
  · ext g
    constructor
    · intro hg
      exact ⟨h⁻¹ * g, by rw [mul_smul, show g • x = h • x from hg, inv_smul_smul], by simp⟩
    · rintro ⟨s, hs, rfl⟩
      change (h * s) • x = h • x
      rw [mul_smul, hs]
  · ext g
    constructor
    · intro hg
      exact ⟨g * h⁻¹, by rw [mul_smul, inv_smul_smul]; exact hg, by simp⟩
    · rintro ⟨t, ht, rfl⟩
      exact (mul_smul t h x).trans ht
  · rw [mul_smul, mul_smul, ht, inv_smul_smul]
  · rintro ⟨s, hs, rfl⟩
    rw [mul_smul, inv_smul_smul, mul_smul, hs]

/-- The claim `right-action`. A right action is written `act x g` for `x · g`, with
`x · e = x` and `x · (gh) = (x · g) · h`. The elements that leave `x` alone form a subgroup, and the
`g` with `x · g = x · h` form its right coset by `h`. -/
theorem right_action {G X : Type*} [Group G] (act : X → G → X) (one : ∀ x, act x 1 = x)
    (mul : ∀ x g h, act x (g * h) = act (act x g) h) (x : X) :
    ∃ S : Subgroup G, (∀ g, g ∈ S ↔ act x g = x) ∧
      ∀ h : G, {g : G | act x g = act x h} = {g : G | ∃ s ∈ S, g = s * h} := by
  let S : Subgroup G :=
    { carrier := {g | act x g = x}
      one_mem' := one x
      mul_mem' := fun {a b} (ha : act x a = x) (hb : act x b = x) => by
        change act x (a * b) = x
        rw [mul, ha, hb]
      inv_mem' := fun {a} (ha : act x a = x) => by
        change act x a⁻¹ = x
        have : act (act x a) a⁻¹ = x := by rw [← mul, mul_inv_cancel, one]
        rwa [ha] at this }
  refine ⟨S, fun g => Iff.rfl, fun h => ?_⟩
  ext g
  constructor
  · intro hg
    refine ⟨g * h⁻¹, ?_, by simp⟩
    change act x (g * h⁻¹) = x
    rw [mul, show act x g = act x h from hg, ← mul, mul_inv_cancel, one]
  · rintro ⟨s, hs, rfl⟩
    change act x (s * h) = act x h
    rw [mul, show act x s = x from hs]

/-- A sum of threes and fives. -/
theorem threes_and_fives {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i, f i = 3 ∨ f i = 5) :
    ∃ a b : ℕ, ∑ i ∈ s, f i = 3 * a + 5 * b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, rfl⟩
  | insert i s hi ih =>
    obtain ⟨a, b, h⟩ := ih
    rw [Finset.sum_insert hi, h]
    rcases hf i with h3 | h5
    · exact ⟨a + 1, b, by omega⟩
    · exact ⟨a, b + 1, by omega⟩

/-- The claim `commuting`. -/
theorem commuting {G X : Type*} [Group G] [MulAction G X] (hG : Nat.card G = 15)
    (hX : Nat.card X = 7) : ∃ x : X, ∀ g : G, g • x = x := by
  classical
  by_contra none
  have : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have size : ∀ x : X, Nat.card (orbit G x) = 3 ∨ Nat.card (orbit G x) = 5 := by
    intro x
    have d : Nat.card (orbit G x) ∣ 15 := by
      rw [← hG, ← Nat.card_congr (orbitProdStabilizerEquivGroup G x), Nat.card_prod]
      exact dvd_mul_right _ _
    have le : Nat.card (orbit G x) ≤ 7 := hX ▸ Finite.card_subtype_le (· ∈ orbit G x)
    have ne : Nat.card (orbit G x) ≠ 1 := by
      intro h
      have := (Nat.card_eq_one_iff_unique.mp h).1
      exact none ⟨x, fun g => congrArg Subtype.val
        (Subsingleton.elim (⟨g • x, g, rfl⟩ : orbit G x) ⟨x, mem_orbit_self x⟩)⟩
    generalize Nat.card (orbit G x) = n at d le ne
    interval_cases n <;> revert d ne <;> decide
  have : Fintype (orbitRel.Quotient G X) := Fintype.ofFinite _
  have sum := Nat.card_congr (selfEquivSigmaOrbits G X)
  rw [hX, Nat.card_sigma] at sum
  obtain ⟨a, b, h⟩ := threes_and_fives Finset.univ
    (fun q : orbitRel.Quotient G X => Nat.card (orbit G q.out)) fun q => size q.out
  rw [h] at sum
  omega

/-- The claim `image-of-a-homomorphism`. -/
theorem image_of_a_homomorphism {G K : Type*} [Group G] [Group K] (f : G →* K) :
    ∃ _ : MulAction G K, (∀ (g : G) (y : K), g • y = f g * y) ∧
      orbit G (1 : K) = Set.range f ∧ stabilizer G (1 : K) = f.ker := by
  let A : MulAction G K :=
    { smul := fun g y => f g * y
      one_smul := fun y => by change f 1 * y = y; simp
      mul_smul := fun a b y => by change f (a * b) * y = f a * (f b * y); simp [mul_assoc] }
  have r : ∀ (g : G) (y : K), g • y = f g * y := fun _ _ => rfl
  refine ⟨A, r, ?_, ?_⟩
  · ext y
    simp [mem_orbit_iff, r]
  · ext g
    rw [mem_stabilizer_iff, r, mul_one, MonoidHom.mem_ker]

/-- The claim `product-action`. -/
theorem product_action {G : Type*} [Group G] (H K : Subgroup G) :
    ∃ _ : MulAction (H × K) G, (∀ (p : H × K) (g : G), p • g = (p.1 : G) * g * (p.2 : G)⁻¹) ∧
      orbit (H × K) (1 : G) = (H : Set G) * (K : Set G) ∧
      ∀ p : H × K, p ∈ stabilizer (H × K) (1 : G) ↔
        ∃ x : G, x ∈ H ⊓ K ∧ (p.1 : G) = x ∧ (p.2 : G) = x := by
  let A : MulAction (H × K) G :=
    { smul := fun p g => (p.1 : G) * g * (p.2 : G)⁻¹
      one_smul := fun g => by change ((1 : H) : G) * g * ((1 : K) : G)⁻¹ = g; simp
      mul_smul := fun p q g => by
        change ((p.1 * q.1 : H) : G) * g * ((p.2 * q.2 : K) : G)⁻¹ =
          (p.1 : G) * ((q.1 : G) * g * (q.2 : G)⁻¹) * (p.2 : G)⁻¹
        push_cast; group }
  have r : ∀ (p : H × K) (g : G), p • g = (p.1 : G) * g * (p.2 : G)⁻¹ := fun _ _ => rfl
  refine ⟨A, r, ?_, ?_⟩
  · ext g
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, p.1.2, (p.2 : G)⁻¹, K.inv_mem p.2.2, by simp [r]⟩
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨(⟨h, hh⟩, ⟨k⁻¹, K.inv_mem hk⟩), by simp [r]⟩
  · intro p
    rw [mem_stabilizer_iff, r, mul_one, mul_inv_eq_one]
    constructor
    · intro h
      exact ⟨p.1, ⟨p.1.2, h ▸ p.2.2⟩, rfl, h.symm⟩
    · rintro ⟨x, -, h1, h2⟩
      rw [h1, h2]

/-- The claim `coset-stabiliser`: `G` acts by `g · aH = gaH`, any two cosets lie in one orbit, and
the stabiliser of the coset `H` is `H`. -/
theorem coset_stabiliser {G : Type*} [Group G] (H : Subgroup G) :
    (∀ g a : G, g • (a : G ⧸ H) = ((g * a : G) : G ⧸ H)) ∧
    (∀ c d : G ⧸ H, d ∈ orbit G c) ∧ stabilizer G ((1 : G) : G ⧸ H) = H := by
  refine ⟨fun g a => rfl, fun c d => ?_, ?_⟩
  · exact exists_smul_eq G c d
  · ext g
    rw [mem_stabilizer_iff, show g • ((1 : G) : G ⧸ H) = ((g * 1 : G) : G ⧸ H) from rfl, eq_comm,
      QuotientGroup.eq]
    simp

end Arche.Drills.Claims.OrbitStabiliser

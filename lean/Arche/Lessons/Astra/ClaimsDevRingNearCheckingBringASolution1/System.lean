import Mathlib.Tactic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Matrix.Mul

namespace Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution1.System

open Matrix

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)

def Solves (x : Fin n → ℚ) : Prop :=
  A.map (Int.castRingHom ℚ) *ᵥ x = fun i => (b i : ℚ)

/-- The multipliers r for which Az = rb has an integral solution. -/
def works : Ideal ℤ where
  carrier := {r | ∃ z, A *ᵥ z = r • b}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro r s ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by rw [mulVec_add, hu, hv, add_smul]⟩
  smul_mem' := by
    rintro r s ⟨u, hu⟩
    exact ⟨r • u, by rw [mulVec_smul, hu, smul_eq_mul, mul_smul]⟩

private theorem clear {x : Fin n → ℚ} (hx : Solves A b x) {r : ℤ} {u : Fin n → ℤ}
    (hu : ∀ i, (u i : ℚ) = r * x i) : A *ᵥ u = r • b := by
  have he : (Int.castRingHom ℚ) ∘ u = (r : ℚ) • x := funext hu
  funext i
  apply Int.cast_injective (α := ℚ)
  change Int.castRingHom ℚ ((A *ᵥ u) i) = _
  rw [RingHom.map_mulVec, he, mulVec_smul, hx]
  simp

private theorem outside (p : ℕ) (hp : p.Prime) (x : Fin n → ℚ) (hx : Solves A b x)
    (hd : ∀ i, ¬ p ∣ (x i).den) : ∃ r ∈ works A b, ¬ (p : ℤ) ∣ r := by
  let D := ∏ i, (x i).den
  have avoid : ¬ p ∣ D := by
    intro h
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) _).mp h
    exact hd i hi
  refine ⟨D, ?_, by exact_mod_cast avoid⟩
  have hi (i : Fin n) : ∃ u : ℤ, (u : ℚ) = (D : ℚ) * x i := by
    have d : (x i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := d
    refine ⟨k * (x i).num, ?_⟩
    rw [hk]
    push_cast
    rw [mul_comm ((x i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  choose u hu using hi
  exact ⟨u, clear A b hx (by simpa using hu)⟩

theorem m6 :
    ((∀ p : ℕ, p.Prime → ∃ x, Solves A b x ∧ ∀ i, ¬ p ∣ (x i).den) →
      ∃ z : Fin n → ℤ, A *ᵥ z = b) ∧
    (∀ (x y : Fin n → ℚ) (k l : ℕ), Solves A b x → Solves A b y →
      (∀ i, ∃ u : ℤ, (u : ℚ) = 2 ^ k * x i) →
      (∀ i, ∃ v : ℤ, (v : ℚ) = 3 ^ l * y i) →
      ∃ (c d : ℤ) (z : Fin n → ℤ), c * 2 ^ k + d * 3 ^ l = 1 ∧
        (∀ i, (z i : ℚ) = c * 2 ^ k * x i + d * 3 ^ l * y i) ∧ A *ᵥ z = b) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (works A b)).principal
    change works A b = Ideal.span {g} at hg
    have hu : IsUnit g := by
      by_contra hn
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (fun e => hn (Int.isUnit_iff_natAbs_eq.mpr e))
      obtain ⟨x, hx, hx'⟩ := h p hp
      obtain ⟨r, hr, hpr⟩ := outside A b p hp x hx hx'
      rw [hg, Ideal.mem_span_singleton] at hr
      exact hpr ((Int.natCast_dvd.mpr hd).trans hr)
    have h₁ : (1 : ℤ) ∈ works A b := by
      rw [hg, Ideal.mem_span_singleton]
      exact hu.dvd
    obtain ⟨z, hz⟩ := h₁
    exact ⟨z, by simpa using hz⟩
  · intro x y k l hx hy hx' hy'
    choose u hu using hx'
    choose v hv using hy'
    have h₂ : IsCoprime (2 : ℤ) 3 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
    obtain ⟨c, d, he⟩ := (show IsCoprime ((2 : ℤ) ^ k) (3 ^ l) from h₂.pow_left.pow_right)
    refine ⟨c, d, c • u + d • v, he, ?_, ?_⟩
    · intro i
      simp [hu, hv, mul_assoc]
    · have h₃ : A *ᵥ u = (2 : ℤ) ^ k • b := clear A b hx (by simpa using hu)
      have h₄ : A *ᵥ v = (3 : ℤ) ^ l • b := clear A b hy (by simpa using hv)
      rw [mulVec_add, mulVec_smul, mulVec_smul, h₃, h₄, ← mul_smul, ← mul_smul,
        ← add_smul, he, one_smul]

end Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution1.System

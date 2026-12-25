import Arche.Lessons.First.W2Structures.OneClass
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false

namespace Arche.Developments.EightCases.Claim7
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.OneClass

/-!
Certificate for the claim `m7` of `dev.alg.structures.distributive.eight-cases`, stated in the section
"Back to the eight cases": the windows of the positive integers with the greatest common divisor and
the least common multiple.

A lattice `L` with its two operations is the algebra `latAlg L`, and `{0, 1}` with "the smaller" and
"the larger" is `latAlg (Fin 2)`.
-/

/-- The positive integers. -/
def Pos : Type := {n : ℕ // 0 < n}

/-- The lattice of the positive integers: `a ≤ b` means that `a` divides `b`, the meet is the
greatest common divisor and the join is the least common multiple. -/
instance : Lattice Pos where
  le a b := a.1 ∣ b.1
  le_refl a := dvd_refl a.1
  le_trans _ _ _ h k := dvd_trans h k
  le_antisymm _ _ h k := Subtype.ext (Nat.dvd_antisymm h k)
  inf a b := ⟨Nat.gcd a.1 b.1, Nat.gcd_pos_of_pos_left _ a.2⟩
  sup a b := ⟨Nat.lcm a.1 b.1, Nat.lcm_pos a.2 b.2⟩
  inf_le_left a b := Nat.gcd_dvd_left a.1 b.1
  inf_le_right a b := Nat.gcd_dvd_right a.1 b.1
  le_inf _ _ _ h k := Nat.dvd_gcd h k
  le_sup_left a b := Nat.dvd_lcm_left a.1 b.1
  le_sup_right a b := Nat.dvd_lcm_right a.1 b.1
  sup_le _ _ _ h k := Nat.lcm_dvd h k

/-- A prime power divides the least common multiple of two positive integers only if it divides one
of them: the exponent of `p` in the multiple is the larger of the two exponents. -/
lemma pow_dvd_lcm {p : ℕ} (hp : p.Prime) (k : ℕ) (a b : Pos) :
    p ^ k ∣ Nat.lcm a.1 b.1 ↔ p ^ k ∣ a.1 ∨ p ^ k ∣ b.1 := by
  have ha := a.2.ne'
  have hb := b.2.ne'
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb), hp.pow_dvd_iff_le_factorization ha,
    hp.pow_dvd_iff_le_factorization hb, Nat.factorization_lcm ha hb]
  exact le_sup_iff

/-- The prime powers that divide `a` and `b` determine whether `a` divides `b`. -/
lemma dvd_of_windows {a b : Pos}
    (h : ∀ p k : ℕ, p.Prime → 1 ≤ k → p ^ k ∣ a.1 → p ^ k ∣ b.1) : a.1 ∣ b.1 := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd b.1 a.1).mpr fun p k hp hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · exact (pow_zero p).symm ▸ one_dvd _
  · exact h p k hp k0 hk

/-- The answer to "both?" is the smaller of the two answers. -/
lemma answer_and {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : R ↔ P ∧ Q) :
    (if R then 1 else 0 : Fin 2) = (if P then 1 else 0) ⊓ (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [h, hP, hQ]

/-- The answer to "at least one of the two?" is the larger of the two answers. -/
lemma answer_or {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : R ↔ P ∨ Q) :
    (if R then 1 else 0 : Fin 2) = (if P then 1 else 0) ⊔ (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [h, hP, hQ]

/-- The window "does `p ^ k` divide the number?". -/
def window {p : ℕ} (hp : p.Prime) (k : ℕ) : Hom (latAlg Pos) (latAlg (Fin 2)) where
  toFun := fun n : Pos => (if p ^ k ∣ n.1 then 1 else 0 : Fin 2)
  map_op
    | .meet, _ => answer_and Nat.dvd_gcd_iff
    | .join, x => answer_or (pow_dvd_lcm hp k (x (0 : Fin 2)) (x (1 : Fin 2)))

/-- The claim `m7`. -/
theorem certificate :
    -- the two operations are the greatest common divisor and the least common multiple
    (∀ a b : Pos, (a ⊓ b).1 = Nat.gcd a.1 b.1 ∧ (a ⊔ b).1 = Nat.lcm a.1 b.1) ∧
    -- for a prime `p` and `k ≥ 1` the map `n ↦ (p ^ k divides n)` is a homomorphism onto `{0, 1}`
    (∀ p k : ℕ, p.Prime → 1 ≤ k → ∃ f : Hom (latAlg Pos) (latAlg (Fin 2)),
      (∀ n : Pos, f n = (if p ^ k ∣ n.1 then 1 else 0 : Fin 2)) ∧ Function.Surjective f) ∧
    -- two different positive integers are told apart by one of these maps
    ∀ a b : Pos, a ≠ b → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧
      (if p ^ k ∣ a.1 then 1 else 0 : Fin 2) ≠ if p ^ k ∣ b.1 then 1 else 0 := by
  refine ⟨fun a b => ⟨rfl, rfl⟩, fun p k hp hk => ⟨window hp k, fun _ => rfl, ?_⟩, fun a b ne => ?_⟩
  · have h0 : window hp k (⟨1, one_pos⟩ : Pos) = (0 : Fin 2) :=
      ite_eq_right fun h => (Nat.one_lt_pow (by omega) hp.one_lt).ne' (Nat.dvd_one.mp h)
    have h1 : window hp k (⟨p ^ k, pow_pos hp.pos k⟩ : Pos) = (1 : Fin 2) := ite_eq_left dvd_rfl
    exact Fin.forall_fin_two.mpr ⟨⟨_, h0⟩, ⟨_, h1⟩⟩
  · by_contra k
    push Not at k
    have key (p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) : p ^ j ∣ a.1 ↔ p ^ j ∣ b.1 := by
      have := k p j hp hj
      by_cases h : p ^ j ∣ a.1 <;> by_cases h' : p ^ j ∣ b.1 <;> simp_all
    exact ne (Subtype.ext (Nat.dvd_antisymm
      (dvd_of_windows fun p j hp hj => (key p j hp hj).mp)
      (dvd_of_windows fun p j hp hj => (key p j hp hj).mpr)))

end Arche.Developments.EightCases.Claim7

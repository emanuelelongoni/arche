import Mathlib
namespace Arche.Lessons.ModulesPid.FalsePrimes
open Matrix

lemma evenCase (x : ℤ) : 4*x ≡ 2 [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  omega

lemma oddCase {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) :
    ∃ x : ℤ, 4*x ≡ 2 [ZMOD (p : ℤ)] := by
  have cop : Nat.Coprime 4 p := by
    have h := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hne)
    exact h.mul_left h
  obtain ⟨u,v,e⟩ := Nat.isCoprime_iff_coprime.mpr cop
  norm_num at e
  refine ⟨2*u,Int.modEq_iff_dvd.mpr ⟨2*v,?_⟩⟩
  linear_combination -2 * e

/-- mod.pid.false-primes.witness -/
theorem witness :
    (∀ x : ℤ, 4*x ≡ 2 [ZMOD 2]) ∧
    (∀ p : ℕ, p.Prime → ∃ x : ℤ, 4*x ≡ 2 [ZMOD (p : ℤ)]) ∧
    (¬ ∃ x : ℤ, 4*x = 2) ∧ (¬ ∃ x : ℤ, 4*x ≡ 2 [ZMOD 4]) := by
  refine ⟨evenCase,?_,by omega,?_⟩
  · intro p hp
    by_cases h : p = 2
    · subst p
      exact ⟨0,evenCase 0⟩
    exact oddCase hp h
  · rintro ⟨x,h⟩
    rw [Int.modEq_iff_dvd] at h
    omega

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
def Sol (N : ℕ) := ∃ x z, b = A *ᵥ x + (N : ℤ) • z

lemma combine {r s : ℕ} (cop : IsRelPrime r s) (hr : Sol A b r) (hs : Sol A b s) :
    Sol A b (r*s) := by
  obtain ⟨u,v,e⟩ := Nat.isCoprime_iff_coprime.mpr (Nat.coprime_iff_isRelPrime.mpr cop)
  obtain ⟨x,z,hx⟩ := hr
  obtain ⟨y,w,hy⟩ := hs
  refine ⟨(v*s) • x + (u*r) • y, v • z + u • w,?_⟩
  rw [mulVec_add,mulVec_smul,mulVec_smul,Nat.cast_mul]
  calc
    b = (v*s) • b + (u*r) • b := by rw [← add_smul,add_comm,e,one_smul]
    _ = _ := by
      conv_lhs =>
        lhs
        rw [hx]
      conv_lhs =>
        rhs
        rw [hy]
      module

/-- mod.pid.false-primes.witness, Chinese remainder step of the correction. -/
theorem allModuli (h : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → Sol A b (p^k)) :
    ∀ N : ℕ, 0 < N → Sol A b N := by
  have one : Sol A b 1 := ⟨0,b,by simp⟩
  intro N
  induction N using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => simp
  | h1 hu => rw [Nat.isUnit_iff.mp hu]; exact fun _ => one
  | hpr i hp =>
    intro _
    cases i with
    | zero => simpa using one
    | succ k => exact h _ (Nat.prime_iff.mpr hp) _ (by omega)
  | hcp cop hx hy =>
    intro pos
    exact combine A b cop (hx (Nat.pos_of_mul_pos_right pos)) (hy (Nat.pos_of_mul_pos_left pos))
end Arche.Lessons.ModulesPid.FalsePrimes

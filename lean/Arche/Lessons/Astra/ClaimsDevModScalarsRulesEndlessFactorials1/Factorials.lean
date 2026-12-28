import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Factorials
open Finset
noncomputable section

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def s (m : ℕ) := ∑ k ∈ range m, Nat.factorial k

def t (a : A) := ∑ᶠ k : ℕ, k.factorial • a

lemma later (a : A) {m : ℕ} (ha : m.factorial • a = 0) {k : ℕ} (hk : m ≤ k) :
    k.factorial • a = 0 := by
  obtain ⟨r,hr⟩ := Nat.factorial_dvd_factorial hk
  rw [hr,mul_comm,mul_smul,ha,smul_zero]

lemma truncate (a : A) {m : ℕ} (ha : m.factorial • a = 0) : t a = s m • a := by
  rw [t,s,Finset.sum_smul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  exact mem_range.mpr (lt_of_not_ge fun h => hk (later a ha h))

lemma killed [Finite A] (a : A) : (Nat.card A).factorial • a = 0 := by
  obtain ⟨r,hr⟩ := Nat.dvd_factorial (Nat.card_pos (α := A)) le_rfl
  rw [hr,mul_comm,mul_smul,card_nsmul_eq_zero',smul_zero]

lemma finite [Finite A] (a : A) : (Function.support fun k : ℕ => k.factorial • a).Finite := by
  apply (range (Nat.card A)).finite_toSet.subset
  intro k hk
  exact mem_range.mpr (lt_of_not_ge fun h => hk (later a (killed a) h))

lemma natural [Finite A] (f : A →+ B) (a : A) : f (t a) = t (f a) := by
  have h : (Nat.card A).factorial • f a = 0 := by rw [← map_nsmul,killed,map_zero]
  rw [truncate a (killed a),truncate (f a) h,map_nsmul]

lemma clock (n m : ℕ) (hd : n ∣ m.factorial) (a : ZMod n) :
    t a = (s m : ZMod n) * a := by
  have h : m.factorial • a = 0 := by
    rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul]
  rw [truncate a h,nsmul_eq_mul]

theorem certificate [Finite A] (a : A) (f : A →+ B) :
    (Function.support fun k : ℕ => k.factorial • a).Finite ∧ f (t a) = t (f a) ∧
    (∀ x : ZMod 5, t x = 4*x) ∧ (∀ x : ZMod 7, t x = 6*x) ∧ (∀ x : ZMod 12, t x = 10*x) := by
  refine ⟨finite a,natural f a,?_,?_,?_⟩
  · intro x
    rw [clock 5 5 (by decide),show (s 5 : ZMod 5) = 4 by decide]
  · intro x
    rw [clock 7 7 (by decide),show (s 7 : ZMod 7) = 6 by decide]
  · intro x
    rw [clock 12 4 (by decide),show (s 4 : ZMod 12) = 10 by decide]

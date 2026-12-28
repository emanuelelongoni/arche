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

lemma next_s (m : ℕ) : s (m+1) = s m + m.factorial := by rw [s,s,sum_range_succ]

lemma half (m : ℕ) (hm : 4 ≤ m) : 2 * s m ≤ m.factorial := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [next_s,Nat.factorial_succ]
    nlinarith

lemma impossible : ¬ ∃ N : ℤ, ∀ m : ℕ, 1 ≤ m → N ≡ s m [ZMOD m.factorial] := by
  rintro ⟨N,hN⟩
  have he (m : ℕ) (hm : 2*N.natAbs+4 ≤ m) : (s m : ℤ) = N := by
    have h := half m (by omega)
    have h' := Nat.self_le_factorial m
    have hd := (hN m (by omega)).dvd
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))
  let m := 2*N.natAbs+4
  have h := he m le_rfl
  have h' := he (m+1) (Nat.le_succ m)
  rw [next_s] at h'
  have := Nat.factorial_pos m
  omega

theorem noInteger :
    (∀ m : ℕ, 4 ≤ m → 2*s m ≤ m.factorial) ∧
    (¬ ∃ N : ℤ, ∀ m : ℕ, 1 ≤ m → N ≡ s m [ZMOD m.factorial]) ∧
    ¬ ∃ N : ℤ, ∀ (G : Type) [AddCommGroup G] [Finite G], ∀ a : G, t a = N • a := by
  refine ⟨half,impossible,?_⟩
  rintro ⟨N,hN⟩
  apply impossible
  refine ⟨N,?_⟩
  intro m _
  let : NeZero m.factorial := ⟨(Nat.factorial_pos m).ne'⟩
  have h := hN (ZMod m.factorial) 1
  rw [clock m.factorial m (dvd_refl _),zsmul_eq_mul,mul_one,mul_one] at h
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  exact h.symm

lemma telescopes (m : ℕ) :
    (∑ k ∈ range m, k*k.factorial) + 1 = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,Nat.factorial_succ]
    linarith

theorem weighted [Finite A] (a : A) :
    (∀ m : ℕ, 1 ≤ m → (∑ k ∈ range m, k*k.factorial) = m.factorial - 1) ∧
    (Function.support fun k : ℕ => (k*k.factorial) • a).Finite ∧
    (∑ᶠ k : ℕ, (k*k.factorial) • a) = -a := by
  have hs : Function.support (fun k : ℕ => (k*k.factorial) • a) ⊆
      (range (Nat.card A) : Set ℕ) := by
    intro k hk
    apply mem_range.mpr
    by_contra! h
    apply hk
    dsimp only
    rw [mul_smul,later a (killed a) h,smul_zero]
  refine ⟨fun m _ => by have := telescopes m; omega,
    (range (Nat.card A)).finite_toSet.subset hs,?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs,← Finset.sum_smul]
  apply eq_neg_of_add_eq_zero_left
  simpa [add_smul] using (congrArg (fun n : ℕ => n • a) (telescopes (Nat.card A))).trans (killed a)

end
end Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Factorials

import Mathlib
import Arche.Lessons.Padic.Hensel
import Arche.Lessons.Padic.Squares
open Polynomial PadicInt Filter Topology
namespace Arche.Lessons.Padic.LocalGlobal
open Hensel Squares
variable {p : ℕ} [hp : Fact p.Prime]

def poly {R : Type} [CommRing R] (x : R) := (x^2-2)*(x^2-17)*(x^2-34)

lemma once (n l : ℕ) (hl : Nat.Prime l) (d : l ∣ n) (nd : ¬ l^2 ∣ n) (x : ℚ) :
    x^2 ≠ n := by
  intro e
  have sq : IsSquare (n : ℚ) := ⟨x,by rw [← sq,e]⟩
  obtain ⟨b,hb⟩ := (Rat.isSquare_natCast_iff.mp sq).exists_sq
  rw [hb] at d nd
  exact nd (pow_dvd_pow_of_dvd (hl.dvd_of_dvd_pow d) 2)

lemma rational (x : ℚ) : poly x ≠ 0 := by
  have h2 := once 2 2 (by decide) (by decide) (by decide) x
  have h17 := once 17 17 (by decide) (by decide) (by decide) x
  have h34 := once 34 2 (by decide) (by decide) (by decide) x
  norm_num at h2 h17 h34
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h2) (sub_ne_zero.mpr h17)) (sub_ne_zero.mpr h34)

lemma residues (p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (h17 : (17 : ZMod p) ≠ 0) :
    IsSquare (2 : ZMod p) ∨ IsSquare (17 : ZMod p) ∨ IsSquare (34 : ZMod p) := by
  by_cases a : IsSquare (2 : ZMod p)
  · exact Or.inl a
  by_cases b : IsSquare (17 : ZMod p)
  · exact Or.inr (Or.inl b)
  have e : legendreSym p (2*17) = 1 := by
    rw [legendreSym.mul,(legendreSym.eq_neg_one_iff _).mpr (by norm_num; exact a),
      (legendreSym.eq_neg_one_iff _).mpr (by norm_num; exact b)]
    norm_num
  have ne : ((↑(2*17 : ℤ)) : ZMod p) ≠ 0 := by
    rw [Int.cast_mul]; exact mul_ne_zero (by norm_num; exact h2) (by norm_num; exact h17)
  right; right
  have := (legendreSym.eq_one_iff p ne).mp e
  norm_num at this
  exact this

private lemma seventeenOdd : (17 : ZMod 2) ≠ 0 := by decide
private lemma six : (2 : ZMod 17) = 6*6 := by decide

lemma localInt (p : ℕ) [hp : Fact p.Prime] : ∃ x : ℤ_[p], poly x = 0 := by
  have cases : IsSquare (2 : ℤ_[p]) ∨ IsSquare (17 : ℤ_[p]) ∨ IsSquare (34 : ℤ_[p]) := by
    by_cases h : p = 2
    · subst p
      right; left
      exact (two _ ((unitRed _).mpr (by rw [map_ofNat]; exact seventeenOdd))).mpr ⟨2,by ring⟩
    have n2 : (2 : ZMod p) ≠ 0 := by
      exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
        rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two]; exact h)
    have liftSq (x : ℤ_[p]) (nx : toZMod x ≠ 0) := (odd h x ((unitRed _).mpr nx)).mpr
    by_cases k : p = 17
    · left
      apply liftSq _ (by rw [map_ofNat]; exact n2)
      rw [map_ofNat]
      subst p
      exact ⟨6,six⟩
    have n17 : (17 : ZMod p) ≠ 0 := by
      exact_mod_cast (show ((17 : ℕ) : ZMod p) ≠ 0 by
        rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 17)]
        exact k)
    have n34 : (34 : ZMod p) ≠ 0 := by
      rw [show (34 : ZMod p) = 2*17 by ring]; exact mul_ne_zero n2 n17
    rcases residues p n2 n17 with a|b|c
    · left; apply liftSq <;> rw [map_ofNat] <;> assumption
    · right; left; apply liftSq <;> rw [map_ofNat] <;> assumption
    · right; right; apply liftSq <;> rw [map_ofNat] <;> assumption
  rcases cases with h|h|h <;> obtain ⟨x,hx⟩ := h.exists_sq <;> exact ⟨x,by simp [poly,← hx]⟩

lemma fieldRoot (p : ℕ) [Fact p.Prime] : ∃ x : ℚ_[p], poly x = 0 := by
  obtain ⟨x,hx⟩ := localInt p
  refine ⟨x,?_⟩
  have h := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hx
  simp only [poly,PadicInt.coe_mul,PadicInt.coe_sub,PadicInt.coe_pow,PadicInt.coe_zero] at h
  exact h

lemma crt (m : ℕ) (hm : 1 ≤ m) : ∃ x : ZMod m, poly x = 0 := by
  let E := ZMod.equivPi m (by omega)
  have each (l : m.primeFactors) : ∃ x : ZMod (l.val^m.factorization l), poly x = 0 := by
    let : Fact l.val.Prime := ⟨(Nat.mem_primeFactors.mp l.property).1⟩
    obtain ⟨x,hx⟩ := localInt l.val
    exact ⟨toZModPow _ x,by simpa [poly,map_ofNat] using congrArg (toZModPow (m.factorization l)) hx⟩
  choose s hs using each
  refine ⟨E.symm s,E.injective ?_⟩
  rw [map_zero]
  simp only [poly,map_mul,map_sub,map_pow,map_ofNat,RingEquiv.apply_symm_apply]
  funext l
  exact hs l

/-- nt.padic.local-global-fails.proof -/
theorem failure :
    (∀ x : ℚ, (x^2-2)*(x^2-17)*(x^2-34) ≠ 0) ∧
    (∃ x : ℝ, (x^2-2)*(x^2-17)*(x^2-34) = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∃ x : ℚ_[p], (x^2-2)*(x^2-17)*(x^2-34) = 0) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ x : ZMod m, (x^2-2)*(x^2-17)*(x^2-34) = 0 :=
  ⟨rational,⟨Real.sqrt 2,by rw [Real.sq_sqrt (by norm_num)]; ring⟩,fun p _ => fieldRoot p,crt⟩

end Arche.Lessons.Padic.LocalGlobal

import Mathlib
import Arche.Lessons.Padic.Hensel
import Arche.Lessons.Padic.Squares
open Polynomial PadicInt Filter Topology
namespace Arche.Lessons.Padic.NoOrder
open Hensel Squares
variable {p : ℕ} [hp : Fact p.Prime]

private lemma seven : (-7 : ZMod 2) ≠ 0 := by decide

lemma negativeSquare (p : ℕ) [hp : Fact p.Prime] :
    ∃ n : ℕ, 0 < n ∧ IsSquare (-(n : ℚ_[p])) := by
  by_cases h : p = 2
  · subst p
    have hu : IsUnit (-7 : ℤ_[2]) := (unitRed _).mpr (by rw [map_neg,map_ofNat]; exact seven)
    have hs := (two _ hu).mpr ⟨-1,by ring⟩
    refine ⟨7,by decide,?_⟩
    have e : (-7 : ℤ_[2]) = -((7 : ℕ) : ℤ_[2]) := by norm_num
    have t := (integralSquare _ hu).mpr hs
    rw [e,PadicInt.coe_neg,PadicInt.coe_natCast] at t
    exact t
  have rem : toZMod (1-(p : ℤ_[p])) = 1 := by simp
  have hu := (unitRed _).mpr (rem.trans_ne one_ne_zero)
  have hs := (odd h _ hu).mpr (by rw [rem]; exact ⟨1,by simp⟩)
  refine ⟨p-1,Nat.sub_pos_of_lt hp.out.one_lt,?_⟩
  rw [Nat.cast_sub hp.out.one_le,Nat.cast_one,neg_sub]
  simpa using (integralSquare _ hu).mpr hs

lemma impossible (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (φ : ℚ_[p] →+* K) : False := by
  obtain ⟨n,hn,hs⟩ := negativeSquare p
  obtain ⟨x,hx⟩ := hs.exists_sq
  have e := congrArg φ hx
  rw [map_neg,map_natCast,map_pow] at e
  have pos : (0 : K) < n := by exact_mod_cast hn
  exact (neg_lt_zero.mpr pos).not_ge (e.symm ▸ sq_nonneg (φ x))

/-- nt.padic.no-order.proof (a) -/
theorem unordered (p : ℕ) [Fact p.Prime] :
    (∀ _ : LinearOrder ℚ_[p], ¬ IsStrictOrderedRing ℚ_[p]) ∧
    IsEmpty (ℚ_[p] ≃+* ℝ) ∧ ∀ K : Subfield ℝ, IsEmpty (ℚ_[p] ≃+* K) := by
  refine ⟨?_,⟨fun e => impossible p ℝ e.toRingHom⟩,fun K =>
    ⟨fun e => impossible p ℝ (K.subtype.comp e.toRingHom)⟩⟩
  intro o h
  exact impossible p ℚ_[p] (RingHom.id _)

lemma rootAtOther (q r : ℕ) [hq : Fact q.Prime] (hr : r.Prime) (lt : q < r) (ne : p ≠ q) :
    ∃ y : ℚ_[q], y^r = (p : ℚ_[q])^(q-1) := by
  have np : (p : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hq.out hp.out]
    exact Ne.symm ne
  have nr : (r : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hq.out hr]
    exact lt.ne
  let f : ℤ_[q][X] := X^r - C ((p : ℤ_[q])^(q-1))
  have hf : toZMod (f.eval 1) = 0 := by simp [f,ZMod.pow_card_sub_one_eq_one np]
  have hd : toZMod (f.derivative.eval 1) ≠ 0 := by
    unfold f
    rw [map_sub,derivative_C,sub_zero,derivative_X_pow]
    simp [nr]
  obtain ⟨b,⟨hb,_⟩,_⟩ := (simple f 1 hf hd).2
  have eq : b^r = (p : ℤ_[q])^(q-1) := by simpa [f,sub_eq_zero] using hb
  exact ⟨b,by rw [← PadicInt.coe_pow,eq,PadicInt.coe_pow,PadicInt.coe_natCast]⟩

/-- nt.padic.no-order.proof (b) -/
theorem distinct (p q : ℕ) [Fact p.Prime] [hq : Fact q.Prime] (ne : p ≠ q) :
    IsEmpty (ℚ_[p] ≃+* ℚ_[q]) := by
  obtain ⟨r,lt,hr⟩ := Nat.exists_infinite_primes (q+1)
  obtain ⟨y,hy⟩ := rootAtOther q r hr lt ne
  have noRoot (x : ℚ_[p]) (h : x^r = (p : ℚ_[p])^(q-1)) : False := by
    have val := congrArg Padic.valuation h
    rw [Padic.valuation_pow,Padic.valuation_pow,Padic.valuation_p,mul_one] at val
    have bound : (0 : ℤ) < ↑(q-1 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hq.out.one_lt
    have dvd : (r : ℤ) ∣ ↑(q-1 : ℕ) := ⟨_,val.symm⟩
    have := Int.le_of_dvd bound dvd
    omega
  constructor
  intro e
  apply noRoot (e.symm y)
  rw [← map_pow,hy,map_pow,map_natCast]

/-- nt.padic.no-order.proof, both field obstructions. -/
theorem obstructions (p : ℕ) [Fact p.Prime] :
    ((∀ _ : LinearOrder ℚ_[p], ¬ IsStrictOrderedRing ℚ_[p]) ∧
    IsEmpty (ℚ_[p] ≃+* ℝ) ∧ ∀ K : Subfield ℝ, IsEmpty (ℚ_[p] ≃+* K)) ∧
    ∀ (q : ℕ) [Fact q.Prime], p ≠ q → IsEmpty (ℚ_[p] ≃+* ℚ_[q]) :=
  ⟨unordered p,fun q _ => distinct p q⟩

end Arche.Lessons.Padic.NoOrder

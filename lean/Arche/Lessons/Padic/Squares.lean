import Mathlib
import Arche.Lessons.Padic.Hensel
open Polynomial PadicInt Filter Topology
namespace Arche.Lessons.Padic.Squares
open Hensel
variable {p : ℕ} [hp : Fact p.Prime]

lemma unitRed (x : ℤ_[p]) : IsUnit x ↔ toZMod x ≠ 0 := by
  rw [PadicInt.isUnit_iff,Ne,red,← norm_lt_one_iff_dvd,not_lt]
  exact ⟨fun h => h.ge,fun h => le_antisymm (norm_le_one _) h⟩

lemma squareLift (u a : ℤ_[p]) (h : ‖a^2-u‖ < ‖2*a‖^2) : IsSquare u := by
  let f : ℤ_[p][X] := X^2-C u
  obtain ⟨b,⟨hb,_⟩,_⟩ := newton f a (by simpa [f,derivative_X_pow,show (1 : ℤ_[p])+1 = 2 by norm_num] using h)
  exact ⟨b,by rw [← sq]; exact (sub_eq_zero.mp (by simpa [f] using hb : b^2-u = 0)).symm⟩

/-- nt.padic.squares.proof (a) -/
theorem odd (h : p ≠ 2) (u : ℤ_[p]) (hu : IsUnit u) : IsSquare u ↔ IsSquare (toZMod u) := by
  constructor
  · rintro ⟨b,rfl⟩; exact ⟨_,map_mul _ b b⟩
  intro hs
  obtain ⟨b,hb⟩ := hs.exists_sq
  let a : ℤ_[p] := b.val
  have ra : toZMod a = b := by simp [a]
  have ha : IsUnit a := (unitRed _).mpr (by
    rw [ra]; intro ez; exact (unitRed _).mp hu (by rw [hb,ez]; simp))
  have two : IsUnit (2 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff,← Nat.cast_ofNat (R := ℤ_[p]) (n := 2),norm_natCast_eq_one_iff]
    apply hp.out.coprime_iff_not_dvd.mpr
    exact fun d => h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp d)
  apply squareLift u a
  rw [PadicInt.isUnit_iff.mp (two.mul ha),one_pow,norm_lt_one_iff_dvd,← residue,map_pow,ra,hb]

/-- nt.padic.squares.proof (b) -/
theorem two (u : ℤ_[2]) (hu : IsUnit u) : IsSquare u ↔ (8 : ℤ_[2]) ∣ u-1 := by
  constructor
  · intro hs
    obtain ⟨b,rfl⟩ := hs.exists_sq
    have rb : toZMod b ≠ 0 := fun h => (unitRed _).mp hu (by rw [map_pow,h]; simp)
    have one : toZMod b = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ rb
    have d : (2 : ℤ_[2]) ∣ b-1 := by simpa using (residue b 1).mp (by simp [one])
    obtain ⟨y,hy⟩ := d
    have even : (2 : ℤ_[2]) ∣ y*(y+1) := by
      have e : toZMod (y*(y+1)) = 0 := by
        rw [map_mul,map_add,map_one]
        exact (by decide : ∀ a : ZMod 2, a*(a+1) = 0) _
      simpa using (red _).mp e
    obtain ⟨z,hz⟩ := even
    refine ⟨z,?_⟩
    rw [sub_eq_iff_eq_add.mp hy]
    linear_combination 4*hz
  intro h
  apply squareLift u 1
  rw [one_pow,mul_one,norm_sub_rev]
  have le := (boundDvd 3 (u-1)).mpr (by norm_num; exact h)
  have np : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
  apply le.trans_lt
  norm_num [np]

def Form (x : ℚ_[p]) (v : ℤ × ℤ_[p]) := IsUnit v.2 ∧ x = (p : ℚ_[p])^v.1 * ↑v.2

lemma decompose (x : ℚ_[p]) (hx : x ≠ 0) : ∃! v, Form x v := by
  have pp : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have nz : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  let y := (p : ℚ_[p])^(-x.valuation)*x
  have hy : ‖y‖ = 1 := by
    rw [show y = (p : ℚ_[p])^(-x.valuation)*x from rfl,norm_mul,norm_zpow,Padic.norm_p,Padic.norm_eq_zpow_neg_valuation hx,
      inv_zpow,inv_mul_cancel₀ (by positivity)]
  let u := y.lift hy.le
  have eq : x = (p : ℚ_[p])^x.valuation * ↑u := by
    change x = _ * ((p : ℚ_[p])^(-x.valuation)*x)
    rw [← mul_assoc,← zpow_add₀ nz,add_neg_cancel,zpow_zero,one_mul]
  refine ⟨(x.valuation,u),⟨PadicInt.isUnit_iff.mpr hy,eq⟩,?_⟩
  rintro ⟨n,b⟩ ⟨hb,h⟩
  change x = (p : ℚ_[p])^n * ↑b at h
  have e := congrArg norm h
  rw [Padic.norm_eq_zpow_neg_valuation hx,norm_mul,norm_zpow,Padic.norm_p,norm_coe,
    PadicInt.isUnit_iff.mp hb,mul_one,inv_zpow,← zpow_neg] at e
  have en : x.valuation = n := neg_injective ((zpow_right_inj₀ (by positivity) pp.ne').mp e)
  subst n
  exact Prod.ext rfl (PadicInt.coe_inj.mp (mul_left_cancel₀ (zpow_ne_zero _ nz) (h.symm.trans eq)))

lemma criterion (x : ℚ_[p]) (hx : x ≠ 0) (v) (hv : Form x v) :
    IsSquare x ↔ Even v.1 ∧ IsSquare v.2 := by
  constructor
  · intro hs
    obtain ⟨y,hy⟩ := hs.exists_sq
    obtain ⟨⟨k,b⟩,hb,_⟩ := decompose y (by intro h; simp [h] at hy; exact hx hy)
    have form : Form x (k+k,b^2) := by
      refine ⟨hb.1.pow 2,?_⟩
      change x = (p : ℚ_[p])^(k+k)*↑(b^2)
      rw [hy,hb.2,mul_pow,PadicInt.coe_pow,zpow_add₀ (by exact_mod_cast hp.out.ne_zero)]
      simp [sq]
    rw [(decompose x hx).unique hv form]
    exact ⟨⟨k,rfl⟩,⟨b,sq b⟩⟩
  rintro ⟨⟨k,hk⟩,hs⟩
  obtain ⟨b,hb⟩ := hs.exists_sq
  refine ⟨(p : ℚ_[p])^k*↑b,?_⟩
  rw [hv.2,hk,hb,PadicInt.coe_pow,zpow_add₀ (by exact_mod_cast hp.out.ne_zero)]
  ring

/-- nt.padic.squares.proof (c) -/
theorem field (x : ℚ_[p]) (hx : x ≠ 0) :
    (∃! v, Form x v) ∧ ∀ v, Form x v → (IsSquare x ↔ Even v.1 ∧ IsSquare v.2) :=
  ⟨decompose x hx,criterion x hx⟩


lemma integralSquare (u : ℤ_[p]) (hu : IsUnit u) : IsSquare (u : ℚ_[p]) ↔ IsSquare u := by
  have nz : (u : ℚ_[p]) ≠ 0 := by simpa using hu.ne_zero
  have c := criterion u nz (0,u) ⟨hu,by simp⟩
  simpa using c

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- x.nt.padic.minus-one.solution, first three digits in base five. -/
theorem digits :
    (∃! i : ℤ_[5], i^2 = -1 ∧ toZMod i = 2) ∧
    ∀ i : ℤ_[5], i^2 = -1 → toZMod i = 2 →
      toZModPow 2 i = 2+1*5 ∧ toZModPow 3 i = 2+1*5+2*25 := by
  let f : ℤ_[5][X] := X^2+1
  have hf : toZMod (f.eval 2) = 0 := by
    simp [f,map_ofNat]; decide
  have hd : toZMod (f.derivative.eval 2) ≠ 0 := by
    simp [f,map_ofNat]; decide
  obtain ⟨classes,root⟩ := simple f 2 hf hd
  refine ⟨by simpa [f,map_ofNat,eq_neg_iff_add_eq_zero] using root,?_⟩
  intro i hi ri
  have good (n) : Good f 2 n i := ⟨by simpa [map_ofNat] using ri,by simp [f,hi]⟩
  have test (n) (x : ℤ_[5]) (h : toZMod x = 2)
      (hx : toZModPow (n+1) (f.eval x) = 0) : toZModPow (n+1) i = toZModPow (n+1) x := by
    rw [← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton] at hx
    exact (classes n).unique ⟨i,good n,rfl⟩ ⟨x,⟨by simpa [map_ofNat] using h,hx⟩,rfl⟩
  have d1 : ∀ t : ZMod 5, 1+4*t = 0 ↔ t = 1 := by decide
  have d2 : ∀ t : ZMod 5, 2+14*t = 0 ↔ t = 2 := by decide
  have first : ∀ t : ZMod 5, (2+↑t.val*5 : ZMod (5^2))^2+1 = 0 ↔ 1+4*t = 0 := by decide
  have second : ∀ t : ZMod 5, (7+↑t.val*25 : ZMod (5^3))^2+1 = 0 ↔ 2+14*t = 0 := by decide
  have h1 := (first 1).mpr ((d1 1).mpr rfl)
  have h2 := (second 2).mpr ((d2 2).mpr rfl)
  constructor
  · rw [test 1 (2+1*5) (by simp [map_ofNat]; decide) (by
      simp only [f,eval_add,eval_pow,eval_X,eval_one,map_add,map_pow,map_one,map_mul,map_ofNat]
      exact h1)]
    simp [map_ofNat]
  rw [test 2 (7+2*25) (by simp [map_ofNat]; decide) (by
    simp only [f,eval_add,eval_pow,eval_X,eval_one,map_add,map_pow,map_one,map_mul,map_ofNat]
    exact h2)]
  simp [map_ofNat]
  decide

/-- x.nt.padic.minus-one.solution, classification of the primes. -/
theorem minusOne (p : ℕ) [hp : Fact p.Prime] :
    IsSquare (-1 : ℚ_[p]) ↔ p % 4 = 1 := by
  have h := integralSquare (-1 : ℤ_[p]) (by simp)
  rw [PadicInt.coe_neg,PadicInt.coe_one] at h
  rw [h]
  rcases hp.out.eq_two_or_odd with rfl | ho
  · rw [two _ (by simp)]
    have bad : ¬ (8 : ℤ_[2]) ∣ -1-1 := by
      intro hd
      have hh := (map_dvd (toZModPow 3) hd)
      rw [map_ofNat,map_sub,map_neg,map_one] at hh
      rw [show (8 : ZMod (2^3)) = 0 by decide,zero_dvd_iff] at hh
      exact (by decide : (-1 : ZMod (2^3))-1 ≠ 0) hh
    simp [bad]
  rw [odd (by omega) _ (by simp),map_neg,map_one,FiniteField.isSquare_neg_one_iff,ZMod.card]
  omega

/-- nt.padic.squares.proof, all three criteria and uniqueness of the decomposition. -/
theorem squares (p : ℕ) [Fact p.Prime] :
    (p ≠ 2 → ∀ u : ℤ_[p], IsUnit u → (IsSquare u ↔ IsSquare (toZMod u))) ∧
    (∀ u : ℤ_[2], IsUnit u → (IsSquare u ↔ (8 : ℤ_[2]) ∣ u-1)) ∧
    ∀ x : ℚ_[p], x ≠ 0 → (∃! v, Form x v) ∧
      ∀ v, Form x v → (IsSquare x ↔ Even v.1 ∧ IsSquare v.2) :=
  ⟨odd,two,field⟩

/-- x.nt.padic.minus-one.solution, the specified root and the general criterion. -/
theorem solution :
    ((∃! i : ℤ_[5], i^2 = -1 ∧ toZMod i = 2) ∧
    ∀ i : ℤ_[5], i^2 = -1 → toZMod i = 2 →
      toZModPow 2 i = 2+1*5 ∧ toZModPow 3 i = 2+1*5+2*25) ∧
    ∀ (p : ℕ) [Fact p.Prime], IsSquare (-1 : ℚ_[p]) ↔ p % 4 = 1 :=
  ⟨digits,minusOne⟩

end Arche.Lessons.Padic.Squares

import Mathlib

noncomputable section
open Finset
namespace Arche.Lessons.Astra.ClaimsReciprocity1.Coin
set_option autoImplicit false

variable {n : ℕ}

def sign (a : (ZMod n)ˣ) : ZMod n := jacobiSym (a : ZMod n).val n

abbrev passes (a : (ZMod n)ˣ) : Prop := (a : ZMod n)^((n-1)/2) = sign a

private theorem sign_eq [NeZero n] (a : (ZMod n)ˣ) (z : ℤ)
    (e : (a : ZMod n) = (z : ZMod n)) : sign a = (jacobiSym z n : ZMod n) := by
  unfold sign
  congr 1
  apply jacobiSym.mod_left'
  rw [← ZMod.intCast_eq_intCast_iff', Int.cast_natCast, ZMod.natCast_zmod_val, e]

/-- Multiplication by one witness injects the passing units into the failing units. -/
theorem half [NeZero n] (b : (ZMod n)ˣ) (hb : ¬ passes b) :
    Fintype.card (ZMod n)ˣ ≤ 2 * (univ.filter fun a : (ZMod n)ˣ => ¬ passes a).card := by
  classical
  have mul (a : (ZMod n)ˣ) : sign (a*b) = sign a * sign b := by
    rw [sign_eq (a*b) ((a : ZMod n).val * (b : ZMod n).val : ℤ) (by simp),
      jacobiSym.mul_left, Int.cast_mul]
    rfl
  have flip (a : (ZMod n)ˣ) (ha : passes a) : ¬ passes (a*b) := by
    intro h
    apply hb
    unfold passes at *
    rw [Units.val_mul,mul_pow,mul,← ha] at h
    exact (a.isUnit.pow _).mul_left_cancel h
  have le : (univ.filter (@passes n)).card ≤
      (univ.filter fun a : (ZMod n)ˣ => ¬ passes a).card :=
    card_le_card_of_injOn (fun a => a*b)
      (fun a ha => mem_filter.mpr ⟨mem_univ _,flip a (mem_filter.mp ha).2⟩)
      (fun _ _ _ _ eq => mul_right_cancel eq)
  have eq := card_filter_add_card_filter_not (s := univ) (@passes n)
  rw [card_univ] at eq
  omega

-- If p also divides m, then m² vanishes modulo n. Squaring a passing
-- equality for 1+m would force p to divide n−1.
private theorem repeated {p m : ℕ} (e : n = p*m) (hp : p.Prime) (hm : 0 < m)
    (d : p ∣ m) (odd : Odd n) : ∃ a : (ZMod n)ˣ, ¬ passes a := by
  have hn : 0 < n := by rw [e]; exact Nat.mul_pos hp.pos hm
  let t : ZMod n := m
  have sq0 : t^2 = 0 := by
    unfold t
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,e,sq]
    exact mul_dvd_mul_right d _
  let a : (ZMod n)ˣ := ⟨1+t,1-t,by linear_combination -sq0,by linear_combination -sq0⟩
  have step (k : ℕ) : (a : ZMod n)^k = 1 + k*t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      change (1+(k:ZMod n)*t)*(1+t) = _
      linear_combination (k:ZMod n)*sq0
  refine ⟨a, fun ha => ?_⟩
  have sq1 : (sign a)^2 = 1 := by
    unfold sign
    rw [← Int.cast_pow,jacobiSym.sq_one,Int.cast_one]
    rw [Int.gcd_natCast_natCast]
    exact ZMod.val_coe_unit_coprime a
  unfold passes at ha
  have eq : (n-1)/2*2 = n-1 := by obtain ⟨k,hk⟩ := odd; omega
  rw [← ha,← pow_mul,eq,step] at sq1
  have dz : (((n-1)*m : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_mul]
    exact add_eq_left.mp sq1
  rw [ZMod.natCast_eq_zero_iff,e] at dz
  have dv := Nat.dvd_of_mul_dvd_mul_right hm dz
  have both := Nat.dvd_sub (dvd_mul_right p m) dv
  rw [← e,show n-(n-1)=1 by omega] at both
  exact hp.not_dvd_one both

-- A nonsquare modulo p and 1 modulo m have Jacobi product −1,
-- whereas the tested power reduces to 1 modulo m.
private theorem simple [NeZero n] {p m : ℕ} (e : n = p*m) (hp : p.Prime)
    (hp2 : p ≠ 2) (hm : 2 < m) (cop : p.Coprime m) :
    ∃ a : (ZMod n)ˣ, ¬ passes a := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,hb⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ringChar.eq (ZMod p) p])
  obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder cop b.val 1
  have kp : (k : ZMod p) = b := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk
  have km : (k : ZMod m) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk'
  have jp : jacobiSym k p = -1 := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one, Int.cast_natCast, kp]
    exact hb
  have jm : jacobiSym k m = 1 := by
    refine (jacobiSym.mod_left' (a₂ := 1) ?_).trans (jacobiSym.one_left m)
    rw [← ZMod.intCast_eq_intCast_iff',Int.cast_natCast,Int.cast_one,km]
  have j : jacobiSym k n = -1 := by
    rw [e,jacobiSym.mul_right' _ hp.ne_zero (by omega : m ≠ 0),jp,jm,mul_one]
  have u : k.Coprime n := by
    have := not_imp_not.mpr (jacobiSym.eq_zero_iff_not_coprime (a := (k:ℤ)) (b := n)).mpr
      (show jacobiSym k n ≠ 0 by omega)
    rw [Int.gcd_natCast_natCast,not_not] at this
    exact this
  let a := ZMod.unitOfCoprime k u
  refine ⟨a, fun ha => ?_⟩
  unfold passes at ha
  rw [sign_eq a k (by simp [a]),j, Int.cast_neg,Int.cast_one] at ha
  change (k : ZMod n)^((n-1)/2) = -1 at ha
  have d : m ∣ n := e.symm ▸ dvd_mul_left m p
  have h := congrArg (ZMod.castHom d (ZMod m)) ha
  rw [map_pow,map_natCast,km,one_pow,map_neg,map_one] at h
  have z : ((2:ℕ) : ZMod m) = 0 := by
    rw [Nat.cast_ofNat,show (2 : ZMod m) = 1+1 by norm_num]
    exact eq_neg_iff_add_eq_zero.mp h
  exact hm.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 m).mp z))

theorem witness (hn : 1 < n) (odd : Odd n) (comp : ¬ n.Prime) :
    ∃ a : (ZMod n)ˣ, ¬ passes a := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  obtain ⟨m,e⟩ := dvd
  have m1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at e
    exact comp (e.symm ▸ hp)
  have parity := Nat.odd_mul.mp (e ▸ odd : Odd (p*m))
  obtain ⟨r,hr⟩ := parity.1
  obtain ⟨s,hs⟩ := parity.2
  by_cases d : p ∣ m
  · exact repeated e hp (by omega) d odd
  exact simple e hp (by omega) (by omega) (hp.coprime_iff_not_dvd.mpr d)

theorem certificate (n : ℕ) [NeZero n] (hn : 1 < n) (odd : Odd n) (comp : ¬ n.Prime) :
    (∃ a : (ZMod n)ˣ, ¬ passes a) ∧
    Fintype.card (ZMod n)ˣ ≤ 2 * (univ.filter fun a : (ZMod n)ˣ =>
      (a : ZMod n)^((n-1)/2) ≠ (jacobiSym (a : ZMod n).val n : ZMod n)).card := by
  obtain ⟨a,h⟩ := witness hn odd comp
  exact ⟨⟨a,h⟩,half a h⟩

end Arche.Lessons.Astra.ClaimsReciprocity1.Coin

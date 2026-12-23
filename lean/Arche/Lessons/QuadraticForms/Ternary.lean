import Mathlib
import Arche.Lessons.QuadraticForms.Product

/-! nt.quadratic.ternary.proof: Legendre's theorem on conics with rational points. -/

namespace Arche.Lessons.QuadraticForms.Ternary
open Shared PadicInt Padic.Squares OddPrimes

/-- Step 1. If the symbol is one at all places except one, then it is one there too. -/
theorem lastPlace {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (w : Place) (h : ∀ v, v ≠ w → symbol v a b = 1) (v : Place) :
    symbol v a b = 1 := by
  by_cases e : v = w
  · subst e
    rw [← finprod_eq_single (fun v => symbol v a b) v h]
    exact (Product.good a b ha hb).2
  · exact h v e

/-- Step 1. A rational solution is a solution in each `ℚ_v`. -/
lemma everywhere {a b : ℚ} (h : Solvable a b) (v : Place) : symbol v a b = 1 := by
  obtain ⟨x,y,z,ne,e⟩ := h
  refine hilb_one.mpr ⟨x,y,z,?_,by exact_mod_cast congrArg (Rat.cast : ℚ → v.Completion) e⟩
  simpa using ne

/-- Integers without square factors represent all classes. -/
lemma squarefreePart {n : ℤ} (hn : n ≠ 0) : ∃ d c : ℤ, Squarefree d ∧ c ≠ 0 ∧ n = d*c^2 := by
  obtain ⟨c,d,e,sf⟩ := exists_sq_mul_squarefree n.natAbs
  have hc : (c : ℤ) ≠ 0 := by
    rintro h
    rw [Int.natCast_eq_zero.mp h] at e
    exact hn (Int.natAbs_eq_zero.mp (by simpa using e.symm))
  rcases Int.natAbs_eq n with h | h
  · exact ⟨d,c,Int.squarefree_natCast.mpr sf,hc,by rw [h,← e]; push_cast; ring⟩
  · exact ⟨-d,c,fun x hx => Int.squarefree_natCast.mpr sf x (dvd_neg.mp hx),hc,by rw [h,← e]; push_cast; ring⟩

lemma rationalPart {a : ℚ} (ha : a ≠ 0) : ∃ (d : ℤ) (c : ℚ), Squarefree d ∧ c ≠ 0 ∧ a = d*c^2 := by
  have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  obtain ⟨d,c,sf,hc,e⟩ := squarefreePart (mul_ne_zero (Rat.num_ne_zero.mpr ha) (Int.natCast_ne_zero.mpr a.den_ne_zero))
  refine ⟨d,c/a.den,sf,div_ne_zero (by exact_mod_cast hc) hd,?_⟩
  have e' : (a.num : ℚ)*a.den = d*c^2 := by exact_mod_cast e
  have r := Rat.num_div_den a
  field_simp at r ⊢
  linear_combination e'-(a.den : ℚ)*r

/-- Step 3. If `p` divides `b`, then `a` is a square modulo `p`. -/
lemma squareMod {a b : ℤ} (sf : Squarefree b) (p : Nat.Primes) (hp : ((p : ℕ) : ℤ) ∣ b)
    (h : symbol (.prime p) a b = 1) : ∃ z : ℤ, ((p : ℕ) : ℤ) ∣ z^2-a := by
  by_cases pa : ((p : ℕ) : ℤ) ∣ a
  · exact ⟨0,by simpa using pa⟩
  obtain ⟨c,rfl⟩ := hp
  have pr : Prime ((p : ℕ) : ℤ_[p]) := PadicInt.prime_p
  have hc : IsUnit (c : ℤ_[p]) := by
    rw [unitRed,map_intCast,Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨d,rfl⟩
    exact (Nat.prime_iff_prime_int.mp p.2).not_isUnit (sf _ ⟨d,by ring⟩)
  rw [symbol_prime,Rat.cast_intCast,Rat.cast_intCast,hilb_one] at h
  obtain ⟨x,y,z,un,e⟩ := primitive h
  have e' : z^2 = a*x^2+((p : ℕ) : ℤ_[p])*c*y^2 := by
    apply PadicInt.coe_inj.mp; push_cast at e ⊢; exact e
  have hx : IsUnit x := by
    by_contra n
    obtain ⟨x',rfl⟩ := notUnit.mp n
    obtain ⟨z',rfl⟩ : ((p : ℕ) : ℤ_[p]) ∣ z :=
      pr.dvd_of_dvd_pow (n := 2) ⟨a*(p : ℕ)*x'^2+c*y^2,by rw [e']; ring⟩
    have dy : ((p : ℕ) : ℤ_[p]) ∣ y := by
      apply pr.dvd_of_dvd_pow (n := 2)
      refine (hc.dvd_mul_left).mp ⟨z'^2-a*x'^2,mul_left_cancel₀ pr.ne_zero ?_⟩
      linear_combination -e'
    exact un.elim n (·.elim (notUnit.mpr dy) (notUnit.mpr (dvd_mul_right _ _)))
  have rx := (unitRed x).mp hx
  have m := congrArg toZMod e'
  simp only [map_add,map_mul,map_pow,map_natCast,map_intCast,CharP.cast_eq_zero,zero_mul,add_zero] at m
  obtain ⟨t,ht⟩ := ZMod.intCast_surjective (toZMod z/toZMod x)
  refine ⟨t,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast; rw [ht]; field_simp; linear_combination m

/-- Step 3. The Chinese remainder theorem joins the square roots modulo the prime factors. -/
lemma squareModAll (a : ℤ) (n : ℕ) (sf : Squarefree n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → ∃ z : ℤ, (p : ℤ) ∣ z^2-a) : ∃ t : ℤ, (n : ℤ) ∣ t^2-a := by
  induction n using induction_on_primes with
  | zero => simp at sf
  | one => exact ⟨0,by simp⟩
  | prime_mul p m hp ih =>
    obtain ⟨cop,-,sm⟩ := (Nat.squarefree_mul_iff).mp sf
    obtain ⟨s,l,hl⟩ := ih sm fun q hq d => h q hq (d.mul_left p)
    obtain ⟨z,k,hk⟩ := h p hp (dvd_mul_right _ _)
    obtain ⟨u,v,e⟩ := Nat.isCoprime_iff_coprime.mpr cop
    refine ⟨z*(v*m)+s*(u*p),?_⟩
    rw [Nat.cast_mul]
    apply (Nat.isCoprime_iff_coprime.mpr cop).mul_dvd
    · have d : z*(v*m)+s*(u*p) = z+p*(u*(s-z)) := by linear_combination z*e
      rw [d]; exact ⟨k+2*z*u*(s-z)+p*(u*(s-z))^2,by linear_combination hk⟩
    · have d : z*(v*m)+s*(u*p) = s+m*(v*(z-s)) := by linear_combination s*e
      rw [d]; exact ⟨l+2*s*v*(z-s)+m*(v*(z-s))^2,by linear_combination hl⟩

/-- Step 3. If `t² = a+bb'`, then `bb'` is a norm, and `b` may be replaced by `b'` over every field. -/
lemma replace {K : Type*} [Field K] {a b c t : K} (hb : b ≠ 0) (hc : c ≠ 0) (e : t^2 = a+b*c) :
    hilb a b = hilb a c := by
  have n : hilb (b*c) a = 1 := hilb_one.mpr ⟨1,1,t,by simp,by linear_combination e⟩
  rw [swap a c,← mulLeft c (mul_ne_zero hb hc) n,show c*(b*c) = b*c^2 by ring,sqLeft _ _ hc,swap]

lemma smaller {a b c t : ℤ} (le : |a| ≤ |b|) (hb : 2 ≤ |b|) (ht : 2*|t| ≤ |b|) (e : t^2 = a+b*c) : |c| < |b| := by
  have h : |b| * |c| ≤ |t|^2+|a| := by
    rw [← abs_mul,sq_abs,show b*c = t^2-a by linear_combination -e]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg t)])
  by_contra n
  push Not at n
  nlinarith [mul_le_mul_of_nonneg_left n (abs_nonneg b),abs_nonneg t,mul_le_mul ht ht (by positivity) (abs_nonneg b)]

/-- Step 3. A square root modulo `b` of absolute value at most `|b|/2`. -/
lemma smallRoot {a b : ℤ} (hb : b ≠ 0) (h : ∃ t : ℤ, (b.natAbs : ℤ) ∣ t^2-a) :
    ∃ t c : ℤ, 2*|t| ≤ |b| ∧ t^2 = a+b*c := by
  obtain ⟨t,ht⟩ := h
  have pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  let s := t.bmod b.natAbs
  have d : (b.natAbs : ℤ) ∣ t-s := Int.dvd_self_sub_bmod
  have ds : b ∣ s^2-a := Int.natAbs_dvd.mp (by
    have := (ht.sub (d.mul_right (t+s))); convert this using 1; ring)
  obtain ⟨c,hc⟩ := ds
  refine ⟨s,c,?_,by linear_combination hc⟩
  have l : -((b.natAbs/2 : ℕ) : ℤ) ≤ s := by exact_mod_cast Int.le_bmod (x := t) pos
  have u : s < ((b.natAbs : ℤ)+1)/2 := Int.bmod_lt pos
  rw [Int.abs_eq_natAbs b]
  have := abs_le.mpr (⟨by omega,by omega⟩ : -((b.natAbs : ℤ)/2) ≤ s ∧ s ≤ (b.natAbs : ℤ)/2)
  omega

lemma symbolReplace (v : Place) {a b c t : ℤ} (hb : b ≠ 0) (hc : c ≠ 0) (e : t^2 = a+b*c) :
    symbol v a b = symbol v a c := by
  unfold symbol
  have n {x : ℤ} (h : x ≠ 0) : ((x : ℚ) : v.Completion) ≠ 0 := by simpa using h
  exact replace (t := ((t : ℚ) : v.Completion)) (n hb) (n hc) (by exact_mod_cast congrArg (Int.cast : ℤ → v.Completion) e)

/-- Steps 2 and 3: the descent on `|a|+|b|`. -/
theorem descent (n : ℕ) : ∀ a b : ℤ, Squarefree a → Squarefree b → a.natAbs+b.natAbs ≤ n →
    (∀ v, symbol v a b = 1) → Solvable (a : ℚ) b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have main (a b : ℤ) (sa : Squarefree a) (sb : Squarefree b) (hn : a.natAbs+b.natAbs ≤ n)
        (h : ∀ v, symbol v a b = 1) (le : |a| ≤ |b|) : Solvable (a : ℚ) b := by
      have a0 := sa.ne_zero
      have b0 := sb.ne_zero
      by_cases hb : |b| < 2
      · -- Step 2
        have b1 : b = 1 ∨ b = -1 := by have := abs_lt.mp hb; omega
        have a1 : a = 1 ∨ a = -1 := by have := abs_lt.mp (le.trans_lt hb); omega
        rcases a1 with rfl | rfl
        · exact ⟨1,0,1,by simp,by simp⟩
        rcases b1 with rfl | rfl
        · exact ⟨0,1,1,by simp,by simp⟩
        exfalso
        have i : symbol .infinite ((-1 : ℤ) : ℚ) ((-1 : ℤ) : ℚ) = -1 :=
          (real (((-1 : ℤ) : ℚ) : ℝ) (((-1 : ℤ) : ℚ) : ℝ)).mpr (by norm_num)
        exact absurd ((h _).symm.trans i) (by decide)
      -- Step 3
      push Not at hb
      obtain ⟨t,c,ht,e⟩ := smallRoot b0 (squareModAll a b.natAbs (Int.squarefree_natAbs.mpr sb) fun p hp d =>
        squareMod sb ⟨p,hp⟩ (Int.natCast_dvd.mpr d) (h _))
      by_cases c0 : c = 0
      · exact ⟨1,0,t,by simp,by rw [c0] at e; have : (t : ℚ)^2 = a := by exact_mod_cast e.trans (by ring)
                                rw [this]; ring⟩
      have lt := smaller le hb ht e
      obtain ⟨d,s,sd,hs,hd⟩ := squarefreePart c0
      have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs
      have cq : (c : ℚ) = d*(s : ℚ)^2 := by exact_mod_cast hd
      have small : |d| ≤ |c| := by
        rw [hd,abs_mul,abs_of_nonneg (sq_nonneg s)]
        nlinarith [abs_nonneg d,(by have := pow_pos (abs_pos.mpr hs) 2; rw [sq_abs] at this; omega : 1 ≤ s^2)]
      have sol : Solvable (a : ℚ) d := by
        refine ih (a.natAbs+d.natAbs) (by rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs] at small lt; omega) a d sa sd le_rfl fun v => ?_
        rw [← h v,symbolReplace v b0 c0 e,cq]
        unfold symbol
        rw [Rat.cast_mul,Rat.cast_pow]
        exact (sqRight _ _ (Rat.cast_ne_zero.mpr hs')).symm
      apply hilb_one.mp
      rw [replace (t := (t : ℚ)) (by exact_mod_cast b0) (by exact_mod_cast c0 : (c : ℚ) ≠ 0) (by exact_mod_cast e),cq,
        sqRight _ _ hs']
      exact hilb_one.mpr sol
    intro a b sa sb hn h
    rcases le_total |a| |b| with le | le
    · exact main a b sa sb hn h le
    · apply hilb_one.mp
      rw [swap]
      exact hilb_one.mpr (main b a sb sa (by omega) (fun v => by rw [Product.symbolSwap]; exact h v) le)

/-- If all symbols are one, there is a rational solution. -/
theorem solution {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (h : ∀ v, symbol v a b = 1) : Solvable a b := by
  obtain ⟨d,c,sd,hc,rfl⟩ := rationalPart ha
  obtain ⟨e,s,se,hs,rfl⟩ := rationalPart hb
  apply hilb_one.mp
  rw [sqLeft _ _ hc,sqRight _ _ hs]
  refine hilb_one.mpr (descent _ d e sd se le_rfl fun v => ?_)
  have k := h v
  unfold symbol at k ⊢
  rwa [Rat.cast_mul,Rat.cast_pow,Rat.cast_mul (e : ℚ),Rat.cast_pow,sqLeft _ _ (Rat.cast_ne_zero.mpr hc),
    sqRight _ _ (Rat.cast_ne_zero.mpr hs)] at k

/-- nt.quadratic.ternary.proof: a rational solution exists exactly if all symbols are one, and it is enough to
know this for all places except one. -/
theorem ternary (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((∃ x y z : ℚ, (x,y,z) ≠ (0,0,0) ∧ z^2 = a*x^2+b*y^2) ↔ ∀ v, symbol v a b = 1) ∧
    ∀ w, (∀ v, v ≠ w → symbol v a b = 1) → ∃ x y z : ℚ, (x,y,z) ≠ (0,0,0) ∧ z^2 = a*x^2+b*y^2 :=
  ⟨⟨everywhere,solution ha hb⟩,fun w h => solution ha hb (lastPlace ha hb w h)⟩

end Arche.Lessons.QuadraticForms.Ternary

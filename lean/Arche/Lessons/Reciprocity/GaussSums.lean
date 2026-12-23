import Mathlib

namespace Arche.Lessons.Reciprocity.GaussSums
open Finset Polynomial
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] {K : Type*} [Field K]
local notation "χ" => quadraticChar (ZMod p)

-- Legendre symbols on classes, with the exponent reduced in the prime field.
noncomputable def g (z : K) (a : ZMod p) : K :=
  ∑ t : ZMod p, (χ t : K) * z^(a*t).val

lemma geometric {z : K} (hz : z^p = 1) (hne : z ≠ 1) (c : ZMod p) :
    ∑ s ∈ univ.erase (0 : ZMod p), z^(s*c).val =
      (if c = 0 then (p : K) else 0) - 1 := by
  rw [sum_erase_eq_sub (mem_univ (0 : ZMod p))]
  by_cases hc : c = 0
  · simp [hc, ZMod.card]
  have hw : z^c.val ≠ 1 := by
    intro e
    have H := congrArg (fun w : K => w^(c⁻¹).val) e
    simp only [← pow_mul, pow_eq_pow_mod (c.val * (c⁻¹).val) hz,
      ← ZMod.val_mul, mul_inv_cancel₀ hc, ZMod.val_one, pow_one, one_pow] at H
    exact hne H
  have H : ∑ s : ZMod p, z^(s*c).val = ∑ n ∈ range p, (z^c.val)^n := by
    refine sum_bij' (fun s _ => s.val) (fun n _ => n) (fun s _ => mem_range.mpr s.val_lt)
      (fun _ _ => mem_univ _) (fun s _ => ZMod.natCast_zmod_val s)
      (fun n hn => by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)]) ?_
    intro s _
    rw [ZMod.val_mul, ← pow_eq_pow_mod _ hz, ← pow_mul, mul_comm]
  rw [H, geom_sum_eq hw, ← pow_mul, mul_comm c.val, pow_mul, hz]
  simp [hc]

lemma balance (h : p ≠ 2) : ∑ t : ZMod p, (χ t : K) = 0 := by
  rw [← Int.cast_sum, quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact h),
    Int.cast_zero]

lemma shift (h : p ≠ 2) (z : K) (a : ℤ) :
    g z (a : ZMod p) = (legendreSym p a : K)*g z (1 : ZMod p) := by
  unfold g legendreSym
  by_cases ha : (a : ZMod p) = 0
  · simp only [ha, zero_mul, ZMod.val_zero, pow_zero, mul_one, balance h, MulChar.map_zero, Int.cast_zero]
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ (a : ZMod p) ha) _ _ fun t => ?_
  simp only [Equiv.mulLeft₀_apply, one_mul, map_mul, Int.cast_mul, ← mul_assoc,
    ← sq, ← Int.cast_pow, quadraticChar_sq_one ha, Int.cast_one, one_mul]

lemma expand {z : K} (hz : z^p = 1) :
    g z (1 : ZMod p)^2 =
    ∑ u : ZMod p, (χ u : K) * ∑ s ∈ univ.erase (0 : ZMod p), z^(s*(1+u)).val := by
  unfold g
  simp only [one_mul, sq]
  conv_lhs =>
    lhs
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p))]
  simp only [MulChar.map_zero, Int.cast_zero, zero_mul, zero_add]
  rw [sum_mul]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hn := (mem_erase.mp hs).1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ s hn) _ _ fun u => ?_
  simp only [Equiv.mulLeft₀_apply, map_mul, Int.cast_mul]
  rw [mul_add, mul_one, ZMod.val_add, ← pow_eq_pow_mod _ hz, pow_add]
  have e : (χ s : K)^2 = 1 := by rw [← Int.cast_pow, quadraticChar_sq_one hn, Int.cast_one]
  linear_combination -(χ u : K)*z^s.val*z^(s*u).val * e

lemma minus (h : p ≠ 2) : legendreSym p (-1) = (-1)^((p-1)/2) := by
  have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two h)
  rw [legendreSym.at_neg_one h, ZMod.χ₄_eq_neg_one_pow ho, show (p-1)/2 = p/2 by omega]

/-- nt.reciprocity.gauss-sum-square.proof. Both the integral twist and the square in any field. -/
theorem gaussSquare (h : p ≠ 2) {z : K} (hz : z^p = 1) (hne : z ≠ 1) :
    (∀ a : ℤ, g z (a : ZMod p) = (legendreSym p a : K)*g z (1 : ZMod p)) ∧
    g z (1 : ZMod p)^2 = (-1 : K)^((p-1)/2)*p := by
  refine ⟨shift h z, ?_⟩
  rw [expand hz]
  simp_rw [geometric hz hne, add_eq_zero_iff_neg_eq, eq_comm (a := (-1 : ZMod p)),
    mul_sub, mul_one, mul_ite, mul_zero]
  rw [sum_sub_distrib, balance h, sub_zero, sum_ite_eq']
  have e : χ (-1) = (-1)^((p-1)/2) := by simpa [legendreSym] using minus h
  simp [e]

lemma root [IsAlgClosed K] (hn : (p : K) ≠ 0) : ∃ z : K, z^p = 1 ∧ z ≠ 1 := by
  classical
  let P : K[X] := X^p-C 1
  have hd : P.natDegree = p := natDegree_X_pow_sub_C 1
  have sep : P.Separable := separable_X_pow_sub_C 1 hn one_ne_zero
  have hc : P.roots.toFinset.card = p := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots sep),
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hd]
  obtain ⟨z,hz,he⟩ := exists_mem_ne (hc.symm ▸ hp.out.one_lt : 1 < P.roots.toFinset.card) 1
  refine ⟨z,?_,he⟩
  have := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz)
  simpa [P, IsRoot, sub_eq_zero] using this

lemma primeCast (hne : p ≠ q) : (p : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_prime hp.out]
  exact not_or.mpr ⟨hq.out.ne_one, Ne.symm hne⟩

lemma compareSigns (h : q ≠ 2) {a b : ℤ} (ha : a^2 = 1) (hb : b^2 = 1)
    (e : (a : ZMod q) = b) : a = b := by
  have : Fact (2 < q) := ⟨by have := hq.out.two_le; omega⟩
  rcases sq_eq_one_iff.mp ha with rfl|rfl <;> rcases sq_eq_one_iff.mp hb with rfl|rfl <;>
    norm_num [ZMod.neg_one_ne_one, Ne.symm ZMod.neg_one_ne_one] at *

/-- nt.reciprocity.reciprocity.proof-gauss-sums. Compare Frobenius with Euler's criterion for p*. -/
theorem reciprocity (h : p ≠ 2) (k : q ≠ 2) (hne : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1)^(((p-1)/2)*((q-1)/2)) := by
  let K := AlgebraicClosure (ZMod q)
  let f := ZMod.castHom (dvd_refl q) K
  have pn := primeCast hne
  have qn := primeCast hne.symm
  have pk : (p : K) ≠ 0 := by simpa only [map_natCast] using (map_ne_zero_iff f f.injective).mpr pn
  obtain ⟨z,hz,he⟩ := root pk
  let G := g z (1 : ZMod p)
  let d : ℤ := (-1)^((p-1)/2)*p
  obtain ⟨tw,sqG⟩ := gaussSquare h hz he
  have frob : G^q = (legendreSym p q : K)*G := by
    rw [← tw]
    unfold G g
    rw [sum_pow_char]
    refine sum_congr rfl fun t _ => ?_
    have fixed (a : ℤ) : (a : K)^q = a := by
      simpa only [map_pow, map_intCast] using congrArg f (ZMod.pow_card (a : ZMod q))
    simp only [mul_pow, fixed, one_mul, Int.cast_natCast, ZMod.val_mul,
      ZMod.val_natCast, Nat.mod_mul_mod, ← pow_eq_pow_mod _ hz, ← pow_mul, mul_comm t.val]
  have gs : G^2 = (d : K) := by simpa [G,d] using sqG
  have dn : (d : ZMod q) ≠ 0 := by simp [d,pn]
  have gn : G ≠ 0 := by intro e; simp [e,d,pk] at gs
  have odd := Nat.odd_iff.mp (hq.out.odd_of_ne_two k)
  have euler : G^(q-1) = (legendreSym q d : K) := by
    rw [show q-1 = 2*(q/2) by omega, pow_mul, gs]
    simpa only [map_intCast,map_pow] using congrArg f (legendreSym.eq_pow q d).symm
  have agree : legendreSym p q = legendreSym q d := by
    apply compareSigns k (legendreSym.sq_one p (a := q) (by simpa)) (legendreSym.sq_one q dn)
    apply f.injective
    rw [map_intCast,map_intCast,← euler]
    apply mul_right_cancel₀ gn
    rw [← frob, ← pow_succ, Nat.sub_add_cancel hq.out.pos]
  have sign : legendreSym q d = (-1)^(((p-1)/2)*((q-1)/2))*legendreSym q p := by
    have power (n : ℕ) : legendreSym q ((-1)^n) = (legendreSym q (-1))^n := by
      simp [legendreSym, map_pow]
    unfold d
    rw [legendreSym.mul, power, minus k, ← pow_mul, Nat.mul_comm]
  rw [agree,sign, mul_left_comm, ← sq, legendreSym.sq_one q (a := p) (by simpa),mul_one]

-- Spell out what the product says about the two square tests.
/-- nt.reciprocity.reciprocity.proof-gauss-sums. The two residue-class cases of the law. -/
theorem squareCases (h : p ≠ 2) (k : q ≠ 2) (hne : p ≠ q) :
    ((p%4 = 1 ∨ q%4 = 1) → (IsSquare (p : ZMod q) ↔ IsSquare (q : ZMod p))) ∧
    ((p%4 = 3 ∧ q%4 = 3) → (IsSquare (p : ZMod q) ↔ ¬ IsSquare (q : ZMod p))) := by
  have pn := primeCast hne
  have qn := primeCast hne.symm
  have a : ((p : ℤ) : ZMod q) ≠ 0 := by simpa
  have b : ((q : ℤ) : ZMod p) ≠ 0 := by simpa
  have ea := legendreSym.eq_one_iff q a
  have eb := legendreSym.eq_one_iff p b
  rw [Int.cast_natCast] at ea eb
  rw [← ea,← eb]
  have prod := reciprocity h k hne
  rw [pow_mul,neg_one_pow_eq_pow_mod_two ((p-1)/2)] at prod
  constructor
  · intro e
    have pos : legendreSym q p * legendreSym p q = 1 := by
      rcases e with e|e
      · simpa only [show (p-1)/2%2 = 0 by omega,pow_zero,one_pow] using prod
      · rw [prod,← pow_mul,Nat.mul_comm,pow_mul,neg_one_pow_eq_pow_mod_two ((q-1)/2),
          show (q-1)/2%2 = 0 by omega,pow_zero,one_pow]
    constructor <;> intro he <;> simpa [he] using pos
  · rintro ⟨ep,eq⟩
    rw [show (p-1)/2%2 = 1 by omega,pow_one,neg_one_pow_eq_pow_mod_two,
      show (q-1)/2%2 = 1 by omega,pow_one] at prod
    rcases legendreSym.eq_one_or_neg_one q a with e|e <;>
      rcases legendreSym.eq_one_or_neg_one p b with f|f <;> norm_num [e,f] at prod <;> norm_num [e,f]
end Arche.Lessons.Reciprocity.GaussSums

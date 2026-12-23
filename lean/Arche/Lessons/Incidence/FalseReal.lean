import Mathlib
open Finset
namespace Arche.Lessons.Incidence.FalseReal
open scoped Classical
variable {F : Type*} [Field F]
-- Vertical lines and graphs of affine functions.
abbrev Line (F : Type*) := F ⊕ (F × F)
def onLine (p : F × F) : Line F → Prop
  | .inl a => p.1 = a
  | .inr m => p.2 = m.1 * p.1 + m.2

lemma size (F : Type) [Field F] [Fintype F] (l : Line F) :
    #(univ.filter fun p : F × F => onLine p l) = Fintype.card F := by
  rcases l with x | ⟨m,b⟩
  · have h : (univ.filter fun p : F × F => onLine p (.inl x)) =
        univ.image (fun y : F => (x,y)) := by
          ext ⟨u,v⟩
          simp only [mem_univ, true_and, onLine, mem_image, Prod.mk.injEq]
          grind
    rw [h, card_image_of_injective _ (by intro a b; simp_all only [Prod.mk.injEq]; tauto), card_univ]
  · have h : (univ.filter fun p : F × F => onLine p (.inr (m,b))) =
        univ.image (fun x : F => (x,m*x+b)) := by
          ext ⟨u,v⟩
          simp only [mem_univ, true_and, onLine, mem_image, Prod.mk.injEq]
          grind
    rw [h, card_image_of_injective _ (by intro a b; simp_all only [Prod.mk.injEq]; tauto), card_univ]

lemma cube (x : ℝ) (hx : 0 ≤ x) : (x ^ ((2:ℝ)/3))^3 = x^2 := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

lemma growth (C q : ℝ) (hc : 0 ≤ C) (hq : 1 ≤ q) (hl : (8*C)^3 < q) :
    C * ((q^2)^((2:ℝ)/3) * (q+q^2)^((2:ℝ)/3) + q^2 + (q+q^2)) <
      (q+q^2)*q := by
  have pq : 0 < q := by linarith
  let t := q ^ ((8:ℝ)/3)
  have ht : t^3 = q^8 := by
    unfold t
    rw [← Real.rpow_mul_natCast pq.le]
    norm_num
  have pt : 0 < t := by unfold t; positivity
  have e : q^2 ≤ t := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) pt.le
    rw [ht, ← pow_mul]
    exact pow_le_pow_right₀ hq (by decide)
  have h : (q^2)^((2:ℝ)/3) * (q+q^2)^((2:ℝ)/3) ≤ 4*t := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [mul_pow, cube _ (by positivity), cube _ (by positivity), mul_pow, ht]
    have a : (q+q^2)^2 ≤ (2*q^2)^2 := by gcongr; nlinarith
    calc
      _ ≤ (q^2)^2 * (2*q^2)^2 := by gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ q^8 by positivity]
  have small : 8*C*t < q^3 := by
    apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
    rw [mul_pow, ht]
    convert mul_lt_mul_of_pos_right hl (show 0 < q^8 by positivity) using 1
    ring
  calc
    _ ≤ C * (4*t + 4*q^2) := by apply mul_le_mul_of_nonneg_left _ hc; nlinarith
    _ ≤ 8*C*t := by nlinarith [mul_le_mul_of_nonneg_left e hc]
    _ < _ := by nlinarith

/-- comb.incidence.false-real.witness. Whole affine planes over prime fields. -/
theorem falseReal (C : ℝ) :
    ∃ (F : Type) (_ : Field F) (P : Finset (F × F)) (L : Finset (Line F)),
      C * ((P.card : ℝ)^((2:ℝ)/3) * (L.card : ℝ)^((2:ℝ)/3) + P.card + L.card) <
        ∑ l ∈ L, (#(P.filter fun p => onLine p l) : ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((8 * max C 0)^3)
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes n
  let : Fact p.Prime := ⟨prime⟩
  refine ⟨ZMod p, inferInstance, univ, univ, ?_⟩
  simp only [size, sum_const, nsmul_eq_mul, card_univ, Line, Fintype.card_sum,
    Fintype.card_prod, ZMod.card, Nat.cast_add, Nat.cast_pow, ← sq]
  have h := growth (max C 0) p (le_max_right _ _) (by exact_mod_cast prime.one_le)
    (hn.trans_le (by exact_mod_cast hp))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) h
end Arche.Lessons.Incidence.FalseReal

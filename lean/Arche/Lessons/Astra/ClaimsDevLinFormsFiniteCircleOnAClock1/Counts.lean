import Arche.Lessons.Forms.Conics

namespace Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock1.Counts
open Finset Arche.Lessons.Forms.Conics

variable {K α β : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype α] [Fintype β]

def count (f : α → K) (x : K) : ℤ := (#{a | f a = x} : ℤ)

omit [Field K] in
lemma total (f : α → K) : ∑ t, count f t = Fintype.card α := by
  simpa [count] using sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := f) (fun x _ => mem_univ _) (fun _ => (1 : ℤ))

lemma special (f : α → K) (N : ℤ) (h : ∀ t, t ≠ 0 → count f t = N) :
    count f 0 = Fintype.card α - (Fintype.card K - 1 : ℤ)*N := by
  have e := total f
  rw [← sum_erase_add _ _ (mem_univ 0), sum_congr rfl (fun t ht => h t (mem_erase.mp ht).1),
    sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos : 0 < Fintype.card K), Nat.cast_one] at e
  linarith

def form (p : K × K) := p.1^2 + p.2^2

omit [DecidableEq K] in
lemma odd (h : Odd (Fintype.card K)) : ringChar K ≠ 2 := fun e =>
  (Nat.odd_iff.mp h).symm.trans (FiniteField.even_card_of_char_two e) |> one_ne_zero

lemma conic (h : Odd (Fintype.card K)) (t : K) (ht : t ≠ 0) :
    count form t = Fintype.card K - quadraticChar K (-1) := by
  have e := characters (odd h) one_ne_zero one_ne_zero ht
  simp only [Points, one_mul, mul_one, Fintype.card_subtype] at e
  unfold count form
  have := Fintype.card_pos (α := K)
  by_cases hs : IsSquare (-1 : K)
  · rw [e.1 hs,(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hs]
    omega
  · rw [e.2 hs,quadraticChar_neg_one_iff_not_isSquare.mpr hs]
    omega

theorem zeroCount (h : Odd (Fintype.card K)) :
    (IsSquare (-1 : K) → count form (0 : K) = 2 * Fintype.card K - 1) ∧
    (¬ IsSquare (-1 : K) → count form (0 : K) = 1) := by
  rw [special form _ (conic h), Fintype.card_prod, Nat.cast_mul]
  constructor <;> intro hs
  · rw [(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hs]
    ring
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr hs]
    ring

end Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock1.Counts

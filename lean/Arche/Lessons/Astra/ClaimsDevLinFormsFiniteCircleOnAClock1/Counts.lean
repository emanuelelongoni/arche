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

omit [Field K] [Fintype K] in
lemma indicator (f : α → K) (t : K) : count f t = ∑ a, if f a = t then (1 : ℤ) else 0 := by
  simp [count]

lemma joined (f : α → K) (g : β → K) (N : ℤ) (h : ∀ t, t ≠ 0 → count f t = N) :
    count (fun p : β × α => g p.1 + f p.2) 1 =
      Fintype.card β * N + count g 1 * (Fintype.card α - Fintype.card K * N) := by
  rw [indicator, Fintype.sum_prod_type, indicator g, sum_mul]
  conv_rhs =>
    lhs
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [← eq_sub_iff_add_eq', ← indicator]
  by_cases hb : g b = 1
  · rw [hb, sub_self, special f _ h, ite_eq_left rfl]
    ring
  · rw [h _ (sub_ne_zero.mpr (Ne.symm hb)), ite_eq_right hb, zero_mul, add_zero]

lemma productCount (t : K) (ht : t ≠ 0) :
    count (fun p : K × K => p.1 * p.2) t = Fintype.card K - 1 := by
  rw [indicator, Fintype.sum_prod_type, ← sum_erase_add _ _ (mem_univ (0 : K))]
  have e (a : K) (ha : a ∈ univ.erase 0) :
      (∑ b, if a * b = t then (1 : ℤ) else 0) = 1 := by
    have e (b : K) : a*b=t ↔ b=t/a := by rw [eq_div_iff (mem_erase.mp ha).1, mul_comm]
    simp [e]
  rw [sum_congr rfl e, sum_const, card_erase_of_mem (mem_univ _), card_univ,
    nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos : 0 < Fintype.card K)]
  simp [Ne.symm ht]

theorem sphere (h : Odd (Fintype.card K)) :
    let s : ℤ := Fintype.card K
    let C := count (fun p : K × (K × K) => p.1^2 + form p.2) 1
    (IsSquare (-1 : K) → C = s^2 + s) ∧ (¬ IsSquare (-1 : K) → C = s^2 - s) ∧
    count (fun p : (K × K) × (K × K) => p.1.1*p.1.2 + p.2.1*p.2.2) 1 = s^3 - s ∧
    count (fun p : (K × K) × (K × K) => form p.1 + form p.2) 1 = s^3 - s := by
  have one : count (fun x : K => x^2) 1 = 2 := by
    have e := roots (odd h) (1 : K)
    simpa [Roots, Fintype.card_subtype, count] using e
  dsimp only
  rw [joined form (fun x => x^2) _ (conic h), one, joined _ (fun q : K × K => q.1*q.2) _ (@productCount K _ _ _),
    productCount _ one_ne_zero, joined form form _ (conic h), conic h _ one_ne_zero,
    Fintype.card_prod, Nat.cast_mul]
  have sq (hs : IsSquare (-1 : K)) :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hs
  have ns (hs : ¬ IsSquare (-1 : K)) := quadraticChar_neg_one_iff_not_isSquare.mpr hs
  refine ⟨fun hs => ?_, fun hs => ?_, by ring, ?_⟩
  · rw [sq hs]; ring
  · rw [ns hs]; ring
  · by_cases hs : IsSquare (-1 : K)
    · rw [sq hs]; ring
    · rw [ns hs]; ring

end Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock1.Counts

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Arche.Lessons.SieveMethods.Gallagher
open Finset Real

/-- The idea: the logarithms of the primes that divide a nonzero integer. -/
lemma divisors_log (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) {m : ℤ} (hm : m ≠ 0) :
    ∑ p ∈ T with ((p:ℕ):ℤ) ∣ m, log p ≤ log |(m:ℝ)| := by
  have hd : ∏ p ∈ T with ((p:ℕ):ℤ) ∣ m, p ∣ m.natAbs :=
    prod_primes_dvd _ (fun p hp => (hT p (mem_filter.mp hp).1).prime)
      fun p hp => Int.natCast_dvd.mp (mem_filter.mp hp).2
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hd
  have hpos : ∀ p ∈ T.filter (fun p => ((p:ℕ):ℤ) ∣ m), (p:ℝ) ≠ 0 := fun p hp =>
    Nat.cast_ne_zero.mpr (hT p (mem_filter.mp hp).1).ne_zero
  rw [← log_prod hpos, ← Nat.cast_prod]
  have : |(m:ℝ)| = (m.natAbs : ℝ) := by rw [Nat.cast_natAbs]; push_cast; rfl
  rw [this]
  refine log_le_log ?_ (by exact_mod_cast hle)
  rw [Nat.cast_prod]
  exact prod_pos fun p hp => lt_of_le_of_ne (Nat.cast_nonneg _) (hpos p hp).symm

/-- The pairs of different elements that are congruent modulo `p`. -/
def pairs (A : Finset ℤ) (p : ℕ) : Finset (ℤ × ℤ) :=
  A.offDiag.filter fun x => (p:ℤ) ∣ x.1 - x.2

/-- nt.sieves.gallagher.proof, step 1: there are many congruent pairs modulo `p`. -/
theorem congruent (A : Finset ℤ) (p : ℕ) (v : ℝ) (hv : 1 ≤ v)
    (hA : ((A.image fun a : ℤ => (a : ZMod p)).card : ℝ) ≤ v) :
    (A.card:ℝ)^2 / v - A.card ≤ (pairs A p).card := by
  set C := A.image fun a : ℤ => (a : ZMod p) with hC
  let n : ZMod p → ℕ := fun c => (A.filter fun a : ℤ => (a : ZMod p) = c).card
  have h1 : A.card = ∑ c ∈ C, n c :=
    card_eq_sum_card_fiberwise fun a ha => mem_image_of_mem _ ha
  -- all congruent pairs, counted class by class
  let all := (A ×ˢ A).filter fun x : ℤ × ℤ => (x.1 : ZMod p) = x.2
  have h2 : all.card = ∑ c ∈ C, n c ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun x : ℤ × ℤ => (x.1 : ZMod p)) (t := C)
      fun x hx => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hx).1).1]
    refine sum_congr rfl fun c _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, h⟩, hc⟩; exact ⟨⟨ha, hc⟩, hb, h ▸ hc⟩
    · rintro ⟨⟨ha, hc⟩, hb, hc'⟩; exact ⟨⟨⟨ha, hb⟩, hc.trans hc'.symm⟩, hc⟩
  -- the pairs with equal entries
  have h3 : all.card = (pairs A p).card + A.card := by
    have : all = pairs A p ∪ A.diag := by
      ext ⟨a, b⟩
      have : ((a : ZMod p) = b) ↔ (p:ℤ) ∣ a - b := by
        rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [all, pairs, mem_filter, mem_product, mem_union, mem_offDiag, mem_diag, this]
      by_cases hab : a = b
      · subst hab; simp
      · simp only [hab]; tauto
    rw [this, card_union_of_disjoint, diag_card]
    exact (disjoint_diag_offDiag A).symm.mono_left (filter_subset _ _)
  have h4 : (A.card:ℝ)^2 ≤ v * all.card := by
    have h := sq_sum_le_card_mul_sum_sq (s := C) (f := fun c => (n c : ℝ))
    have e1 : (A.card:ℝ) = ∑ c ∈ C, (n c : ℝ) := by exact_mod_cast h1
    have e2 : (all.card:ℝ) = ∑ c ∈ C, (n c : ℝ)^2 := by exact_mod_cast h2
    rw [e1, e2]
    exact h.trans (mul_le_mul_of_nonneg_right hA (sum_nonneg fun _ _ => sq_nonneg _))
  have h5 : (all.card:ℝ) = (pairs A p).card + A.card := by exact_mod_cast h3
  rw [h5] at h4
  have : (A.card:ℝ)^2 / v ≤ (pairs A p).card + A.card := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- nt.sieves.gallagher.proof. The larger sieve. The set lies in the interval of the `N` integers
`M, …, M + N - 1`. -/
theorem gallagher (A : Finset ℤ) (hne : A.Nonempty) (M : ℤ) (N : ℕ)
    (hI : ∀ a ∈ A, M ≤ a ∧ a < M + N) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (v : ℕ → ℝ)
    (hv : ∀ p ∈ T, 1 ≤ v p)
    (hA : ∀ p ∈ T, ((A.image fun a : ℤ => (a : ZMod p)).card : ℝ) ≤ v p)
    (hlarge : log N < ∑ p ∈ T, log p / v p) :
    (A.card : ℝ) ≤ (∑ p ∈ T, log p - log N) / (∑ p ∈ T, log p / v p - log N) := by
  have hc : (0:ℝ) < A.card := by exact_mod_cast hne.card_pos
  -- compare the sizes
  have h1 : ∑ p ∈ T, ((pairs A p).card : ℝ) * log p ≤ ((A.card:ℝ)^2 - A.card) * log N := by
    have e : ∑ p ∈ T, ((pairs A p).card : ℝ) * log p =
        ∑ x ∈ A.offDiag, ∑ p ∈ T with ((p:ℕ):ℤ) ∣ x.1 - x.2, log p := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
    rw [e]
    have hle : ∀ x ∈ A.offDiag, (∑ p ∈ T with ((p:ℕ):ℤ) ∣ x.1 - x.2, log p) ≤ log N := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hx
      have h0 : x.1 - x.2 ≠ 0 := sub_ne_zero.mpr h3
      refine (divisors_log T hT h0).trans (log_le_log (abs_pos.mpr (by exact_mod_cast h0)) ?_)
      have : |x.1 - x.2| ≤ (N:ℤ) := by
        have := hI _ h1; have := hI _ h2
        rw [abs_le]; constructor <;> omega
      exact_mod_cast this
    refine (sum_le_card_nsmul _ _ _ hle).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  have h2 : ∑ p ∈ T, ((A.card:ℝ)^2 / v p - A.card) * log p ≤ ((A.card:ℝ)^2 - A.card) * log N := by
    refine (sum_le_sum fun p hp => ?_).trans h1
    exact mul_le_mul_of_nonneg_right (congruent A p (v p) (hv p hp) (hA p hp))
      (log_natCast_nonneg p)
  -- divide by the number of elements and solve for it
  have h3 : ∑ p ∈ T, ((A.card:ℝ)^2 / v p - A.card) * log p =
      A.card * (A.card * ∑ p ∈ T, log p / v p - ∑ p ∈ T, log p) := by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have h4 : A.card * ∑ p ∈ T, log p / v p - ∑ p ∈ T, log p ≤ ((A.card:ℝ) - 1) * log N := by
    refine le_of_mul_le_mul_left ?_ hc
    rw [← h3]; linarith
  rw [le_div_iff₀ (by linarith)]
  linarith

end Arche.Lessons.SieveMethods.Gallagher

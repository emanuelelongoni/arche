import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Powers
import Arche.Lessons.Next.N1Circle.Carlitz

/-! The two factorizations of 81. Proper divisors are excluded by norm for 3 and by ideal class for 5 + 2w. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Lengths

open Ideal
open Arche.Lessons.QuadraticIdeals.Forms (Form eval equivalent)
open Arche.Lessons.GenusTheory SharedForms TwoDiscriminants
open Arche.Lessons.GenusTheory.Shared (R nm Belongs absNorm_elem norm_coord lattice)
open scoped nonZeroDivisors
open Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Shared

set_option maxHeartbeats 600000

open Powers

lemma unit_iff (z : O) : IsUnit z ↔ nm z = 1 := by
  rw [← absNorm_elem, ← span_singleton_eq_top, ← absNorm_eq_one_iff]
  omega

lemma norms {a b : O} (h : (3 : O) = a * b) (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) :
    nm a = 3 ∧ nm b = 3 := by
  have n : (9 : ℤ) = nm a * nm b := by rw [← Classes.nm_mul, ← h]; decide
  have h₀ : a * b ≠ 0 := by rw [← h]; decide
  obtain ⟨a₀, b₀⟩ := mul_ne_zero_iff.mp h₀
  have a₁ := Arche.Lessons.GenusTheory.Shared.norm_pos a₀
  have b₁ := Arche.Lessons.GenusTheory.Shared.norm_pos b₀
  rw [unit_iff] at ha hb
  have a₂ : 2 ≤ nm a := by omega
  have b₂ : 2 ≤ nm b := by omega
  have a₃ : nm a ≤ 4 := by nlinarith
  generalize nm a = x at *
  interval_cases x <;> omega

lemma three : Irreducible (3 : O) := by
  refine ⟨by rw [unit_iff]; decide, ?_⟩
  intro a b h
  by_contra! h'
  have e := (norms h h'.1 h'.2).1
  rw [coords] at e
  exact avoid 3 (by decide) (by decide) _ _ e

lemma factor {a b : O} (e : 5 + 2*w = a * b) (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 3 ∧ span {a} = P.val ^ i := by
  have h : span {a} * span {b} = P.val ^ 4 := by
    rw [span_singleton_mul_span_singleton, ← e, fourth]
  have hp := (prime_iff_isPrime (nonzero P)).mpr P_prime
  obtain ⟨i, hi, he⟩ := (dvd_prime_pow hp 4).mp (show span {a} ∣ P.val ^ 4 from ⟨_, h.symm⟩)
  rw [associated_iff_eq] at he
  refine ⟨i, ?_, ?_, he⟩
  · by_contra! h₀
    rw [show i = 0 by omega, pow_zero, one_eq_top] at he
    exact ha (span_singleton_eq_top.mp he)
  · by_contra! h₄
    rw [show i = 4 by omega] at he
    rw [he] at h
    have hu : span {b} = 1 := mul_left_cancel₀ (pow_ne_zero _ (nonzero P))
      (h.trans (mul_one _).symm)
    rw [one_eq_top] at hu
    exact hb (span_singleton_eq_top.mp hu)

lemma not_principal (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) : ¬ (P.val ^ i).IsPrincipal := by
  intro h
  have h' : cl (P ^ i) = 1 := (ClassGroup.mk0_eq_one_iff (P ^ i : NZ).property).mpr h
  rw [map_pow] at h'
  exact pow_ne_one_of_lt_orderOf (by omega : i ≠ 0) (by show i < orderOf c; rw [order]; omega) h'

lemma plus : Irreducible (5 + 2*w) := by
  refine ⟨by rw [unit_iff, large.1]; decide, ?_⟩
  intro a b h
  by_contra! h'
  obtain ⟨i, lo, hi, he⟩ := factor h h'.1 h'.2
  exact not_principal i lo hi ⟨⟨a, he.symm⟩⟩

lemma minus : Irreducible (5 - 2*w) := by
  have e : (starRingAut : O ≃+* O) (5 + 2*w) = 5 - 2*w := by decide
  rw [← e]
  exact Irreducible.map _ plus

lemma products :
    (81 : O) = 3 * 3 * 3 * 3 ∧ (81 : O) = (5 + 2*w) * (5 - 2*w) := by decide

lemma lengths : ∃ s t : Multiset O, (∀ a ∈ s, Irreducible a) ∧ (∀ a ∈ t, Irreducible a) ∧
    s.prod = 81 ∧ t.prod = 81 ∧ s.card = 4 ∧ t.card = 2 := by
  refine ⟨{3, 3, 3, 3}, {5 + 2*w, 5 - 2*w}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [three]
  · simp [plus, minus]
  · simpa [mul_assoc] using products.1.symm
  · simpa using products.2.symm
  · simp
  · simp

open Arche.Lessons.Next.N1Circle

lemma at_most_two (A : Type*) [CommRing A] [IsDedekindDomain A]
    (h : ENat.card (Carlitz.Classes A) ≤ 2) (s t : Multiset A)
    (hs : ∀ a ∈ s, Irreducible a) (ht : ∀ a ∈ t, Irreducible a)
    (e : Associated s.prod t.prod) : s.card = t.card :=
  (Carlitz.carlitz A).2.1 h s t hs ht e

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra2.Lengths

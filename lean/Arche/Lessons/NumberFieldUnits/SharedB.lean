import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Tactic

/-! Ideals whose power is principal, for the proofs on Kummer's theorem and Lamé's argument. -/

namespace Arche.Lessons.NumberFieldUnits.SharedB
open scoped nonZeroDivisors
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- If `I^m` is principal and `m` has no common divisor with the class number, `I` is principal:
the order of its class divides both. -/
lemma principalRoot [Fintype (ClassGroup R)] {m : ℕ} (co : m.Coprime (Fintype.card (ClassGroup R)))
    {I : Ideal R} (h0 : I ≠ ⊥) (h : (I^m).IsPrincipal) : I.IsPrincipal := by
  have mem : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr h0
  let c := ClassGroup.mk0 (⟨I, mem⟩ : (Ideal R)⁰)
  have cm : c^m = 1 := (ClassGroup.mk0_pow_eq_one_iff mem m).mpr h
  have d1 := orderOf_dvd_iff_pow_eq_one.mpr cm
  have d2 : orderOf c ∣ Fintype.card (ClassGroup R) := orderOf_dvd_card
  have one : orderOf c = 1 := Nat.eq_one_of_dvd_coprimes co d1 d2
  exact (ClassGroup.mk0_eq_one_iff mem).mp (orderOf_eq_one_iff.mp one)

/-- If `(a) = I^m` in this case, `a` is a unit times an `m`-th power. -/
lemma powerOfIdeal [Fintype (ClassGroup R)] {m : ℕ} (hm : m ≠ 0)
    (co : m.Coprime (Fintype.card (ClassGroup R)))
    {a : R} (a0 : a ≠ 0) {I : Ideal R} (h : Ideal.span {a} = I^m) :
    ∃ (u : Rˣ) (d : R), a = u*d^m := by
  have I0 : I ≠ ⊥ := by
    rintro rfl
    rw [← Ideal.zero_eq_bot, zero_pow hm, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at h
    exact a0 h
  obtain ⟨d, hd⟩ := (principalRoot co I0 (h ▸ ⟨a, rfl⟩)).principal
  rw [show I = Ideal.span {d} from hd, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u, hu⟩ := h.symm
  exact ⟨u, d, by rw [← hu, mul_comm]⟩

/-- Coprime ideals whose product is a power are powers, by the unique factorisation of ideals. -/
lemma idealPowers {ι : Type*} {s : Finset ι} {f : ι → Ideal R} {J : Ideal R} {m : ℕ}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j)) (e : ∏ i ∈ s, f i = J^m) :
    ∀ i ∈ s, ∃ I : Ideal R, f i = I^m := by
  classical
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid (Ideal R)
  exact Finset.exists_eq_pow_of_mul_eq_pow_of_coprime h e
end Arche.Lessons.NumberFieldUnits.SharedB

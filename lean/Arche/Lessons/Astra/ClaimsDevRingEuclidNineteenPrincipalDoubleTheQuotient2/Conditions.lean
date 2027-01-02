import Mathlib
import Arche.Developments.TwoKinds.Claim1

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient2.Conditions

open Polynomial UniqueFactorizationMonoid

variable {R : Type*} [CommRing R]

/-- A size may be extended arbitrarily to zero. Only sizes of nonzero elements are needed. -/
theorem combination (s : R → ℕ)
    (h : ∀ a b : R, a ≠ 0 → ¬ a ∣ b →
      ∃ x y : R, a * x + b * y ≠ 0 ∧ s (a * x + b * y) < s a) :
    IsPrincipalIdealRing R := by
  classical
  constructor
  intro I
  by_cases zero : I = ⊥
  · exact ⟨0, by rw [zero]; exact Ideal.span_singleton_eq_bot.mpr rfl |>.symm⟩
  let P (n : ℕ) := ∃ a : R, a ∈ I ∧ a ≠ 0 ∧ s a = n
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot zero
  have hex : ∃ n, P n := ⟨s b, b, hb, hb0, rfl⟩
  obtain ⟨a, ha, ha0, he⟩ := Nat.find_spec hex
  refine ⟨a, le_antisymm ?_ (by rw [Ideal.span_singleton_le_iff_mem]; exact ha)⟩
  intro c hc
  apply Ideal.mem_span_singleton.mpr
  by_contra hn
  obtain ⟨x, y, hxy, lt⟩ := h a c ha0 hn
  exact Nat.find_min hex (lt.trans_eq he) ⟨_, I.add_mem (I.mul_mem_right x ha)
    (I.mul_mem_right y hc), hxy, rfl⟩

theorem remainder (s : R → ℕ)
    (h : ∀ a b : R, a ≠ 0 → ∃ q : R, b - q * a = 0 ∨ s (b - q * a) < s a) :
    IsPrincipalIdealRing R := by
  apply combination s
  intro a b ha hn
  obtain ⟨q, hq⟩ := h a b ha
  have ne : b - q * a ≠ 0 := fun e => hn ⟨q, (sub_eq_zero.mp e).trans (mul_comm q a)⟩
  refine ⟨-q, 1, ?_⟩
  rw [show a * -q + b * 1 = b - q * a by ring]
  exact ⟨ne, hq.resolve_left ne⟩

noncomputable def factors (p : ℤ[X]) : ℕ := (normalizedFactors p).card

/-- Both weaker conditions hold for this same size, even though (2, X) is not principal. -/
theorem counterexample :
    (∀ a b : ℤ[X], a ≠ 0 → ¬ a ∣ b → ∃ c : ℤ[X], c ≠ 0 ∧ factors c < factors a) ∧
    (∀ a b : ℤ[X], a ≠ 0 → b ≠ 0 → factors a ≤ factors (a * b)) ∧
    (1 : ℤ[X]) ∉ Ideal.span {2, X} ∧
    ¬ (Ideal.span {(2 : ℤ[X]), X}).IsPrincipal ∧ ¬ IsPrincipalIdealRing ℤ[X] := by
  have h := Arche.Developments.TwoKinds.Claim1.certificate
  have bad : ¬ (Ideal.span {(2 : ℤ[X]), X}).IsPrincipal := by
    rintro ⟨⟨d, hd⟩⟩
    change Ideal.span {(2 : ℤ[X]), X} = Ideal.span {d} at hd
    apply h.2.2.2.2
    exact ⟨d, fun p => by rw [← h.2.2.1 p, hd, Ideal.mem_span_singleton]⟩
  refine ⟨?_, ?_, fun he => h.2.1 ((h.2.2.1 1).mp he), bad, fun hp => bad (hp.principal _)⟩
  · intro a b ha hn
    refine ⟨1, one_ne_zero, ?_⟩
    unfold factors
    rw [normalizedFactors_of_isUnit isUnit_one, Multiset.card_zero, Nat.pos_iff_ne_zero,
      Ne, Multiset.card_eq_zero, normalizedFactors_eq_zero_iff ha]
    exact fun hu => hn (hu.dvd)
  · intro a b ha hb
    unfold factors
    rw [normalizedFactors_mul ha hb, Multiset.card_add]
    exact Nat.le_add_right _ _

/-- Options zero and one suffice. The same polynomial ring refutes options two and three. -/
theorem certificate :
    (∀ (A : Type*) [CommRing A] [IsDomain A] (s : A → ℕ),
      ((∀ a b : A, a ≠ 0 → ∃ q : A, b - q * a = 0 ∨ s (b - q * a) < s a) →
        IsPrincipalIdealRing A) ∧
      ((∀ a b : A, a ≠ 0 → ¬ a ∣ b →
        ∃ x y : A, a * x + b * y ≠ 0 ∧ s (a * x + b * y) < s a) →
        IsPrincipalIdealRing A)) ∧
    (∀ a b : ℤ[X], a ≠ 0 → ¬ a ∣ b → ∃ c : ℤ[X], c ≠ 0 ∧ factors c < factors a) ∧
    (∀ a b : ℤ[X], a ≠ 0 → b ≠ 0 → factors a ≤ factors (a * b)) ∧
    (1 : ℤ[X]) ∉ Ideal.span {2, X} ∧
    ¬ (Ideal.span {(2 : ℤ[X]), X}).IsPrincipal ∧ ¬ IsPrincipalIdealRing ℤ[X] :=
  ⟨fun _ _ _ s => ⟨remainder s, combination s⟩, counterexample⟩

end Arche.Lessons.Astra.ClaimsDevRingEuclidNineteenPrincipalDoubleTheQuotient2.Conditions

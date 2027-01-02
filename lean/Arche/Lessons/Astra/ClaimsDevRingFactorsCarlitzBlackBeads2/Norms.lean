import Arche.Lessons.Next.N1Circle.Numbers

namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads2.Norms

open Arche.Lessons.Next.N1Circle.Numbers Zsqrtd

private theorem lower {x : W} (hx : x ≠ 0) (hu : ¬ IsUnit x) : 4 ≤ x.norm := by
  have h := one_lt_norm hx hu
  by_contra! hlt
  have e := im_eq_zero (z := x) (by omega)
  rw [norm_eq, e] at h hlt
  rcases le_or_gt x.re (-2) with a|a
  · nlinarith
  rcases le_or_gt 2 x.re with b|b
  · nlinarith
  nlinarith

private theorem bound (s : Multiset W) (hs : ∀ x ∈ s, Irreducible x) :
    (4 : ℤ)^s.card ≤ s.prod.norm := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    obtain ⟨hx,ht⟩ := Multiset.forall_mem_cons.mp hs
    rw [Multiset.card_cons, pow_succ', Multiset.prod_cons, norm_mul]
    exact mul_le_mul (lower hx.ne_zero hx.not_isUnit) (ih ht) (by positivity)
      (by have := lower hx.ne_zero hx.not_isUnit; omega)

theorem whatNormsSay :
    (∃ s t : Multiset W, (∀ x ∈ s, Irreducible x) ∧ (∀ x ∈ t, Irreducible x) ∧
      s.prod = 81 ∧ t.prod = 81 ∧ s.card = 4 ∧ t.card = 2) ∧
    (∀ x : W, x ≠ 0 → ¬ IsUnit x → 4 ≤ x.norm) ∧
    (∀ s : Multiset W, (∀ x ∈ s, Irreducible x) → (4 : ℤ)^s.card ≤ s.prod.norm) ∧
    ((3 : W).norm = 9 ∧ ¬ Nat.Prime 9 ∧ Irreducible (3 : W)) ∧
    (∀ x : W, x.norm.toNat.Prime → Irreducible x) := by
  obtain ⟨_,_,_,_,_,_,_,_,h3,hp,hm,_⟩ := eightyOne
  refine ⟨⟨{3,3,3,3}, {5 + 2 * sqrtd, 5 - 2 * sqrtd}, by simpa using h3,
    by simpa using And.intro hp hm, by decide, by decide, rfl, rfl⟩,
    fun _ => lower, bound, ⟨by decide, by decide, h3⟩, ?_⟩
  intro x h
  obtain ⟨h2, hn⟩ := Nat.prime_iff_not_exists_mul_eq.mp h
  refine irreducible_of (by rw [unit_iff, ← norm_one_iff]; omega) ?_ (by
    intro he; rw [he, norm_zero] at h2; omega)
  intro a b e ha hb
  rw [e, norm_mul] at hn
  have h₁ : a.norm < a.norm * b.norm := by nlinarith
  have h₂ : b.norm < a.norm * b.norm := by nlinarith
  exact hn ⟨a.norm.toNat, b.norm.toNat, by omega, by omega, by
    rw [Int.toNat_mul (by omega) (by omega)]⟩

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads2.Norms

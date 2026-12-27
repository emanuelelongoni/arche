import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearIdempotentBothRanks1.Sequences

abbrev B := ℕ → ZMod 2

def S : Ideal B where
  carrier := {x | (Function.support x).Finite}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    exact (Set.Finite.union hf hg).subset (Function.support_add f g)
  smul_mem' := by
    intro r f hf
    apply Set.Finite.subset hf
    intro i hi
    simp only [Function.mem_support] at *
    exact fun h => hi (by simp [h])

theorem sequences :
    (∀ P : Ideal B, P.IsPrime → S ≤ P → ∀ f : B, f ∉ P →
      ∃ Q : Ideal B, Q.IsPrime ∧ f ∉ Q ∧ ¬ S ≤ Q) ∧
    ∀ Q : Ideal B, ∀ [Q.IsPrime], Subsingleton (LocalizedModule Q.primeCompl (B ⧸ S)) ↔ ¬ S ≤ Q := by
  constructor
  · intro P _ _ f hf
    obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := by
      by_contra! h
      exact hf (show f ∈ P by rw [show f = 0 by funext i; exact h i]; exact P.zero_mem)
    let ev := Pi.evalRingHom (fun _ : ℕ => ZMod 2) i
    refine ⟨RingHom.ker ev, RingHom.ker_isPrime ev, hi, ?_⟩
    let e : B := fun j => if j = i then 1 else 0
    have he : e ∈ S := by
      change (Function.support e).Finite
      apply (Set.finite_singleton i).subset
      intro j hj
      by_contra hn
      exact hj (ite_eq_right hn)
    intro h
    have H : e i = 0 := h he
    simp [e] at H
  intro Q hQ
  rw [LocalizedModule.subsingleton_iff]
  constructor
  · intro h le
    obtain ⟨r,hr,he⟩ := h 1
    change Ideal.Quotient.mk S r * 1 = 0 at he
    rw [mul_one] at he
    exact hr (le (Ideal.Quotient.eq_zero_iff_mem.mp he))
  · intro hn m
    obtain ⟨r,hr,hq⟩ := Set.not_subset.mp (show ¬ (S : Set B) ⊆ Q by exact hn)
    refine ⟨r,hq,?_⟩
    change Ideal.Quotient.mk S r * m = 0
    rw [show Ideal.Quotient.mk S r = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]

end Arche.Lessons.Astra.ClaimsDevRingNearIdempotentBothRanks1.Sequences

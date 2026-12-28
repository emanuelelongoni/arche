import Mathlib

namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Binary

open Polynomial UniqueFactorizationMonoid

/-- Each coefficient is one digit, with the units digit at index zero. -/
abbrev Word := Polynomial (ZMod 2)

def IsWordPrime (p : Word) : Prop :=
  p ≠ 0 ∧ p ≠ 1 ∧ ¬ ∃ a b : Word, p = a*b ∧ a.natDegree < p.natDegree ∧
    b.natDegree < p.natDegree

lemma monic {p : Word} (hp : p ≠ 0) : p.Monic :=
  (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) p.leadingCoeff (leadingCoeff_ne_zero.mpr hp)

lemma prime_iff (p : Word) : IsWordPrime p ↔ Irreducible p := by
  constructor
  · rintro ⟨hp, h1, h⟩
    refine ⟨fun hu => h1 ((monic hp).eq_one_of_isUnit hu), ?_⟩
    intro a b he
    by_contra! hn
    rw [he] at hp
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hp
    have a0 := (monic ha).natDegree_pos_of_not_isUnit hn.1
    have b0 := (monic hb).natDegree_pos_of_not_isUnit hn.2
    have en : p.natDegree = a.natDegree + b.natDegree := he ▸ natDegree_mul ha hb
    exact h ⟨a,b,he,by omega,by omega⟩
  · intro h
    refine ⟨h.ne_zero, fun he => h.not_isUnit (he ▸ isUnit_one), ?_⟩
    rintro ⟨a,b,he,ha,hb⟩
    have nz := h.ne_zero
    rw [he] at nz
    obtain ⟨hna,hnb⟩ := mul_ne_zero_iff.mp nz
    have en : p.natDegree = a.natDegree + b.natDegree := he ▸ natDegree_mul hna hnb
    rcases h.isUnit_or_isUnit he with hu|hu <;>
      have := natDegree_eq_zero_of_isUnit hu <;> omega

lemma unique (a : Word) (ha : a ≠ 0) :
    ∃! s : Multiset Word, s.prod = a ∧ ∀ p ∈ s, IsWordPrime p := by
  simp only [prime_iff]
  refine ⟨normalizedFactors a, ⟨(prod_normalizedFactors_eq ha).trans
    (monic ha).normalize_eq_self, fun p hp =>
      ((Polynomial.mem_normalizedFactors_iff ha).mp hp).1⟩, ?_⟩
  rintro s ⟨hs,h⟩
  have norm : (normalize : Word → Word) = id := by
    funext p
    by_cases hp : p = 0
    · simp [hp]
    · exact (monic hp).normalize_eq_self
  rw [← hs, normalizedFactors_prod_eq s h, norm, Multiset.map_id]

theorem certificate :
    (∀ (a b : Word) (n : ℕ), (a+b).coeff n = a.coeff n + b.coeff n ∧
      (a*b).coeff n = ∑ x ∈ Finset.antidiagonal n, a.coeff x.1 * b.coeff x.2) ∧
    (∀ a b : Word, a ≠ 0 → b ≠ 0 → (a*b).natDegree = a.natDegree + b.natDegree) ∧
    (∀ a b : Word, b ≠ 0 → ∃ q r : Word, a = q*b + r ∧ (r = 0 ∨ r.natDegree < b.natDegree)) ∧
    (∀ p a b : Word, IsWordPrime p → p ∣ a*b → ¬ p ∣ a → p ∣ b) ∧
    (∀ a : Word, a ≠ 0 → ∃! s : Multiset Word, s.prod = a ∧ ∀ p ∈ s, IsWordPrime p) := by
  refine ⟨fun a b n => ⟨coeff_add a b n, coeff_mul a b n⟩, fun _ _ => natDegree_mul, ?_,
    fun p a b hp h ha => (((prime_iff p).mp hp).prime.dvd_or_dvd h).resolve_left ha, unique⟩
  intro a b hb
  by_cases h : b.natDegree = 0
  · rw [(monic hb).natDegree_eq_zero.mp h]
    exact ⟨a,0,by simp,Or.inl rfl⟩
  refine ⟨a / b, a % b, ?_, Or.inr (natDegree_mod_lt a h)⟩
  rw [mul_comm, EuclideanDomain.div_add_mod]

end Arche.Lessons.Astra.ClaimsPrimesFirst1.Binary

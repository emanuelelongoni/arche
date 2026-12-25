import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# A root splits off a factor

Certificate for `ring.free.roots.proof`.  The value of `p` at `a` is `p.eval a`, the sum of the
`cᵢ aⁱ`.  Mathlib's factor theorem, its multiset of roots and its bounds for the number of roots are
not used.
-/

namespace Arche.Lessons.First.W6Polynomials.Roots

open Polynomial

section Ring

variable {R : Type*} [CommRing R]

/-- Step 1, the formula: `Xⁱ - aⁱ` is a multiple of `X - a`. -/
theorem power (a : R) (i : ℕ) :
    (X - C a) * ∑ j ∈ Finset.range i, X ^ j * C a ^ (i - 1 - j) = (X ^ i - C a ^ i : R[X]) :=
  (Commute.all _ _).mul_geom_sum₂ i

/-- Step 1. Multiply by `cᵢ` and add over all `i`: `p = (X - a) q + p(a)`. -/
theorem subtract (p : R[X]) (a : R) : ∃ q : R[X], p = (X - C a) * q + C (p.eval a) := by
  refine ⟨∑ i ∈ p.support, C (p.coeff i) * ∑ j ∈ Finset.range i, X ^ j * C a ^ (i - 1 - j), ?_⟩
  have h : (X - C a) * ∑ i ∈ p.support, C (p.coeff i) *
      ∑ j ∈ Finset.range i, X ^ j * C a ^ (i - 1 - j) = p - C (p.eval a) := by
    calc _ = ∑ i ∈ p.support, C (p.coeff i) * (X ^ i - C a ^ i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← power a i]; ring
      _ = ∑ i ∈ p.support, C (p.coeff i) * X ^ i - C (∑ i ∈ p.support, p.coeff i * a ^ i) := by
          simp only [mul_sub, Finset.sum_sub_distrib, map_sum, map_mul, map_pow]
      _ = p - C (p.eval a) := by
          rw [← as_sum_support_C_mul_X_pow, eval_eq_sum, Polynomial.sum_def]
  rw [h]; ring

/-- Step 1, the conclusion. The value is taken by a homomorphism. -/
theorem root_iff (p : R[X]) (a : R) : p.eval a = 0 ↔ ∃ q : R[X], p = (X - C a) * q := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := subtract p a
    exact ⟨q, by rwa [h, C_0, add_zero] at hq⟩
  · rintro ⟨q, rfl⟩
    rw [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]

end Ring

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Step 2, by induction on the degree `n`: remove one root after the other. -/
theorem bound : ∀ (n : ℕ) (p : R[X]), p ≠ 0 → p.natDegree = n →
    ∀ s : Finset R, (∀ a ∈ s, p.eval a = 0) → s.card ≤ n := by
  classical
  intro n
  induction n with
  | zero =>
    intro p hp hn s hs
    have hc := eq_C_of_natDegree_eq_zero hn
    have : s = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun a ha => hp ?_
      have h := hs a ha
      rw [hc, eval_C] at h
      rw [hc, h, C_0]
    simp [this]
  | succ n ih =>
    intro p hp hn s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    obtain ⟨q, rfl⟩ := (root_iff p a).1 (hs a ha)
    have hq : q ≠ 0 := right_ne_zero_of_mul hp
    have hd : q.natDegree = n := by
      rw [(monic_X_sub_C a).natDegree_mul' hq, natDegree_X_sub_C] at hn
      omega
    have h := ih q hq hd (s.erase a) fun b hb => by
      have h0 := hs b (Finset.mem_of_mem_erase hb)
      rw [eval_mul, eval_sub, eval_X, eval_C] at h0
      exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 (Finset.ne_of_mem_erase hb))
    rw [Finset.card_erase_of_mem ha] at h
    omega

/-- Step 2 for the set of all roots: it is finite and has at most `deg p` elements. -/
theorem roots_card {p : R[X]} (hp : p ≠ 0) :
    {a | p.eval a = 0}.Finite ∧ {a | p.eval a = 0}.ncard ≤ p.natDegree := by
  have hf : {a | p.eval a = 0}.Finite := by
    by_contra h
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq h (p.natDegree + 1)
    have := bound _ p hp rfl s fun a ha => hs ha
    omega
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact bound _ p hp rfl _ fun a ha => by simpa using ha

/-- Step 3. Otherwise `f - g` has too many roots. -/
theorem equal {n : ℕ} {f g : R[X]} (hf : f.degree < n) (hg : g.degree < n) (s : Finset R)
    (hs : s.card = n) (h : ∀ a ∈ s, f.eval a = g.eval a) : f = g := by
  by_contra hne
  have h0 : f - g ≠ 0 := sub_ne_zero.2 hne
  have hd : (f - g).natDegree < n :=
    (natDegree_lt_iff_degree_lt h0).2 ((degree_sub_le f g).trans_lt (max_lt hf hg))
  have := bound _ _ h0 rfl s fun a ha => by rw [eval_sub, h a ha, sub_self]
  omega

/-- Step 3, last sentence: take `n` larger than both degrees. -/
theorem equal_of_infinite [Infinite R] {f g : R[X]} (h : ∀ a, f.eval a = g.eval a) : f = g := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq R (max f.natDegree g.natDegree + 1)
  refine equal (n := max f.natDegree g.natDegree + 1) ?_ ?_ s hs fun a _ => h a
  · exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (le_max_left _ _))
  · exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le (le_max_right _ _))

end Domain

/-- `ring.free.roots.proof`. The value `∑ cᵢ aⁱ` is a ring homomorphism in `p`, and parts (a), (b)
and (c). -/
theorem roots (R : Type*) [CommRing R] :
    (∀ a : R, ∃ v : R[X] →+* R, ∀ p, v p = ∑ i ∈ p.support, p.coeff i * a ^ i ∧ v p = p.eval a) ∧
    (∀ (p : R[X]) (a : R), p.eval a = 0 ↔ ∃ q : R[X], p = (X - C a) * q) ∧
    (∀ [IsDomain R] (p : R[X]), p ≠ 0 →
      {a | p.eval a = 0}.Finite ∧ {a | p.eval a = 0}.ncard ≤ p.natDegree) ∧
    (∀ [IsDomain R] (n : ℕ) (f g : R[X]), f.degree < n → g.degree < n →
      ∀ s : Finset R, s.card = n → (∀ a ∈ s, f.eval a = g.eval a) → f = g) ∧
    ∀ [IsDomain R] [Infinite R] (f g : R[X]), (∀ a, f.eval a = g.eval a) → f = g :=
  ⟨fun a => ⟨evalRingHom a, fun p => ⟨by rw [coe_evalRingHom, eval_eq_sum, Polynomial.sum_def], rfl⟩⟩,
    root_iff, fun _ hp => roots_card hp, fun _ _ _ hf hg s hs h => equal hf hg s hs h,
    fun _ _ h => equal_of_infinite h⟩

end Arche.Lessons.First.W6Polynomials.Roots

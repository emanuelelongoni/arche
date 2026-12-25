import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
# Unique factorisation by Euclid's lemma, and a set of numbers where it fails

A factorisation of `n` is a list of primes with product `n`; "equal up to order" is `List.Perm`.
Mathlib's unique factorisation is not used.
-/

namespace Arche.Lessons.First.W8Division.Factorisation

/-! ## The proof by Euclid's lemma -/

/-- Step 1. Every integer `n ≥ 1` is a product of primes. -/
theorem exists_factors (n : ℕ) (hn : 1 ≤ n) :
    ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_or_lt_of_le hn with h1 | h2
    · exact ⟨[], by simp, by simpa using h1⟩
    · -- a prime divisor `p`, and the smaller number `n / p`
      obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
      have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have hlt : k < p * k := by nlinarith [hp.two_le]
      obtain ⟨l, hl, hprod⟩ := ih k hlt hk
      exact ⟨p :: l, by simpa using ⟨hp, hl⟩, by simp [hprod]⟩

/-- No prime divides `1`: a list of primes with product `1` is empty. -/
theorem eq_nil_of_prod_eq_one {l : List ℕ} (hl : ∀ p ∈ l, p.Prime) (h : l.prod = 1) :
    l = [] := by
  rcases l with _ | ⟨p, l⟩
  · rfl
  · have hdvd : p ∣ 1 := h ▸ (by simp : p ∣ (p :: l).prod)
    exact absurd (Nat.dvd_one.mp hdvd) (hl p (by simp)).ne_one

/-- Step 2. Two lists of primes with the same product agree up to order. Induction on the length of
the first list; Euclid's lemma finds its prime in the second one, and both are shortened. -/
theorem unique : ∀ (ps qs : List ℕ), (∀ p ∈ ps, p.Prime) → (∀ q ∈ qs, q.Prime) →
    ps.prod = qs.prod → ps.Perm qs
  | [], qs, _, hq, h => by
      rw [eq_nil_of_prod_eq_one hq (by simpa using h.symm)]
  | p :: ps, qs, hp, hq, h => by
      have hpp : p.Prime := hp p (by simp)
      -- `p` divides the other product, so it divides some `q`
      have hdvd : p ∣ qs.prod := h ▸ (by simp : p ∣ (p :: ps).prod)
      obtain ⟨q, hqmem, hpq⟩ := (Prime.dvd_prod_iff hpp.prime).mp hdvd
      -- the only positive divisors of `q` are `1` and `q`
      have heq : p = q := ((Nat.dvd_prime (hq q hqmem)).mp hpq).resolve_left hpp.ne_one
      subst heq
      -- divide both products by `p`
      have hperm : qs.Perm (p :: qs.erase p) := List.perm_cons_erase hqmem
      have hprod : ps.prod = (qs.erase p).prod := by
        have h' : p * ps.prod = p * (qs.erase p).prod := by
          rw [← List.prod_cons, ← List.prod_cons, h, hperm.prod_eq]
        exact Nat.eq_of_mul_eq_mul_left hpp.pos h'
      have ih := unique ps (qs.erase p) (fun r hr => hp r (by simp [hr]))
        (fun r hr => hq r (List.mem_of_mem_erase hr)) hprod
      exact (ih.cons p).trans hperm.symm

/-- `grp.series.arithmetic-from-jordan-holder.proof-by-euclids-lemma`: every `n ≥ 1` is a product of
primes, and two such products have the same length and agree up to order. -/
theorem unique_factorisation (n : ℕ) (hn : 1 ≤ n) :
    (∃ ps : List ℕ, (∀ p ∈ ps, p.Prime) ∧ ps.prod = n) ∧
      ∀ ps qs : List ℕ, (∀ p ∈ ps, p.Prime) → (∀ q ∈ qs, q.Prime) → ps.prod = n → qs.prod = n →
        ps.length = qs.length ∧ ps.Perm qs :=
  ⟨exists_factors n hn, fun ps qs hp hq h h' =>
    have key := unique ps qs hp hq (h.trans h'.symm)
    ⟨key.length_eq, key⟩⟩

/-! ## A set of numbers without unique factorisation -/

/-- A set of positive integers that contains `1` and is closed under multiplication. -/
structure IsSystem (M : Set ℕ) : Prop where
  pos : ∀ m ∈ M, 0 < m
  one : 1 ∈ M
  mul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M

/-- `m ≠ 1` in `M` is indecomposable if it is not a product of two members of `M` other than `1`. -/
def Indecomposable (M : Set ℕ) (m : ℕ) : Prop :=
  m ∈ M ∧ m ≠ 1 ∧ ¬ ∃ a ∈ M, ∃ b ∈ M, a ≠ 1 ∧ b ≠ 1 ∧ m = a * b

/-- The claim of `nt.division.false-factorisation` for one set `M`: every member is a product of
indecomposable members, in only one way up to order. -/
def UniqueIn (M : Set ℕ) : Prop :=
  ∀ m ∈ M, (∃ l : List ℕ, (∀ a ∈ l, Indecomposable M a) ∧ l.prod = m) ∧
    ∀ l l' : List ℕ, (∀ a ∈ l, Indecomposable M a) → (∀ a ∈ l', Indecomposable M a) →
      l.prod = m → l'.prod = m → l.Perm l'

/-- The positive integers with remainder `1` on division by `4`. -/
def M : Set ℕ := {n | n % 4 = 1}

theorem M_mul_identity (s t : ℕ) : (4 * s + 1) * (4 * t + 1) = 4 * (4 * s * t + s + t) + 1 := by
  ring

theorem M_system : IsSystem M where
  pos m hm := by simp only [M, Set.mem_ofPred_eq] at hm; omega
  one := by simp [M]
  mul a ha b hb := by
    simp only [M, Set.mem_ofPred_eq] at *
    obtain ⟨s, rfl⟩ : ∃ s, a = 4 * s + 1 := ⟨a / 4, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, b = 4 * t + 1 := ⟨b / 4, by omega⟩
    rw [M_mul_identity]; omega

theorem divisors_nine : Nat.divisors 9 = {1, 3, 9} := by decide
theorem divisors_twentyone : Nat.divisors 21 = {1, 3, 7, 21} := by decide
theorem divisors_fortynine : Nat.divisors 49 = {1, 7, 49} := by decide

theorem three_notMem : 3 ∉ M := by simp [M]
theorem seven_notMem : 7 ∉ M := by simp [M]

/-- If the only divisors of `m` in `S` are `1` and `m`, then `m` is indecomposable in `S`. -/
theorem indecomposable_of_divisors {S : Set ℕ} {m : ℕ} (hm : m ∈ S) (h1 : 1 < m)
    (h : ∀ a ∈ Nat.divisors m, a ∈ S → a = 1 ∨ a = m) : Indecomposable S m := by
  refine ⟨hm, by omega, ?_⟩
  rintro ⟨a, ha, b, hb, ha1, hb1, hab⟩
  have := (h a (Nat.mem_divisors.mpr ⟨⟨b, hab⟩, by omega⟩) ha).resolve_left ha1
  subst this
  exact hb1 (Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) (by omega))

theorem nine_indecomposable : Indecomposable M 9 := by
  refine indecomposable_of_divisors (by simp [M]) (by norm_num) fun a ha haM => ?_
  rw [divisors_nine] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · simp
  · exact absurd haM three_notMem
  · simp

theorem twentyone_indecomposable : Indecomposable M 21 := by
  refine indecomposable_of_divisors (by simp [M]) (by norm_num) fun a ha haM => ?_
  rw [divisors_twentyone] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · simp
  · exact absurd haM three_notMem
  · exact absurd haM seven_notMem
  · simp

theorem fortynine_indecomposable : Indecomposable M 49 := by
  refine indecomposable_of_divisors (by simp [M]) (by norm_num) fun a ha haM => ?_
  rw [divisors_fortynine] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · simp
  · exact absurd haM seven_notMem
  · simp

/-- `441 = 9 · 49 = 21 · 21`: the factors of `441` are not determined. -/
theorem M_not_unique : ¬ UniqueIn M := by
  intro h
  have := (h 441 (by simp [M])).2 [9, 49] [21, 21]
    (by simpa using ⟨nine_indecomposable, fortynine_indecomposable⟩)
    (by simpa using twentyone_indecomposable) (by norm_num) (by norm_num)
  exact absurd (this.subset (by simp : 9 ∈ [9, 49])) (by norm_num)

/-- Euclid's lemma fails in `M`. -/
theorem M_euclid_fails :
    Indecomposable M 9 ∧ (∃ k ∈ M, 21 * 21 = 9 * k) ∧ ¬ 9 ∣ 21 :=
  ⟨nine_indecomposable, ⟨49, by simp [M], by norm_num⟩, by norm_num⟩

/-- The difference of two members of `M` is a multiple of `4` and not a member. -/
theorem M_difference {a b : ℕ} (ha : a ∈ M) (hb : b ∈ M) (hba : b ≤ a) :
    4 ∣ a - b ∧ a - b ∉ M := by
  simp only [M, Set.mem_ofPred_eq] at *
  omega

/-- Both products put together the primes `3, 3, 7, 7`. -/
theorem same_primes : (∀ p ∈ [3, 3, 7, 7], Nat.Prime p) ∧
    9 * 49 = (3 * 3) * (7 * 7) ∧ 21 * 21 = (3 * 7) * (3 * 7) ∧ [3, 3, 7, 7].prod = 441 := by
  norm_num

/-- `1` and the positive even numbers. -/
def E : Set ℕ := {n | n = 1 ∨ (0 < n ∧ 2 ∣ n)}

theorem E_system : IsSystem E where
  pos m hm := by rcases hm with rfl | h <;> omega
  one := Or.inl rfl
  mul a ha b hb := by
    rcases ha with rfl | ⟨ha, ha'⟩
    · simpa using hb
    · refine Or.inr ⟨Nat.mul_pos ha (E_pos hb), ha'.mul_right b⟩
where
  E_pos {b : ℕ} (hb : b ∈ E) : 0 < b := by rcases hb with rfl | h <;> omega

/-- A number that is even and not divisible by `4` is indecomposable in `E`. -/
theorem E_indecomposable {m : ℕ} (h2 : m % 4 = 2) : Indecomposable E m := by
  refine ⟨Or.inr ⟨by omega, by omega⟩, by omega, ?_⟩
  rintro ⟨a, ha, b, hb, ha1, hb1, rfl⟩
  obtain ⟨x, rfl⟩ := (ha.resolve_left ha1).2
  obtain ⟨y, rfl⟩ := (hb.resolve_left hb1).2
  have : 2 * x * (2 * y) = 4 * (x * y) := by ring
  omega

/-- `36 = 6 · 6 = 2 · 18` with `2`, `6`, `18` indecomposable in `E`. -/
theorem E_not_unique : (Indecomposable E 2 ∧ Indecomposable E 6 ∧ Indecomposable E 18) ∧
    36 = 6 * 6 ∧ 36 = 2 * 18 ∧ ¬ UniqueIn E := by
  have h2 : Indecomposable E 2 := E_indecomposable (by norm_num)
  have h6 : Indecomposable E 6 := E_indecomposable (by norm_num)
  have h18 : Indecomposable E 18 := E_indecomposable (by norm_num)
  refine ⟨⟨h2, h6, h18⟩, by norm_num, by norm_num, fun h => ?_⟩
  have := (h 36 (Or.inr (by norm_num))).2 [2, 18] [6, 6]
    (by simpa using ⟨h2, h18⟩) (by simpa using h6) (by norm_num) (by norm_num)
  exact absurd (this.subset (by simp : 2 ∈ [2, 18])) (by norm_num)

/-- What is true: every member is a product of indecomposable members, because a decomposition makes
the factors smaller. -/
theorem exists_indecomposables {S : Set ℕ} (hS : IsSystem S) (m : ℕ) (hm : m ∈ S) :
    ∃ l : List ℕ, (∀ a ∈ l, Indecomposable S a) ∧ l.prod = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h1 : m = 1
    · exact ⟨[], by simp, by simp [h1]⟩
    by_cases hi : Indecomposable S m
    · exact ⟨[m], by simpa using hi, by simp⟩
    · obtain ⟨a, ha, b, hb, ha1, hb1, rfl⟩ : ∃ a ∈ S, ∃ b ∈ S, a ≠ 1 ∧ b ≠ 1 ∧ m = a * b := by
        by_contra h
        exact hi ⟨hm, h1, h⟩
      have ha0 := hS.pos a ha
      have hb0 := hS.pos b hb
      obtain ⟨l, hl, hlp⟩ := ih a (by nlinarith [show 2 ≤ b by omega]) ha
      obtain ⟨l', hl', hlp'⟩ := ih b (by nlinarith [show 2 ≤ a by omega]) hb
      refine ⟨l ++ l', fun x hx => ?_, by simp [hlp, hlp']⟩
      rcases List.mem_append.mp hx with h | h
      exacts [hl x h, hl' x h]

/-- If `S` contains all positive divisors of its members, its indecomposable members are its
primes. -/
theorem indecomposable_iff_prime {S : Set ℕ} (hS : IsSystem S)
    (hdiv : ∀ m ∈ S, ∀ d, d ∣ m → d ∈ S) (m : ℕ) : Indecomposable S m ↔ m ∈ S ∧ m.Prime := by
  constructor
  · rintro ⟨hm, h1, h⟩
    have h0 := hS.pos m hm
    refine ⟨hm, Nat.prime_def.mpr ⟨by omega, fun d hd => ?_⟩⟩
    obtain ⟨k, hk⟩ := hd
    by_contra hne
    push Not at hne
    refine h ⟨d, hdiv m hm d ⟨k, hk⟩, k, hdiv m hm k ⟨d, by rw [hk, mul_comm]⟩, hne.1, ?_, hk⟩
    rintro rfl
    exact hne.2 (by simpa using hk.symm)
  · rintro ⟨hm, hp⟩
    refine ⟨hm, hp.ne_one, ?_⟩
    rintro ⟨a, -, b, -, ha1, hb1, rfl⟩
    exact Nat.not_prime_mul ha1 hb1 hp

/-- Then the factorisation in `S` is unique. -/
theorem unique_of_divisor_closed {S : Set ℕ} (hS : IsSystem S)
    (hdiv : ∀ m ∈ S, ∀ d, d ∣ m → d ∈ S) : UniqueIn S := fun m hm =>
  ⟨exists_indecomposables hS m hm, fun l l' hl hl' h h' =>
    unique l l' (fun a ha => ((indecomposable_iff_prime hS hdiv a).mp (hl a ha)).2)
      (fun a ha => ((indecomposable_iff_prime hS hdiv a).mp (hl' a ha)).2) (h.trans h'.symm)⟩

/-- `nt.division.false-factorisation.witness`: `M` is a system in which `9, 21, 49` are
indecomposable and `441 = 9 · 49 = 21 · 21`, so the claim is false. -/
theorem false_factorisation :
    IsSystem M ∧ Indecomposable M 9 ∧ Indecomposable M 21 ∧ Indecomposable M 49 ∧
      441 = 9 * 49 ∧ 441 = 21 * 21 ∧ ¬ UniqueIn M ∧ ¬ ∀ S : Set ℕ, IsSystem S → UniqueIn S :=
  ⟨M_system, nine_indecomposable, twentyone_indecomposable, fortynine_indecomposable,
    by norm_num, by norm_num, M_not_unique, fun h => M_not_unique (h M M_system)⟩

end Arche.Lessons.First.W8Division.Factorisation

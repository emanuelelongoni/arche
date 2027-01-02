import Arche.Lessons.Next.N13Procedures.Reducible

namespace Arche.Lessons.Next.N13Procedures.OpenQuestion
open Arche.Lessons.Undecidable.Universal Arche.Lessons.Undecidable.Halting
open Reducible

/-- The program that ignores its input and tests `0, 1, 2, …` until a test fails. -/
def search (c : ℕ → Bool) (_ : ℕ) : Part ℕ := Nat.rfind fun n => Part.some (!(c n))

theorem search_partrec {c : ℕ → Bool} (hc : Computable c) : Partrec (search c) :=
  Partrec.rfind (Computable.partrec (Primrec.not.to_comp.comp (hc.comp Computable.snd)))

/-- It stops at the first number that fails, and it stops only if there is one. Each single test
comes to an end, since `c` is total. -/
theorem search_dom (c : ℕ → Bool) (x : ℕ) : (search c x).Dom ↔ ∃ n, c n = false := by
  refine Nat.rfind_dom.trans ?_
  constructor
  · rintro ⟨n, hn, _⟩
    exact ⟨n, by simpa using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simp [hn], fun _ => trivial⟩

theorem search_mem (c : ℕ → Bool) (x n : ℕ) :
    n ∈ search c x ↔ c n = false ∧ ∀ m < n, c m = true := by
  refine Nat.mem_rfind.trans ?_
  simp

/-- For a decidable `P` one number `e` of a program does this. The value is the first `n` that is
not in `P`. -/
theorem search_number {P : Set ℕ} (hP : DecSet P) :
    ∃ e, ∀ x, ((φ e x).Dom ↔ ∃ n, n ∉ P) ∧
      ∀ n, n ∈ φ e x ↔ n ∉ P ∧ ∀ m < n, m ∈ P := by
  obtain ⟨c, hc, H⟩ := decSet_iff.mp hP
  obtain ⟨e, he⟩ := indexOfPart (search_partrec hc)
  refine ⟨e, fun x => ⟨?_, fun n => ?_⟩⟩
  · rw [he, search_dom]; simp [H]
  · rw [he, search_mem]; simp [H]

/-! ### The conjecture -/

/-- `2n+4` is a sum of two prime numbers. -/
def goldbach : Set ℕ := {n | ∃ p q, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 4}

theorem prime_test (p : ℕ) : p.Prime ↔ 2 ≤ p ∧ ∀ m < p, m < 2 ∨ p % m ≠ 0 := by
  rw [Nat.prime_def_lt']
  refine and_congr_right fun _ => ⟨fun h m hm => ?_, fun h m h2 hm hd => ?_⟩
  · by_cases h2 : m < 2
    · exact Or.inl h2
    · exact Or.inr fun h0 => h m (not_lt.mp h2) hm (Nat.dvd_of_mod_eq_zero h0)
  · rcases h m hm with h' | h'
    · omega
    · exact h' (Nat.mod_eq_zero_of_dvd hd)

theorem prime_primrec : PrimrecPred Nat.Prime := by
  have hR : PrimrecRel fun m p : ℕ => m < 2 ∨ p % m ≠ 0 :=
    (Primrec.nat_lt.comp Primrec.fst (Primrec.const 2)).or
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).not
  have h := (Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (hR.forall_lt.comp Primrec.id Primrec.id)
  exact h.of_eq fun p => (prime_test p).symm

/-- There are only finitely many pairs to try. -/
theorem goldbach_bounded (n : ℕ) : n ∈ goldbach ↔
    ∃ p < 2 * n + 5, ∃ q < 2 * n + 5, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 4 := by
  constructor
  · rintro ⟨p, q, hp, hq, h⟩
    exact ⟨p, by omega, q, by omega, hp, hq, h⟩
  · rintro ⟨p, _, q, _, h⟩
    exact ⟨p, q, h⟩

theorem goldbach_dec : DecSet goldbach := by
  have hin : PrimrecRel fun (q : ℕ) (a : ℕ × ℕ) =>
      a.1.Prime ∧ q.Prime ∧ a.1 + q = 2 * a.2 + 4 := by
    have hp : Primrec fun x : ℕ × (ℕ × ℕ) => x.2.1 := Primrec.fst.comp Primrec.snd
    have hn : Primrec fun x : ℕ × (ℕ × ℕ) => x.2.2 := Primrec.snd.comp Primrec.snd
    exact (prime_primrec.comp hp).and ((prime_primrec.comp Primrec.fst).and
      (Primrec.eq.comp (Primrec.nat_add.comp hp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hn) (Primrec.const 4))))
  have hb : Primrec fun n : ℕ => 2 * n + 5 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 5)
  have hq : PrimrecRel fun (p : ℕ) (n : ℕ) =>
      ∃ q < 2 * n + 5, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 4 := by
    have h' : PrimrecRel fun (b : ℕ) (a : ℕ × ℕ) =>
        ∃ q < b, a.1.Prime ∧ q.Prime ∧ a.1 + q = 2 * a.2 + 4 := by
      have hl := hin.exists_mem_list.comp (f := fun x : ℕ × (ℕ × ℕ) => List.range x.1)
        (g := fun x => x.2) (Primrec.list_range.comp Primrec.fst) Primrec.snd
      exact hl.of_eq fun x => by simp
    exact h'.comp (f := fun a : ℕ × ℕ => 2 * a.2 + 5) (g := fun a => a)
      (hb.comp Primrec.snd) Primrec.id
  have h : PrimrecPred fun n : ℕ =>
      ∃ p < 2 * n + 5, ∃ q < 2 * n + 5, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 4 :=
    hq.exists_lt.comp (g := fun n => n) hb Primrec.id
  obtain ⟨_, h'⟩ := h.of_eq fun n => (goldbach_bounded n).symm
  exact ⟨_, h'.to_comp⟩

/-- Goldbach's conjecture: every even number from `4` on is a sum of two prime numbers. -/
def Goldbach : Prop := ∀ m, 4 ≤ m → Even m → ∃ p q, p.Prime ∧ q.Prime ∧ p + q = m

theorem goldbach_iff : Goldbach ↔ goldbach = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  constructor
  · intro h n
    exact h (2 * n + 4) (by omega) ⟨n + 2, by omega⟩
  · rintro h m hm ⟨k, rfl⟩
    obtain ⟨p, q, hp, hq, e⟩ := h (k - 2)
    exact ⟨p, q, hp, hq, by omega⟩

/-- logic.procedures.eg-open-question. The search for a counterexample to a decidable `P`, the case
of Goldbach's conjecture, and what a program for the general question would give. -/
theorem open_question :
    (∀ P : Set ℕ, DecSet P → ∃ e, ∀ x,
      ((φ e x).Dom ↔ ∃ n, n ∉ P) ∧ (¬ (φ e x).Dom ↔ P = Set.univ) ∧
      ∀ n, n ∈ φ e x ↔ n ∉ P ∧ ∀ m < n, m ∈ P) ∧
    DecSet goldbach ∧ (Goldbach ↔ goldbach = Set.univ) ∧
    (∃ e, ∀ x, Goldbach ↔ ¬ (φ e x).Dom) ∧
    (∀ d : ℕ → ℕ → Bool, (∀ e x, d e x = true ↔ (φ e x).Dom) →
      ∀ P : Set ℕ, DecSet P → ∃ e, P = Set.univ ↔ d e 0 = false) ∧
    ¬ ∃ d : ℕ → ℕ → Bool, Computable₂ d ∧ ∀ e x, d e x = true ↔ (φ e x).Dom := by
  have never : ∀ P : Set ℕ, DecSet P → ∃ e, ∀ x,
      ((φ e x).Dom ↔ ∃ n, n ∉ P) ∧ (¬ (φ e x).Dom ↔ P = Set.univ) ∧
      ∀ n, n ∈ φ e x ↔ n ∉ P ∧ ∀ m < n, m ∈ P := by
    intro P hP
    obtain ⟨e, he⟩ := search_number hP
    refine ⟨e, fun x => ⟨(he x).1, ?_, (he x).2⟩⟩
    rw [(he x).1, Set.eq_univ_iff_forall]
    push Not
    rfl
  refine ⟨never, goldbach_dec, goldbach_iff, ?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := never goldbach goldbach_dec
    exact ⟨e, fun x => goldbach_iff.trans (he x).2.1.symm⟩
  · intro d hd P hP
    obtain ⟨e, he⟩ := never P hP
    refine ⟨e, (he 0).2.1.symm.trans ?_⟩
    rw [← hd, Bool.not_eq_true]
  · rintro ⟨d, hc, hd⟩
    exact general (ComputablePred.computable_iff.mpr
      ⟨fun p => d p.1 p.2, hc, funext fun p => propext (hd p.1 p.2).symm⟩)

end Arche.Lessons.Next.N13Procedures.OpenQuestion

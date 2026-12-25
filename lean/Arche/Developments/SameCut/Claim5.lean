import Arche.Lessons.First.W9Series.Labelled
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.SameCut.Claim5

open Finset PowerSeries Arche.Lessons.First.W9Series.Labelled

/-!
Certificate for the claim `m5` of `dev.comb.paths.objects.same-cut`: what the assignments of the
inquiry, `library/inquiries/series-memory.yaml`, assert.

A result of a race on a finite set `N` is a list of non-empty sets, any two of them disjoint, with
the union `N`: the first set of the list holds those who came in first, and so on. A way to write
`n` as a sum in a given order is a list of positive whole numbers with the sum `n`.
-/

/-- The results of a race of the elements of `N`: lists of non-empty disjoint sets with the
union `N`. -/
abbrev Race {α : Type*} (N : Finset α) : Type _ :=
  {l : List (Finset α) // (∀ s ∈ l, s.Nonempty) ∧ l.Pairwise Disjoint ∧
    ∀ x, x ∈ N ↔ ∃ s ∈ l, x ∈ s}

/-- The number `r_n` of results of a race of the people `1, ..., n`. -/
noncomputable def r (n : ℕ) : ℕ := Nat.card (Race (Icc 1 n))

/-- The ways to write `n` as a sum of positive whole numbers in a given order. -/
abbrev Sums (n : ℕ) : Type := {l : List ℕ // (∀ k ∈ l, 0 < k) ∧ l.sum = n}

/-- The number of pairs of faces with the sum `s`, for two dice with four faces. -/
def rolls (a b : Fin 4 → ℕ) (s : ℕ) : ℕ := #{p : Fin 4 × Fin 4 | a p.1 + b p.2 = s}

section Races

variable {α : Type*} [DecidableEq α]

/-- Put those who are not in `K` in front of a result for `K`. -/
def front {N : Finset α} (p : Σ K : {K // K ∈ N.ssubsets}, Race K.1) : Race N :=
  ⟨(N \ p.1.1) :: p.2.1, by
    obtain ⟨⟨K, hK⟩, l, h1, h2, h3⟩ := p
    have hK := mem_ssubsets.mp hK
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun s hs => ?_, h2⟩, fun x => ?_⟩
    · simpa using ⟨sdiff_nonempty.mpr hK.2, h1⟩
    · exact disjoint_left.mpr fun x hx hxs => (mem_sdiff.mp hx).2 ((h3 x).mpr ⟨s, hs, hxs⟩)
    · simp only [List.mem_cons, exists_eq_or_imp, ← h3, mem_sdiff]
      have := @hK.1 x
      tauto⟩

/-- A race of at least one person has a first group, and the others run a race of their own. -/
lemma front_bijective {N : Finset α} (hN : N.Nonempty) : Function.Bijective (front (N := N)) := by
  constructor
  · rintro ⟨⟨K, hK⟩, l, h1, h2, h3⟩ ⟨⟨K', hK'⟩, l', h1', h2', h3'⟩ h
    obtain rfl : l = l' := (List.cons.inj (congrArg Subtype.val h)).2
    obtain rfl : K = K' := by ext x; rw [h3, h3']
    rfl
  · rintro ⟨l, h1, h2, h3⟩
    rcases l with _ | ⟨s, l⟩
    · obtain ⟨x, hx⟩ := hN
      simpa using (h3 x).mp hx
    · have hs : s ⊆ N := fun x hx => (h3 x).mpr ⟨s, by simp, hx⟩
      obtain ⟨d, h2⟩ := List.pairwise_cons.mp h2
      refine ⟨⟨⟨N \ s, mem_ssubsets.mpr (sdiff_ssubset hs (h1 s (by simp)))⟩, l,
        fun t ht => h1 t (by simp [ht]), h2, fun x => ?_⟩, Subtype.ext ?_⟩
      · simp only [mem_sdiff, h3, List.mem_cons, exists_eq_or_imp]
        constructor
        · tauto
        · rintro ⟨t, ht, hx⟩
          exact ⟨.inr ⟨t, ht, hx⟩, disjoint_right.mp (d t ht) hx⟩
      · simp [front, inter_eq_right.mpr hs]

/-- The numbers with `g 0 = 1` and `g n = ∑ binom(n, k) g k` over `k < n`. -/
def g (n : ℕ) : ℕ := if n = 0 then 1 else ∑ k : Fin n, n.choose k * g k

/-- There are finitely many results, and their number depends only on the number of people. -/
lemma race (n : ℕ) : ∀ N : Finset α, #N = n → Finite (Race N) ∧ Nat.card (Race N) = g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro N rfl
    rcases N.eq_empty_or_nonempty with rfl | hN
    · have : Unique (Race (∅ : Finset α)) :=
        ⟨⟨⟨[], by simp⟩⟩, fun ⟨l, h1, _, h3⟩ => Subtype.ext <|
          List.eq_nil_iff_forall_not_mem.mpr fun s hs => by
            obtain ⟨x, hx⟩ := h1 s hs
            simpa using (h3 x).mpr ⟨s, hs, hx⟩⟩
      exact ⟨inferInstance, by rw [Nat.card_unique, g]; simp⟩
    · have small (K : {K // K ∈ N.ssubsets}) := ih _ (card_lt_card (mem_ssubsets.mp K.2)) K.1 rfl
      have (K : {K // K ∈ N.ssubsets}) : Finite (Race K.1) := (small K).1
      let e := Equiv.ofBijective _ (front_bijective hN)
      refine ⟨Finite.of_equiv _ e, ?_⟩
      have total := sum_powerset_apply_card g (x := N)
      rw [← add_sum_erase _ _ (mem_powerset_self N), sum_range_succ, Nat.choose_self, one_smul,
        add_comm, Nat.add_right_cancel_iff] at total
      rw [← Nat.card_congr e, Nat.card_sigma, sum_congr rfl fun K _ => (small K).2,
        sum_coe_sort N.ssubsets fun K => g #K, g, ite_eq_right hN.card_pos.ne',
        Fin.sum_univ_eq_sum_range fun k => (#N).choose k * g k]
      exact total

end Races

lemma r_eq (n : ℕ) : r n = g n := (race n (Icc 1 n) (by simp)).2

/-- The recursion says that the product with `2 - exp` is `1`. -/
lemma series_eq : (mk fun n => (r n : ℚ) / n.factorial) * (2 - exp ℚ) = 1 := by
  have h : (mk fun n => (r n : ℚ) / n.factorial) = egf fun n => (g n : ℚ) := by
    ext n
    rw [coeff_mk, coeff_egf, r_eq]
    simp [div_eq_mul_inv]
  have key : egf (fun n => (g n : ℚ)) * exp ℚ = 2 * egf (fun n => (g n : ℚ)) - 1 := by
    rw [exp_eq_egf, egf_mul]
    refine (eq_egf fun n => ?_).symm
    have two : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat _ 2).symm
    rw [map_sub, two, coeff_C_mul, mul_sub, mul_left_comm, fact_mul_coeff, sum_range_succ,
      coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num [g]
    · have : (g n : ℚ) = ∑ k ∈ range n, (n.choose k : ℚ) * g k := by
        rw [g, ite_eq_right hn.ne', Fin.sum_univ_eq_sum_range fun k => n.choose k * g k]
        push_cast
        rfl
      simp only [mul_one, Nat.choose_self, Nat.cast_one, one_mul, ite_eq_right hn.ne', mul_zero]
      linarith
  rw [h, mul_sub, key]
  ring

/-- A list of positive numbers with the sum `n` is a composition of `n` in Mathlib's sense. -/
def sums (n : ℕ) : Composition n ≃ Sums n where
  toFun c := ⟨c.blocks, fun _ h => c.blocks_pos h, c.blocks_sum⟩
  invFun l := ⟨l.1, fun {_} h => l.2.1 _ h, l.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The claim `m5`. -/
theorem certificate :
    -- the squares of the Fibonacci numbers: the first seven, and the rule
    ((List.range 7).map (fun n => Nat.fib n ^ 2) = [0, 1, 1, 4, 9, 25, 64] ∧
      ∀ n ≥ 3, (Nat.fib n ^ 2 : ℤ) =
        2 * Nat.fib (n - 1) ^ 2 + 2 * Nat.fib (n - 2) ^ 2 - Nat.fib (n - 3) ^ 2) ∧
    -- the dice with four faces: every sum occurs as often as with two ordinary ones
    (∀ s, rolls ![1, 2, 2, 3] ![1, 3, 3, 5] s = rolls ![1, 2, 3, 4] ![1, 2, 3, 4] s) ∧
    -- finitely many results of a race, and only the number of people counts
    (∀ {α : Type*} (N : Finset α), Finite (Race N) ∧ Nat.card (Race N) = r #N) ∧
    -- the series of the races
    (mk fun n => (r n : ℚ) / n.factorial) * (2 - exp ℚ) = 1 ∧
    -- the first numbers
    (r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 3 ∧ r 3 = 13 ∧ r 4 = 75) ∧
    -- the sums of positive numbers in a given order
    ∀ n ≥ 1, Finite (Sums n) ∧ Nat.card (Sums n) = 2 ^ (n - 1) := by
  classical
  refine ⟨⟨by decide, fun n hn => ?_⟩, fun s => ?_, fun N => ?_, series_eq, ?_, fun n _ => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have a : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have b : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, Nat.add_sub_cancel, a, b]
    push_cast
    ring
  · by_cases h : s < 9
    · interval_cases s <;> decide
    · have none (a b : Fin 4 → ℕ) (hab : ∀ i j, a i + b j ≤ 8) : rolls a b s = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p _ => by have := hab p.1 p.2; omega)
      rw [none _ _ (by decide), none _ _ (by decide)]
  · rw [r_eq]
    exact race _ N rfl
  · simp only [r_eq]
    have g0 : g 0 = 1 := by rw [g]; rfl
    have g1 : g 1 = 1 := by rw [g]; simp [g0]
    have g2 : g 2 = 3 := by rw [g]; simp [Fin.sum_univ_succ, g0, g1]
    have g3 : g 3 = 13 := by rw [g]; simp [Fin.sum_univ_succ, g0, g1, g2, Nat.choose]
    have g4 : g 4 = 75 := by rw [g]; simp [Fin.sum_univ_succ, g0, g1, g2, g3, Nat.choose]
    exact ⟨g0, g1, g2, g3, g4⟩
  · exact ⟨Finite.of_equiv _ (sums n), by
      rw [← Nat.card_congr (sums n), Nat.card_eq_fintype_card, composition_card]⟩

end Arche.Developments.SameCut.Claim5

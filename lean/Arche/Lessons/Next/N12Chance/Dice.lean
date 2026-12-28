import Mathlib
import Arche.Lessons.Next.N12Chance.Symmetry

/-! Three dice, two coins, and three dice in a circle. -/

noncomputable section
namespace Arche.Lessons.Next.N12Chance.Dice
open Finset Arche.Lessons.FiniteChance.Space MulAction
open Arche.Lessons.Next.N12Chance.Symmetry
open scoped Pointwise

/-- If all outcomes have the weight `c`, then an event has the chance `c` times its size. -/
lemma count {Ω : Type} [Fintype Ω] {p : Law Ω} {c : ℝ} (h : ∀ i, p.w i = c)
    (A : Ω → Prop) [DecidablePred A] : P p A = #{i | A i} * c := by
  rw [prob, sum_congr rfl fun i _ => h i, sum_const, nsmul_eq_mul]
  congr!

/-- If each of several things can be moved by itself from every state to every other, then
together they can be moved from every family of states to every other. -/
instance each {n : ℕ} {H S : Type} [Group H] [MulAction H S] [IsPretransitive H S] :
    IsPretransitive (Fin n → H) (Fin n → S) where
  exists_smul_eq a b := by
    choose g hg using fun i => exists_smul_eq H (a i) (b i)
    exact ⟨g, funext hg⟩

/-! ### Nine and ten with three dice -/

/-- An outcome gives the side of each die. The side `i` carries the number `i + 1`. -/
abbrev Triple := Fin 3 → Fin 6

def total (t : Triple) : ℕ := ∑ i, ((t i : ℕ) + 1)

/-- The list of the three numbers, without the colours. -/
def list (t : Triple) : Multiset ℕ := univ.val.map fun i => (t i : ℕ) + 1

/-- The lists of three numbers from one to six with a given sum, in increasing order. -/
def ways (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 6 ×ˢ Icc 1 6 ×ˢ Icc 1 6).filter
    fun a => a.1 ≤ a.2.1 ∧ a.2.1 ≤ a.2.2 ∧ a.1 + a.2.1 + a.2.2 = n

/-- Both sums can be written in six ways. -/
theorem six_ways :
    ways 9 = {(1,2,6), (1,3,5), (1,4,4), (2,2,5), (2,3,4), (3,3,3)} ∧
    ways 10 = {(1,3,6), (1,4,5), (2,2,6), (2,3,5), (2,4,4), (3,3,4)} ∧
    #(ways 9) = 6 ∧ #(ways 10) = 6 := by decide +kernel

/-- The number of triples with a given list. -/
def arrangements (a : ℕ × ℕ × ℕ) : ℕ := #{t : Triple | list t = {a.1, a.2.1, a.2.2}}

/-- Six triples for three different numbers, three for two equal ones, one for three equal ones. -/
theorem arrange : ∀ a ∈ (Icc 1 6 ×ˢ Icc 1 6 ×ˢ Icc 1 6 : Finset (ℕ × ℕ × ℕ)),
    arrangements a = if a.1 = a.2.1 ∧ a.2.1 = a.2.2 then 1
      else if a.1 = a.2.1 ∨ a.2.1 = a.2.2 ∨ a.1 = a.2.2 then 3 else 6 := by decide +kernel

theorem sums : #{t : Triple | total t = 9} = ∑ a ∈ ways 9, arrangements a ∧
    ∑ a ∈ ways 9, arrangements a = 25 ∧
    #{t : Triple | total t = 10} = ∑ a ∈ ways 10, arrangements a ∧
    ∑ a ∈ ways 10, arrangements a = 27 := by decide +kernel

section
variable (H : Type) [Group H] [MulAction H (Fin 6)] [IsPretransitive H (Fin 6)]

/-- Each triple has the chance `1/216`. -/
theorem triple_weight {p : Law Triple} (h : Invariant (Fin 3 → H) p) (t : Triple) :
    p.w t = 1 / 216 := by
  rw [equal_weights h t]
  norm_num [Fintype.card_fin]

/-- A turn of the red die alone does nothing definite to a list: it can carry two triples with
one list to triples with different lists. -/
theorem no_action : ∃ (g : H) (s t : Triple), list s = {1, 4, 4} ∧ list t = {1, 4, 4} ∧
    list ((Pi.mulSingle 0 g : Fin 3 → H) • s) ≠ list ((Pi.mulSingle 0 g : Fin 3 → H) • t) := by
  obtain ⟨g, hg⟩ := exists_smul_eq H (0 : Fin 6) 3
  refine ⟨g, ![0,3,3], ![3,0,3], by decide +kernel, by decide +kernel, ?_⟩
  have a : (Pi.mulSingle 0 g : Fin 3 → H) • (![0,3,3] : Triple) = ![3,3,3] := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply', hg]
  have b : (Pi.mulSingle 0 g : Fin 3 → H) • (![3,0,3] : Triple) = ![g • 3,0,3] := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply']
  rw [a, b]
  generalize g • (3 : Fin 6) = x
  revert x
  decide +kernel

/-- prob.chance.eg-three-dice. The turns of one die form any group `H` that acts on the six sides
and carries each side to every other. The three dice are turned separately. -/
theorem three_dice {p : Law Triple} (h : Invariant (Fin 3 → H) p) :
    (ways 9 = {(1,2,6), (1,3,5), (1,4,4), (2,2,5), (2,3,4), (3,3,3)} ∧
      ways 10 = {(1,3,6), (1,4,5), (2,2,6), (2,3,5), (2,4,4), (3,3,4)} ∧
      #(ways 9) = 6 ∧ #(ways 10) = 6) ∧
    (∀ t, p.w t = 1 / 216) ∧
    P p (fun t => total t = 9) = 25 / 216 ∧
    P p (fun t => total t = 10) = 27 / 216 ∧
    P p (fun t => list t = {1, 4, 4}) = 3 * P p (fun t => list t = {3, 3, 3}) ∧
    0 < P p (fun t => list t = {3, 3, 3}) ∧
    ∃ (g : H) (s t : Triple), list s = {1, 4, 4} ∧ list t = {1, 4, 4} ∧
      list ((Pi.mulSingle 0 g : Fin 3 → H) • s) ≠ list ((Pi.mulSingle 0 g : Fin 3 → H) • t) := by
  have w := triple_weight H h
  have a : #{t : Triple | list t = {1, 4, 4}} = 3 := by decide +kernel
  have b : #{t : Triple | list t = {3, 3, 3}} = 1 := by decide +kernel
  refine ⟨six_ways, w, ?_, ?_, ?_, ?_, no_action H⟩
  · rw [count w, sums.1, sums.2.1]; norm_num
  · rw [count w, sums.2.2.1, sums.2.2.2]; norm_num
  · rw [count w, count w, a, b]; norm_num
  · rw [count w, b]; norm_num

end

/-! ### Two tosses of a coin -/

/-- `true` is heads. The group `Perm Bool` consists of the identity and the exchange. -/
abbrev Tosses := Fin 2 → Bool

def heads (t : Tosses) : ℕ := #{i | t i = true}

instance : IsPretransitive (Equiv.Perm Bool) Bool where
  exists_smul_eq a b := ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩

/-- The claim: a random variable with exactly `n ≥ 1` values, each with positive probability,
takes each of them with the probability `1/n`. -/
def Claim : Prop := ∀ (Ω S : Type) [Fintype Ω] [DecidableEq S] (p : Law Ω) (X : Ω → S) (n : ℕ),
  1 ≤ n → #(univ.image X) = n → (∀ s ∈ univ.image X, 0 < P p (fun i => X i = s)) →
  ∀ s ∈ univ.image X, P p (fun i => X i = s) = 1 / n

lemma toss_weight {p : Law Tosses} (h : Invariant (Fin 2 → Equiv.Perm Bool) p) (t : Tosses) :
    p.w t = 1 / 4 := by
  rw [equal_weights h t]
  norm_num

lemma toss_values {p : Law Tosses} (h : Invariant (Fin 2 → Equiv.Perm Bool) p) :
    P p (fun t => heads t = 0) = 1 / 4 ∧ P p (fun t => heads t = 1) = 1 / 2 ∧
    P p (fun t => heads t = 2) = 1 / 4 := by
  have w := toss_weight h
  have a : #{t : Tosses | heads t = 0} = 1 := by decide +kernel
  have b : #{t : Tosses | heads t = 1} = 2 := by decide +kernel
  have c : #{t : Tosses | heads t = 2} = 1 := by decide +kernel
  rw [count w, count w, count w, a, b, c]
  norm_num

/-- prob.chance.false-equal-cases.witness. The probability of two tosses that does not change if
heads and tails are exchanged in one of them, the law of the number of heads, and the failure of
the claim. -/
theorem heads_not_thirds :
    (∃ p : Law Tosses, Invariant (Fin 2 → Equiv.Perm Bool) p) ∧
    (∀ p : Law Tosses, Invariant (Fin 2 → Equiv.Perm Bool) p →
      (∀ t, p.w t = 1 / 4) ∧ univ.image heads = {0, 1, 2} ∧
      (P p (fun t => heads t = 0) = 1 / 4 ∧ P p (fun t => heads t = 1) = 1 / 2 ∧
        P p (fun t => heads t = 2) = 1 / 4) ∧
      ∀ k ∈ univ.image heads, P p (fun t => heads t = k) ≠ 1 / 3) ∧
    ¬ Claim := by
  have im : univ.image heads = {0, 1, 2} := by decide +kernel
  have third (p : Law Tosses) (h : Invariant (Fin 2 → Equiv.Perm Bool) p) :
      ∀ k ∈ univ.image heads, P p (fun t => heads t = k) ≠ 1 / 3 := by
    obtain ⟨a, b, c⟩ := toss_values h
    simp only [im, mem_insert, mem_singleton]
    rintro k (rfl | rfl | rfl)
    · rw [a]; norm_num
    · rw [b]; norm_num
    · rw [c]; norm_num
  have u : Invariant (Fin 2 → Equiv.Perm Bool) (uniform Tosses) := uniform_invariant
  refine ⟨⟨_, u⟩, fun p h => ⟨toss_weight h, im, toss_values h, third p h⟩, fun claim => ?_⟩
  obtain ⟨a, b, c⟩ := toss_values u
  refine third _ u 0 (by simp [im]) ?_
  have k := claim Tosses ℕ (uniform Tosses) heads 3 (by norm_num) (by rw [im]; rfl) ?_ 0
    (by simp [im])
  · exact_mod_cast k
  · simp only [im, mem_insert, mem_singleton]
    rintro k (rfl | rfl | rfl)
    · rw [a]; norm_num
    · rw [b]; norm_num
    · rw [c]; norm_num

/-- The section "What is true", first sentence: `n` results that symmetries carry to one another
have the probability `1/n` each. -/
theorem equal_results {G Ω S : Type} [Group G] [Fintype Ω] [MulAction G Ω] [Fintype S]
    {p : Law Ω} (h : Invariant G p) (X : Ω → S)
    (carry : ∀ s t, ∃ g : G, ∀ i, X (g • i) = t ↔ X i = s) (s : S) :
    P p (fun i => X i = s) = 1 / Fintype.card S := by
  classical
  have same (t : S) : P p (fun i => X i = t) = P p (fun i => X i = s) := by
    obtain ⟨g, hg⟩ := carry s t
    have k := h g {i | X i = s}
    have e : (fun i => i ∈ g • {i | X i = s}) = fun i => X i = t := by
      funext i
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq, ← hg, smul_inv_smul]
    rw [e] at k
    exact k
  have one : ∑ t, P p (fun i => X i = t) = 1 := by
    rw [← p.total, ← sum_fiberwise univ X p.w]
    exact sum_congr rfl fun t _ => by rw [prob]
  rw [sum_congr rfl fun t _ => same t, sum_const, nsmul_eq_mul, card_univ] at one
  have nz : (Fintype.card S : ℝ) ≠ 0 := fun z => by simp [z] at one
  rw [eq_div_iff nz, mul_comm, one]

/-- The section "What is true", second sentence: no permutation of the outcomes carries
"one head" to "two heads". -/
theorem no_symmetry (g : Equiv.Perm Tosses) :
    ({t | heads t = 1} : Finset Tosses).map g.toEmbedding ≠
      ({t | heads t = 2} : Finset Tosses) := by
  intro h
  have k := congrArg card h
  rw [card_map] at k
  revert k
  decide +kernel

/-! ### Three dice in a circle -/

/-- The numbers on the six sides of the dice `A = 0`, `B = 1` and `C = 2`. -/
def number : Fin 3 → Fin 6 → ℕ :=
  ![![2,2,4,4,9,9], ![1,1,6,6,8,8], ![3,3,5,5,7,7]]

/-- The `36` pairs of sides are equally likely. -/
def pair : Law (Fin 6 × Fin 6) := uniform _

/-- The chance that the die `i` wins against the die `j`. -/
def wins (i j : Fin 3) : ℝ := P pair fun s => number j s.2 < number i s.1

lemma pair_weight (s) : pair.w s = 1 / 36 := by norm_num [pair, uniform]

/-- The pairs of numbers for which `i` wins against `j`. -/
def winning (i j : Fin 3) : Finset (ℕ × ℕ) :=
  (univ.image (number i) ×ˢ univ.image (number j)).filter fun a => a.2 < a.1

/-- Each pair of numbers has the chance `1/9`. -/
lemma ninth (i j : Fin 3) :
    #(univ.image (number i) ×ˢ univ.image (number j)) = 9 ∧
    ∀ a ∈ univ.image (number i) ×ˢ univ.image (number j),
      P pair (fun s => number i s.1 = a.1 ∧ number j s.2 = a.2) = 1 / 9 := by
  have k : ∀ i j, #(univ.image (number i) ×ˢ univ.image (number j)) = 9 ∧
      ∀ a ∈ univ.image (number i) ×ˢ univ.image (number j),
      #{s : Fin 6 × Fin 6 | number i s.1 = a.1 ∧ number j s.2 = a.2} = 4 := by decide +kernel
  refine ⟨(k i j).1, fun a ha => ?_⟩
  rw [count pair_weight, (k i j).2 a ha]
  norm_num

/-- So the chance to win is the number of winning pairs times `1/9`. -/
lemma wins_eq (i j : Fin 3) : wins i j = #(winning i j) * (1 / 9) := by
  have k : ∀ i j, #{s : Fin 6 × Fin 6 | number j s.2 < number i s.1} = 4 * #(winning i j) := by
    decide +kernel
  rw [wins, count pair_weight, k]
  push_cast
  ring

/-- Step 1. -/
theorem duels :
    (∀ i j, i ≠ j → ∀ s t, number i s ≠ number j t) ∧
    winning 0 1 = {(2,1), (4,1), (9,1), (9,6), (9,8)} ∧
    winning 1 2 = {(6,3), (6,5), (8,3), (8,5), (8,7)} ∧
    winning 2 0 = {(3,2), (5,2), (5,4), (7,2), (7,4)} ∧
    wins 0 1 = 5 / 9 ∧ wins 1 2 = 5 / 9 ∧ wins 2 0 = 5 / 9 := by
  have a : #(winning 0 1) = 5 ∧ #(winning 1 2) = 5 ∧ #(winning 2 0) = 5 := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · rw [wins_eq, a.1]; norm_num
  · rw [wins_eq, a.2.1]; norm_num
  · rw [wins_eq, a.2.2]; norm_num

/-- Step 2. The expectations are five, and the expected difference is zero. -/
theorem averages :
    (∀ i, E (uniform (Fin 6)) (fun s => (number i s : ℝ)) = 5) ∧
    ∀ i j, E pair (fun s => (number i s.1 : ℝ) - number j s.2) = 0 := by
  have a (i) : ∑ s, (number i s : ℝ) = 30 := by
    have k : ∀ i, ∑ s, number i s = 30 := by decide +kernel
    exact_mod_cast k i
  constructor
  · intro i
    rw [uniformE, a]
    norm_num
  · intro i j
    unfold pair
    rw [uniformE, Fintype.sum_prod_type]
    simp [sum_sub_distrib, ← mul_sum, a]

/-- "It wins often by a little and loses seldom by much": sums of the differences over the five
winning and the four losing pairs of numbers. -/
theorem margins : ∀ d ∈ ({(0,1), (1,2), (2,0)} : Finset (Fin 3 × Fin 3)),
    #(winning d.1 d.2) = 5 ∧ #(winning d.2 d.1) = 4 ∧
    ∑ a ∈ winning d.1 d.2, (a.1 - a.2) = ∑ a ∈ winning d.2 d.1, (a.1 - a.2) := by
  decide +kernel

/-- x.prob.chance.three-dice-in-a-circle.solution. (a) Against each die there is one that wins
with the chance `5/9`. (b) The expectations are equal. (c) There are no strengths such that in
each duel one die is stronger and wins with a chance of more than `1/2`. -/
theorem circle :
    ((wins 0 1 = 5 / 9 ∧ wins 1 2 = 5 / 9 ∧ wins 2 0 = 5 / 9) ∧
      ∀ i, ∃ j, j ≠ i ∧ wins j i = 5 / 9) ∧
    ((∀ i, E (uniform (Fin 6)) (fun s => (number i s : ℝ)) = 5) ∧
      ∀ i j, E pair (fun s => (number i s.1 : ℝ) - number j s.2) = 0) ∧
    ¬ ∃ strength : Fin 3 → ℝ, ∀ i j, i ≠ j →
      (strength j < strength i ∧ 1 / 2 < wins i j) ∨
      (strength i < strength j ∧ 1 / 2 < wins j i) := by
  obtain ⟨_, _, _, _, ab, bc, ca⟩ := duels
  refine ⟨⟨⟨ab, bc, ca⟩, ?_⟩, averages, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨2, by decide, ca⟩
    · exact ⟨0, by decide, ab⟩
    · exact ⟨1, by decide, bc⟩
  · rintro ⟨s, h⟩
    have lose : #(winning 1 0) = 4 ∧ #(winning 2 1) = 4 ∧ #(winning 0 2) = 4 := by decide +kernel
    have a : s 1 < s 0 := by
      rcases h 0 1 (by decide) with h | h
      · exact h.1
      · rw [wins_eq, lose.1] at h; norm_num at h
    have b : s 2 < s 1 := by
      rcases h 1 2 (by decide) with h | h
      · exact h.1
      · rw [wins_eq, lose.2.1] at h; norm_num at h
    have c : s 0 < s 2 := by
      rcases h 2 0 (by decide) with h | h
      · exact h.1
      · rw [wins_eq, lose.2.2] at h; norm_num at h
    exact lt_irrefl _ (a.trans (c.trans b))

end Arche.Lessons.Next.N12Chance.Dice

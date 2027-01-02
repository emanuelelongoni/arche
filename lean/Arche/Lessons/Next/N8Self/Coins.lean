import Arche.Lessons.Next.N8Self.NoProofOfComplexity

/-! Long random words are complicated, and incompressible words cannot be listed. -/

namespace Arche.Lessons.Next.N8Self.Coins

open Arche.Lessons.Undecidable
open Complexity Listable NoProofOfComplexity

/-- Step 1. Of the `2 ^ (k + 10)` words of length `k + 10` less than one in `512` has `C x ≤ k`. -/
theorem compressible_rare (k : ℕ) :
    (((words (k + 10)).filter fun x => C x ≤ k).card : ℚ) / (words (k + 10)).card < 1 / 512 := by
  have h : ((words (k + 10)).filter fun x => C x ≤ k).card ≤ 2 ^ (k + 1) - 1 := by
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard ?_ (few k).1).trans (few k).2
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have lt : ((words (k + 10)).filter fun x => C x ≤ k).card < 2 ^ (k + 1) :=
    h.trans_lt (Nat.sub_lt (by positivity) one_pos)
  have lt' : (((words (k + 10)).filter fun x => C x ≤ k).card : ℚ) < 2 ^ (k + 1) := by
    exact_mod_cast lt
  rw [size, div_lt_div_iff₀ (by positivity) (by norm_num)]
  push_cast
  calc _ < (2 : ℚ) ^ (k + 1) * 512 := by linarith
    _ = 1 * 2 ^ (k + 10) := by ring

/-- Step 1, part (a), for `k + 10` tosses; the atom has `k = 1000`. The chance is the number of the
favourable words divided by the number of all words of this length. -/
theorem chance (k : ℕ) : (998 / 1000 : ℚ) <
    (((words (k + 10)).filter fun x => k < C x).card : ℚ) / (words (k + 10)).card := by
  have pos : (0 : ℚ) < (words (k + 10)).card := by rw [size]; positivity
  have sum := Finset.card_filter_add_card_filter_not (s := words (k + 10)) fun x => C x ≤ k
  simp only [not_le] at sum
  have sum' : (((words (k + 10)).filter fun x => C x ≤ k).card : ℚ) +
      ((words (k + 10)).filter fun x => k < C x).card = (words (k + 10)).card := by
    exact_mod_cast sum
  have e : (((words (k + 10)).filter fun x => C x ≤ k).card : ℚ) / (words (k + 10)).card +
      (((words (k + 10)).filter fun x => k < C x).card : ℚ) / (words (k + 10)).card = 1 := by
    rw [← add_div, sum', div_self pos.ne']
  have := compressible_rare k
  linarith

/-- `C x ≥ |x|`. -/
def Incompressible (x : ℕ) : Prop := len x ≤ C x

/-- Step 2. There is an incompressible word of each length. -/
theorem each_length (n : ℕ) : ∃ x, len x = n ∧ Incompressible x := by
  by_contra! h
  have all : (words n).filter (fun x => C x < n - 0) = words n := by
    refine Finset.filter_true_of_mem fun x hx => ?_
    have e := (exactLength n x).mp hx
    have := h x e
    unfold Incompressible at this
    omega
  have := count n 0 (Nat.zero_le _)
  rw [all, size] at this
  exact lt_irrefl _ this

theorem infinitely_many : {x | Incompressible x}.Infinite := by
  intro fin
  obtain ⟨b, hb⟩ := (fin.image len).bddAbove
  obtain ⟨x, hx, ix⟩ := each_length (b + 1)
  have := hb ⟨x, ix, hx⟩
  omega

/-- Only finitely many words are shorter than `n`. -/
theorem short_finite (n : ℕ) : {x | len x < n}.Finite := by
  refine (Set.finite_Iio (2 ^ n)).subset fun x hx => ?_
  have := Nat.lt_pow_of_log_lt (by decide : 1 < 2) (show Nat.log 2 (x + 1) < n from hx)
  exact Set.mem_Iio.mpr (by omega)

/-- Step 2. A program that lists only incompressible words lists only finitely many. -/
theorem listed_finite (P : ℕ → Prop) (hP : Listed P) (sub : ∀ x, P x → Incompressible x) :
    {x | P x}.Finite := by
  by_contra inf
  rcases hP with none | ⟨f, hf, H⟩
  · exact inf (by simp [none])
  -- the list has a word with a length of at least `n`
  have long : ∀ n, ∃ s, n ≤ len (f s) := by
    intro n
    obtain ⟨x, hx, ne⟩ := Set.Infinite.exists_notMem_finite inf (short_finite n)
    obtain ⟨s, rfl⟩ := (H x).mp hx
    exact ⟨s, not_lt.mp ne⟩
  -- `V` sends the expansion of `n` to the first such word
  have test : ComputablePred fun p : ℕ × ℕ => p.1 ≤ len (f p.2) :=
    ⟨inferInstance, Primrec.nat_le.decide.to_comp.comp Computable.fst
      (lenComp.comp (hf.comp Computable.snd))⟩
  have search := Computable.find (P := fun n s => n ≤ len (f s)) test long
  obtain ⟨g, cg, hg⟩ : ∃ g : ℕ → ℕ, Computable g ∧ ∀ w, value w ≤ len (f (g w)) :=
    ⟨_, search.comp value_computable, fun w => Nat.find_spec (long (value w))⟩
  obtain ⟨c, hc⟩ := optimal _ (hf.comp cg).partrec
  -- the word `x = f (g w)` satisfies `n ≤ |x| ≤ C x ≤ 1 + log₂ n + c`
  obtain ⟨w, hw, hl⟩ := binary (2 ^ (c + 2))
  have h1 := hg w
  have h2 : Incompressible (f (g w)) := sub _ ((H _).mpr ⟨_, rfl⟩)
  have h3 : C (f (g w)) ≤ len w + c := hc w _ (Part.mem_some _)
  have h4 := log_small c _ le_rfl
  unfold Incompressible at h2
  rw [hw] at h1
  rw [hl] at h3
  omega

/-- x.logic.self.coins.solution. (a) The chance of `C x > 1000` for a word of `1010` tosses is more
than `99.8` percent. (b) There are infinitely many incompressible words, and a listable set of
incompressible words is finite. (c) In the setting of logic.self.no-proof-of-complexity let `new`
contain the old provable sentences and all true `κ x n`, and let all its members be true. Then
`κ x n` is in `new` for all `n < C x`, the claim of the theorem is false for `new`, and what fails
is that a program can list `new`. -/
theorem coins :
    (998 / 1000 : ℚ) <
      (((words 1010).filter fun x => 1000 < C x).card : ℚ) / (words 1010).card ∧
    ({x | Incompressible x}.Infinite ∧
      ∀ P : ℕ → Prop, Listed P → (∀ x, P x → Incompressible x) → {x | P x}.Finite) ∧
    ∀ (sentences truth proofs new : Set ℕ) (κ : ℕ → ℕ → ℕ), truth ⊆ sentences → proofs ⊆ truth →
      Listed (· ∈ proofs) → Computable₂ κ → (∀ x n, κ x n ∈ sentences) →
      (∀ x n, κ x n ∈ truth ↔ n < C x) →
      proofs ⊆ new → (∀ x n, κ x n ∈ truth → κ x n ∈ new) → new ⊆ truth →
      (∀ x, ∀ n < C x, κ x n ∈ new) ∧ (∀ n, ∃ x, κ x n ∈ new) ∧ ¬ Listed (· ∈ new) := by
  refine ⟨chance 1000, ⟨infinitely_many, listed_finite⟩, ?_⟩
  intro sentences truth proofs new κ ht _ _ hκ hs meaning _ axioms sound
  have all : ∀ x, ∀ n < C x, κ x n ∈ new := fun x n h => axioms x n ((meaning x n).mpr h)
  have each : ∀ n, ∃ x, κ x n ∈ new := by
    intro n
    obtain ⟨x, hx⟩ := large (n + 1)
    exact ⟨x, all x n hx⟩
  refine ⟨all, each, fun l => ?_⟩
  obtain ⟨n₀, h⟩ := (no_proof_of_complexity sentences truth new ht sound l κ hκ hs meaning).1
  obtain ⟨x, hx⟩ := each n₀
  exact h n₀ le_rfl x hx

end Arche.Lessons.Next.N8Self.Coins

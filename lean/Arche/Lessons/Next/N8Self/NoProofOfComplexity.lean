import Arche.Lessons.Undecidable.Complexity
import Arche.Lessons.Undecidable.Listable

/-!
# For large n no word is proved to be more complicated than n

Words in `0` and `1` are numbered as in the certificate of `logic.diagonal.complexity-facts`: the
letters of the word `w` are the binary digits of `w + 1` without the leading `1`, and `len w` is
their number. A number `n` has an expansion `w` with `value w = n` and `len w = log₂ n + 1`.
-/

namespace Arche.Lessons.Next.N8Self.NoProofOfComplexity

open Arche.Lessons.Undecidable
open Complexity Listable

/-- Step 1. The program `V`: go through all pairs of a word `x` and a place `s` in the list `f` of
the provable sentences until the sentence `κ x n` stands at the place `s`; the value is `x`. Here
`n` is the number with the expansion `w`. -/
def V (f : ℕ → ℕ) (κ : ℕ → ℕ → ℕ) (w : ℕ) : Part ℕ :=
  (Nat.rfind fun q => Part.some (decide (f q.unpair.2 = κ q.unpair.1 (value w)))).map
    fun q => q.unpair.1

theorem value_computable : Computable value :=
  Primrec.nat_sub.to_comp.comp Computable.succ (powTwo.to_comp.comp lenComp)

theorem V_partrec {f : ℕ → ℕ} {κ : ℕ → ℕ → ℕ} (hf : Computable f) (hκ : Computable₂ κ) :
    Partrec (V f κ) := by
  have q : Computable fun p : ℕ × ℕ => p.2.unpair := Computable.unpair.comp Computable.snd
  have test : Computable₂ fun w q : ℕ => decide (f q.unpair.2 = κ q.unpair.1 (value w)) :=
    Primrec.eq.decide.to_comp.comp (hf.comp (Computable.snd.comp q))
      (hκ.comp (Computable.fst.comp q) (value_computable.comp Computable.fst))
  exact (Partrec.rfind test.partrec₂).map
    ((Computable.fst.comp Computable.unpair).comp Computable.snd).to₂

/-- Step 1. The value of `V` is a word `x` for which `κ x n` is in the list. -/
theorem V_sound {f : ℕ → ℕ} {κ : ℕ → ℕ → ℕ} {w x : ℕ} (h : x ∈ V f κ w) :
    ∃ s, f s = κ x (value w) := by
  obtain ⟨q, hq, rfl⟩ := (Part.mem_map_iff _).mp h
  exact ⟨_, by simpa using (Nat.mem_rfind.mp hq).1⟩

/-- Step 1. If there is such a word, `V` is defined. -/
theorem V_defined {f : ℕ → ℕ} {κ : ℕ → ℕ → ℕ} {w x s : ℕ} (h : f s = κ x (value w)) :
    ∃ x', x' ∈ V f κ w := by
  have d : (Nat.rfind fun q =>
      Part.some (decide (f q.unpair.2 = κ q.unpair.1 (value w)))).Dom :=
    Nat.rfind_dom.mpr ⟨Nat.pair x s, by simp [h], fun _ => trivial⟩
  obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp d
  exact ⟨_, Part.mem_map _ hq⟩

/-- Step 2. The inequality `n < 1 + log₂ n + c` is false for all large `n`. -/
theorem log_small (c : ℕ) : ∀ n ≥ 2 ^ (c + 2), Nat.log 2 n + 1 + c < n := by
  intro n hn
  have hl : c + 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hp : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by
    have : 0 < 2 ^ (c + 2) := by positivity
    omega)
  obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 n = k + 1 := ⟨Nat.log 2 n - 1, by omega⟩
  rw [hk] at hl hp ⊢
  have := Nat.lt_two_pow_self (n := k)
  rw [pow_succ] at hp
  omega

/-- Step 3. At most `2 ^ (n + 1) - 1` words have a description with at most `n` letters, because
there are only so many words of length at most `n`, and each describes at most one word. -/
theorem few (n : ℕ) : {x | C x ≤ n}.Finite ∧ {x | C x ≤ n}.ncard ≤ 2 ^ (n + 1) - 1 := by
  classical
  choose p hp h using fun x => Nat.find_spec (existsDesc x)
  have inj : Function.Injective p := fun x y eq => functional (h x) (eq.symm ▸ h y)
  have maps : ∀ x ∈ {x | C x ≤ n}, p x ∈ (Finset.range (2 ^ (n + 1) - 1) : Set ℕ) := by
    intro x hx
    have lt : len (p x) < n + 1 := by
      rw [hp x]; exact Nat.lt_succ_of_le hx
    have := Nat.lt_pow_of_log_lt (by decide : 1 < 2) lt
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  refine ⟨Set.Finite.of_injOn (fun x hx => maps x hx) inj.injOn (Finset.finite_toSet _), ?_⟩
  have := Set.ncard_le_ncard_of_injOn p maps inj.injOn (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Finset.card_range] at this

/-- logic.self.no-proof-of-complexity.proof. Sentences are given by their numbers, `κ x n` is
computable, and `κ x n` is true if and only if `C x > n`. From some `n₀` on no `κ x n` is provable;
and for each `n` all words `x` give a true `κ x n`, except at most `2 ^ (n + 1) - 1`. -/
theorem no_proof_of_complexity (sentences truth proofs : Set ℕ) (_ht : truth ⊆ sentences)
    (sound : proofs ⊆ truth) (hp : Listed (· ∈ proofs))
    (κ : ℕ → ℕ → ℕ) (hκ : Computable₂ κ) (_hs : ∀ x n, κ x n ∈ sentences)
    (meaning : ∀ x n, κ x n ∈ truth ↔ n < C x) :
    (∃ n₀, ∀ n ≥ n₀, ∀ x, κ x n ∉ proofs) ∧
    ∀ n, {x | κ x n ∉ truth}.Finite ∧ {x | κ x n ∉ truth}.ncard ≤ 2 ^ (n + 1) - 1 := by
  constructor
  · rcases hp with none | ⟨f, hf, H⟩
    · exact ⟨0, fun n _ x => none _⟩
    obtain ⟨c, hc⟩ := optimal _ (V_partrec hf hκ)
    refine ⟨2 ^ (c + 2), fun n hn x hx => ?_⟩
    -- the expansion `w` of `n`, and the word `x'` that `V` finds
    obtain ⟨w, hw, hl⟩ := binary n
    obtain ⟨s, hs⟩ := (H _).mp hx
    obtain ⟨x', hx'⟩ := V_defined (f := f) (κ := κ) (w := w) (x := x) (s := s) (by rw [hw, hs])
    obtain ⟨s', hs'⟩ := V_sound hx'
    rw [hw] at hs'
    have big : n < C x' := (meaning _ _).mp (sound ((H _).mpr ⟨s', hs'⟩))
    have small := hc w x' hx'
    rw [hl] at small
    have := log_small c n hn
    omega
  · intro n
    have e : {x | κ x n ∉ truth} = {x | C x ≤ n} := by
      ext x; simp [meaning]
    rw [e]; exact few n

/-- The end of the remarks: each true sentence `κ x n` can be taken as a new axiom. The provable
sentences are still true and can still be listed. -/
theorem new_axiom (truth proofs : Set ℕ) (sound : proofs ⊆ truth) (hp : Listed (· ∈ proofs))
    (a : ℕ) (ha : a ∈ truth) : insert a proofs ⊆ truth ∧ Listed (· ∈ insert a proofs) := by
  refine ⟨Set.insert_subset ha sound, Or.inr ?_⟩
  rcases hp with none | ⟨f, hf, H⟩
  · exact ⟨fun _ => a, Computable.const a, fun x => by simp [none x, eq_comm]⟩
  · refine ⟨fun n => Nat.casesOn n a f, Computable.nat_casesOn (g := fun _ => a) (h := fun _ n => f n) Computable.id (Computable.const a)
      (hf.comp Computable.snd).to₂, fun x => ?_⟩
    refine (Set.mem_insert_iff.trans (or_congr Iff.rfl (H x))).trans ?_
    constructor
    · rintro (rfl | ⟨n, hn⟩)
      exacts [⟨0, rfl⟩, ⟨n + 1, hn⟩]
    · rintro ⟨_ | n, hn⟩
      exacts [Or.inl hn.symm, Or.inr ⟨n, hn⟩]

end Arche.Lessons.Next.N8Self.NoProofOfComplexity

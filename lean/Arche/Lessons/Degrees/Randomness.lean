import Arche.Lessons.Degrees.Tests

/-! # Collect all tests with small weights (logic.degrees.randomness.proof)

The measure, the tests and step 1 are in `Tests.lean`. -/

noncomputable section
open Encodable Denumerable MeasureTheory
open scoped Classical ENNReal
namespace Arche.Lessons.Degrees.Randomness
open Shared Shared2 Jump Trees Tests

/-- `⋂ V_n` for a test `V₁, V₂, …`. -/
def core (V : ℕ → Set (ℕ → Bool)) : Set (ℕ → Bool) := {x | ∀ n ≥ 1, x ∈ V n}

/-- A sequence is random if it does not lie in `⋂ V_n` for any test. -/
def Random (x : ℕ → Bool) : Prop := ∀ V, IsTest V → x ∉ core V

/-! ### Step 2: the universal test -/

/-- `U_n = ⋃_e V^e_{n+e+1}`. The number `k` codes the pair of `e` and a step `t` of the list. -/
def universal (n : ℕ) : Set (ℕ → Bool) :=
  union {p | ∃ k : ℕ, (p.1 + k.unpair.1 + 1, p.2) ∈ accepted k.unpair.1 k.unpair.2} n

lemma universal_eq (n : ℕ) : universal n = ⋃ e, union (listed e) (n + e + 1) := by
  ext x
  simp only [universal, union, listed, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, ⟨k, hk⟩, hx⟩
    exact ⟨_, σ, ⟨_, hk⟩, hx⟩
  · rintro ⟨e, σ, ⟨t, ht⟩, hx⟩
    exact ⟨σ, ⟨Nat.pair e t, by simpa using ht⟩, hx⟩

/-- The measure of `U_n` is at most `∑_e 2^{-n-e-1} = 2^{-n}`. -/
lemma measure_universal (n : ℕ) : μ (universal n) ≤ 2⁻¹ ^ n := by
  rw [universal_eq]
  calc μ (⋃ e, union (listed e) (n + e + 1))
      ≤ ∑' e, μ (union (listed e) (n + e + 1)) := measure_iUnion_le _
    _ ≤ ∑' e : ℕ, (2⁻¹ : ℝ≥0∞) ^ n * 2⁻¹ ^ (e + 1) := tsum_le_tsum fun e => by
        rw [← pow_add]; exact measure_listed e _
    _ = 2⁻¹ ^ n := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
          ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

lemma isTest_universal : IsTest universal := by
  refine ⟨_, ?_, fun n _ => ⟨rfl, measure_universal n⟩⟩
  have hk : Primrec fun q : (ℕ × List Bool) × ℕ => q.2.unpair := Primrec.unpair.comp .snd
  have h : Primrec fun q : (ℕ × List Bool) × ℕ =>
      ((q.2.unpair.1, q.1.1 + q.2.unpair.1 + 1, q.1.2), q.2.unpair.2) :=
    ((Primrec.fst.comp hk).pair ((Primrec.succ.comp (Primrec.nat_add.comp (Primrec.fst.comp .fst)
      (Primrec.fst.comp hk))).pair (Primrec.snd.comp .fst))).pair (Primrec.snd.comp hk)
  exact ComputablePred.rePred_exists (p := fun (p : ℕ × List Bool) k =>
    (p.1 + k.unpair.1 + 1, p.2) ∈ accepted k.unpair.1 k.unpair.2)
    (decidable_comp decidable_accepted h.to_comp)

/-- If a sequence is in `V^e_n` for all `n`, it is in all `U_n`. -/
theorem core_subset {V : ℕ → Set (ℕ → Bool)} (hV : IsTest V) : core V ⊆ core universal := by
  obtain ⟨e, he⟩ := all_tests.2.2 V hV
  intro x hx n _
  rw [universal_eq]
  have h1 : 1 ≤ n + e + 1 := by omega
  exact Set.mem_iUnion.2 ⟨e, (he _ h1).subset (hx _ h1)⟩

/-! ### Step 3: measure and computable sequences -/

lemma random_iff {x : ℕ → Bool} : Random x ↔ x ∉ core universal :=
  ⟨fun h => h _ isTest_universal, fun h _ hV hx => h (core_subset hV hx)⟩

lemma measure_core : μ (core universal) = 0 := by
  by_contra h
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt h
  refine absurd hn (not_lt.2 ?_)
  calc μ (core universal) ≤ μ (universal (n + 1)) := measure_mono fun x hx => hx _ (by omega)
    _ ≤ 2⁻¹ ^ (n + 1) := measure_universal _
    _ ≤ 2⁻¹ ^ n := pow_le_pow_right_of_le_one (by simp) (Nat.le_succ n)

/-- The random sequences have the measure `1`. -/
theorem measure_random : μ {x | Random x} = 1 := by
  have hm : MeasurableSet (core universal) := by
    have : core universal = ⋂ n ≥ 1, universal n := by ext; simp [core]
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun n _ => measurableSet_union _ n
  have : {x | Random x} = (core universal)ᶜ := Set.ext fun x => random_iff
  rw [this, prob_compl_eq_one_iff hm, measure_core]

/-- If `x` is computable, let `V_n = [σ]` with the beginning `σ` of `x` of length `n`. -/
theorem not_random_of_computable {x : ℕ → Bool} (hx : Computable x) : ¬ Random x := by
  have hbeg : Computable (beg x) := by
    have h : ComputableIn₂ {} fun (_ : ℕ) z => x z := (hx.comp .snd).computableIn
    exact TauCeti.computableIn_empty_iff.1 (h.list_range_map.comp (ComputableIn.id.pair .id))
  have hW : ComputablePred fun p : ℕ × List Bool => p.2 = beg x p.1 :=
    Computable.computablePred (Primrec.eq.decide.to_comp.comp Computable.snd (hbeg.comp .fst))
  have hV (n : ℕ) : union {p : ℕ × List Bool | p.2 = beg x p.1} n = cyl (beg x n) := by
    ext y; simp [union]
  refine fun h => h _ ⟨{p : ℕ × List Bool | p.2 = beg x p.1}, hW.to_re, fun n _ => ⟨rfl, ?_⟩⟩ fun n _ => ?_
  · rw [hV, measure_cyl, length_beg]
  · rw [hV]; simp [cyl]

/-! ### Step 4: a simple random sequence -/

/-- The `σ` such that no `[τ]` with `τ` a beginning of `σ` is listed for `U₁` within `|σ|` steps. -/
def avoid : Set (List Bool) := {σ | ¬ ∃ k < σ.length, ∃ p ∈ accepted k.unpair.1 k.unpair.2,
  p.1 = 1 + k.unpair.1 + 1 ∧ p.2 <+: σ}

lemma isTree_avoid : IsTree avoid := fun _ _ h hτ ⟨k, hk, p, hp, h1, h2⟩ =>
  hτ ⟨k, hk.trans_le h.length_le, p, hp, h1, h2.trans h⟩

lemma decidable_avoid : ComputablePred (· ∈ avoid) := by
  have hR : PrimrecRel fun (p : ℕ × List Bool) (q : List Bool × ℕ) =>
      p.1 = 1 + q.2.unpair.1 + 1 ∧ p.2 <+: q.1 :=
    (Primrec.eq.comp (Primrec.fst.comp .fst) (Primrec.succ.comp (Primrec.nat_add.comp (.const 1)
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp .snd)))))).and
      (primrec_prefix.comp (Primrec.snd.comp .fst) (Primrec.fst.comp .snd))
  have hk : Primrec fun q : List Bool × ℕ => q.2.unpair := Primrec.unpair.comp .snd
  have h := (hR.exists_mem_list.comp (primrec_accepted.comp (Primrec.fst.comp hk)
    (Primrec.snd.comp hk)) .id).computablePred
  exact (decidable_comp (ComputablePred.exists_lt
    (p := fun (σ : List Bool) k => ∃ p ∈ accepted k.unpair.1 k.unpair.2,
      p.1 = 1 + k.unpair.1 + 1 ∧ p.2 <+: σ) h)
    (Primrec.id.pair Primrec.list_length).to_comp).not

/-- Its paths are the sequences outside `U₁`. -/
lemma isPath_avoid {x : ℕ → Bool} : IsPath x avoid ↔ x ∉ universal 1 := by
  constructor
  · rintro h ⟨σ, ⟨k, hk⟩, hx⟩
    exact h (max (k + 1) σ.length) ⟨k, by simp, _, hk, rfl, (prefix_beg (le_max_right _ _)).1 hx⟩
  · rintro h n ⟨k, -, ⟨m, σ⟩, hp, rfl, hσ⟩
    exact h ⟨σ, ⟨k, hp⟩, (prefix_beg (by simpa using hσ.length_le)).2 hσ⟩

/-- There are some, since `U₁` has at most the measure `1/2`. -/
lemma infinite_avoid : avoid.Infinite := by
  have hne : universal 1 ≠ Set.univ := fun h => by
    have := measure_universal 1
    rw [h, measure_univ, pow_one] at this
    exact absurd this (by simp)
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
  exact Set.infinite_of_injective_forall_mem
    (fun m n h => by simpa using congrArg List.length h) (isPath_avoid.2 hx)

theorem exists_low_random : ∃ x, Random x ∧ jump (places x) ≤ₜ jump ∅ := by
  obtain ⟨x, hx, hj⟩ := trees.2.2 avoid isTree_avoid decidable_avoid infinite_avoid
  exact ⟨x, random_iff.2 fun h => isPath_avoid.1 hx (h 1 le_rfl), hj⟩

/-- logic.degrees.randomness.proof. The measure `μ` gives `[σ]` the measure `2^{-|σ|}`. (a) There is one
test `U₁, U₂, …` with `⋂ V_n ⊆ ⋂ U_n` for all tests. (b) The random sequences have the measure `1`. No
computable sequence is random. (c) There is a random sequence `P` with `P' ≤_T ∅'`. -/
theorem randomness : (∀ σ, μ (cyl σ) = 2⁻¹ ^ σ.length) ∧
    (∃ U, IsTest U ∧ ∀ V, IsTest V → core V ⊆ core U) ∧
    (μ {x | Random x} = 1 ∧ ∀ x, Computable x → ¬ Random x) ∧
    ∃ x, Random x ∧ jump (places x) ≤ₜ jump ∅ :=
  ⟨measure_cyl, ⟨universal, isTest_universal, fun _ => core_subset⟩,
    ⟨measure_random, fun _ => not_random_of_computable⟩, exists_low_random⟩

end Arche.Lessons.Degrees.Randomness

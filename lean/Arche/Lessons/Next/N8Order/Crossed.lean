import Arche.Lessons.Next.N8Order.Scales
import Mathlib.Data.Nat.Factorization.Basic

/-! `set.order.crossed.proof`: no ranking turns two pairs round. -/

namespace Arche.Lessons.Next.N8Order.Crossed

open Rankings Scales

universe u v w

variable {X : Type u} {ι : Type v} {I : Type w}

/-! ### Step 1: the lower bound -/

/-- Step 1. For each `i` one ranking in which `b i` comes before `a i` is chosen; the chosen rankings are
different. -/
theorem different_rankings {le : X → X → Prop} {a b : I → X} (hab : ∀ i j, le (a i) (b j) ↔ i ≠ j)
    {R : ι → X → X → Prop} (hR : Determine le R) :
    ∃ g : I → ι, Function.Injective fun i => R (g i) := by
  have turned : ∀ i, ∃ s, Before (R s) (b i) (a i) := by
    intro i
    have hn : ¬ le (a i) (b i) := fun h => (hab i i).mp h rfl
    rw [hR.iff, not_forall] at hn
    obtain ⟨s, hs⟩ := hn
    exact ⟨s, ((hR.ranking s).before_iff _ _).mpr hs⟩
  choose g hg using turned
  refine ⟨g, fun i j (e : R (g i) = R (g j)) => ?_⟩
  by_contra hij
  have := (hR.ranking (g i)).total
  have h1 : R (g i) (a i) (b j) := (hR.ranking _).contains _ _ ((hab i j).mpr hij)
  have h2 : R (g i) (b j) (a j) := by rw [e]; exact (hg j).1
  have h3 : R (g i) (a j) (b i) := (hR.ranking _).contains _ _ ((hab j i).mpr (Ne.symm hij))
  -- so `b i` would come before itself
  exact ((hR.ranking _).before_iff _ _).mp (hg i) (trans_of _ h1 (trans_of _ h2 h3))

/-- So `k` rankings that determine the order are at least as many as the pairs. -/
lemma card_le {le : X → X → Prop} {a b : I → X} (hab : ∀ i j, le (a i) (b j) ↔ i ≠ j) {k : ℕ}
    {R : Fin k → X → X → Prop} (hR : Determine le R) : Nat.card I ≤ k := by
  obtain ⟨g, hg⟩ := different_rankings hab hR
  have inj : Function.Injective g := fun i j e => hg (congrArg R e)
  simpa using Nat.card_le_card_of_injective g inj

/-- Scales with the indices `I` and pairs with the indices `I` give the dimension. -/
lemma dimension_eq [Finite I] {le : X → X → Prop} (h : IsPartialOrder X le) {n : ℕ} (hn : 1 ≤ n)
    (hI : Nat.card I = n) {C : I → Type*} [∀ i, LinearOrder (C i)] {f : ∀ i, X → C i}
    (hf : AreScales le f) {a b : I → X} (hab : ∀ i j, le (a i) (b j) ↔ i ≠ j) :
    HasDimension le n := by
  obtain ⟨R, hR⟩ := rankings_of_scales h hf
  let e : Fin n ≃ I := (finCongr hI.symm).trans (Finite.equivFin I).symm
  exact ⟨⟨hn, _, hR.comp e.surjective⟩, fun k ⟨_, S, hS⟩ => hI ▸ card_le hab hS⟩

/-! ### Step 2: subsets -/

/-- Step 2. The subsets of a set with `n` elements. -/
theorem subsets_dimension (α : Type u) [Finite α] {n : ℕ} (hn : 1 ≤ n) (hα : Nat.card α = n) :
    HasDimension (fun A B : Set α => A ⊆ B) n := by
  classical
  refine dimension_eq (I := α) (C := fun _ => ℕ) (f := fun i A => if i ∈ A then 1 else 0)
    (a := fun i => {i}) (b := fun i => {x | x ≠ i}) ?_ hn hα ?_ ?_
  · exact { refl := fun A => subset_rfl, trans := fun _ _ _ => Set.Subset.trans,
            antisymm := fun _ _ => Set.Subset.antisymm }
  · intro A B
    refine forall_congr' fun i => ?_
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp [h1, h2]
  · intro i j
    simp

/-! ### Step 3: divisors -/

/-- For divisors of `N`, `d` divides `d'` if and only if no exponent of a prime factor of `N` is larger
in `d` than in `d'`. -/
lemma dvd_iff_exponents {N d d' : ℕ} (N0 : N ≠ 0) (hd : d ∣ N) (hd' : d' ∣ N) :
    d ∣ d' ↔ ∀ p ∈ N.primeFactors, d.factorization p ≤ d'.factorization p := by
  rw [← Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero N0 hd) (ne_zero_of_dvd_ne_zero N0 hd')]
  refine ⟨fun h p _ => h p, fun h p => ?_⟩
  by_cases hp : p ∈ N.primeFactors
  · exact h p hp
  · have : p ∉ d.primeFactors := fun h => hp (Nat.primeFactors_mono hd N0 h)
    rw [Finsupp.notMem_support_iff.mp this]
    exact Nat.zero_le _

/-- Step 3. The divisors of a number with `n` different prime factors. -/
theorem divisors_dimension {N n : ℕ} (hN : 1 < N) (hn : N.primeFactors.card = n) :
    HasDimension (fun d d' : {d : ℕ // d ∣ N} => d.1 ∣ d'.1) n := by
  have N0 : N ≠ 0 := by omega
  have pos : 1 ≤ n := hn ▸ Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hN)
  refine dimension_eq (I := N.primeFactors) (C := fun _ => ℕ) (f := fun p d => d.1.factorization p)
    (a := fun p => ⟨p.1 ^ N.factorization p, Nat.ordProj_dvd N p⟩)
    (b := fun p => ⟨N / p.1 ^ N.factorization p, Nat.ordCompl_dvd N p⟩) ?_ pos
    (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact hn) ?_ ?_
  · exact { refl := fun d => dvd_rfl, trans := fun _ _ _ => dvd_trans,
            antisymm := fun _ _ h1 h2 => Subtype.ext (Nat.dvd_antisymm h1 h2) }
  · intro d d'
    exact (dvd_iff_exponents N0 d.2 d'.2).trans ⟨fun h p => h p p.2, fun h p hp => h ⟨p, hp⟩⟩
  · rintro ⟨p, hp⟩ ⟨q, hq⟩
    have pp := Nat.prime_of_mem_primeFactors hp
    have pq := Nat.prime_of_mem_primeFactors hq
    have ep : N.factorization p ≠ 0 := (pp.factorization_pos_of_dvd N0 (Nat.dvd_of_mem_primeFactors hp)).ne'
    constructor
    · rintro h e
      obtain rfl : p = q := congrArg Subtype.val e
      exact Nat.not_dvd_ordCompl pp N0 ((dvd_pow_self p ep).trans h)
    · intro hne
      have npq : p ≠ q := fun e => hne (Subtype.ext e)
      have cop : Nat.Coprime (p ^ N.factorization p) (q ^ N.factorization q) :=
        Nat.Coprime.pow _ _ ((Nat.coprime_primes pp pq).mpr npq)
      refine cop.dvd_of_dvd_mul_left ?_
      rw [Nat.ordProj_mul_ordCompl_eq_self]
      exact Nat.ordProj_dvd N p

/-- `set.order.crossed.proof`. Let `n ≥ 1`. (a) If `a i ≤ b j` holds exactly for `i ≠ j`, then among any
rankings that determine the order, finitely or infinitely many, there are `n` different ones; in
particular `k` rankings that determine it satisfy `n ≤ k`. (b) The subsets of a set with `n` elements have
dimension `n`. (c) The divisors of a number `N > 1` with exactly `n` prime factors have dimension `n`. -/
theorem crossed (n : ℕ) (hn : 1 ≤ n) :
    (∀ (X : Type u) (le : X → X → Prop), IsPartialOrder X le →
      ∀ a b : Fin n → X, (∀ i j, le (a i) (b j) ↔ i ≠ j) →
        (∀ (ι : Type v) (R : ι → X → X → Prop), Determine le R →
          ∃ g : Fin n → ι, Function.Injective fun i => R (g i)) ∧
        ∀ (k : ℕ) (R : Fin k → X → X → Prop), Determine le R → n ≤ k) ∧
    (∀ (α : Type u) [Finite α], Nat.card α = n → HasDimension (fun A B : Set α => A ⊆ B) n) ∧
    (∀ N : ℕ, 1 < N → N.primeFactors.card = n →
      HasDimension (fun d d' : {d : ℕ // d ∣ N} => d.1 ∣ d'.1) n) :=
  ⟨fun _ _ _ _ _ hab => ⟨fun _ _ hR => different_rankings hab hR,
      fun _ _ hR => by simpa using card_le hab hR⟩,
    fun α _ hα => subsets_dimension α hn hα, fun _ hN h => divisors_dimension hN h⟩

end Arche.Lessons.Next.N8Order.Crossed

import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# One person changes and ninety-nine stay at home

People come if enough others are there. A state at rest is a set of people in which nobody wants
to come or to leave.
-/

namespace Arche.Lessons.Next.N8Order.WhoComes

open Set

variable {P : Type*}

/-- The rule: `wants t S` is the set of all `i` such that `S` has at least `t i` members other
than `i`. -/
def wants (t : P → ℕ) (S : Set P) : Set P := {i | (t i : ℕ∞) ≤ (S \ {i}).encard}

/-- If `S ⊆ S'`, then `f S ⊆ f S'`. -/
theorem wants_mono (t : P → ℕ) {S S' : Set P} (h : S ⊆ S') : wants t S ⊆ wants t S' :=
  fun _ hi => le_trans hi (encard_le_encard (sdiff_subset_sdiff_left h))

/-- A member of a set with `m` elements sees `m - 1` others, and a person outside sees `m`. -/
theorem sees {S : Set P} {m : ℕ} (hS : S.encard = m) (t : P → ℕ) (i : P) :
    (i ∈ S → (i ∈ wants t S ↔ t i < m)) ∧ (i ∉ S → (i ∈ wants t S ↔ t i ≤ m)) := by
  constructor
  · intro hi
    have h1 : (S \ {i}).encard + 1 = m := by rw [encard_sdiff_singleton_add_one hi, hS]
    have hfin : (S \ {i}).encard ≠ ⊤ := fun h => by simp [h] at h1
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hk] at h1
    have h1 : k + 1 = m := by exact_mod_cast h1
    show (t i : ℕ∞) ≤ (S \ {i}).encard ↔ _
    rw [← hk, Nat.cast_le]
    omega
  · intro hi
    show (t i : ℕ∞) ≤ (S \ {i}).encard ↔ _
    rw [sdiff_singleton_eq_self hi, hS, Nat.cast_le]

/-- In a state at rest with `m` members, the members are the people with `t i ≤ m - 1`, that is
`t i < m`, and nobody has `t i = m`. -/
theorem at_rest {t : P → ℕ} {S : Set P} {m : ℕ} (hS : S.encard = m) (h : wants t S = S) :
    (∀ i, i ∈ S ↔ t i < m) ∧ ∀ i, t i ≠ m := by
  have key : ∀ i, (i ∈ S → t i < m) ∧ (i ∉ S → m < t i) := fun i =>
    ⟨fun hi => ((sees hS t i).1 hi).mp (h.symm ▸ hi),
      fun hi => not_le.mp fun hle => hi (h ▸ ((sees hS t i).2 hi).mpr hle)⟩
  refine ⟨fun i => ⟨(key i).1, fun hlt => ?_⟩, fun i he => ?_⟩
  · by_contra hi
    exact absurd ((key i).2 hi) (by omega)
  · by_cases hi : i ∈ S
    · exact absurd ((key i).1 hi) (by omega)
    · exact absurd ((key i).2 hi) (by omega)

/-! ### A hundred people -/

/-- The numbers `0, 1, …, 99`. -/
def first (i : Fin 100) : ℕ := i

/-- The person with the number `1` now has the number `2`: the numbers `0, 2, 2, 3, …, 99`. -/
def changed (i : Fin 100) : ℕ := if i = 1 then 2 else i

theorem encard_eq (S : Set (Fin 100)) : ∃ m : ℕ, S.encard = m ∧ m ≤ 100 := by
  refine ⟨S.ncard, (S.toFinite.cast_ncard_eq).symm, ?_⟩
  simpa using ncard_le_card S

theorem encard_below {k : ℕ} (hk : k ≤ 100) : {i : Fin 100 | (i : ℕ) < k}.encard = k := by
  have : {i : Fin 100 | (i : ℕ) < k} = range (Fin.castLE hk) := by
    ext i
    exact ⟨fun hi => ⟨⟨i, hi⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
  rw [this, ← image_univ, (Fin.castLE_injective hk).encard_image]
  simp

/-- If the people with the numbers below `k` are there, the one with `k` comes, and nobody else
comes or leaves. -/
theorem next_comes {k : ℕ} (hk : k ≤ 100) :
    wants first {i : Fin 100 | (i : ℕ) < k} = {i : Fin 100 | (i : ℕ) < k + 1} := by
  ext i
  have h := sees (encard_below hk) first i
  by_cases hi : (i : ℕ) < k
  · exact (h.1 hi).trans ⟨fun _ => Nat.lt_succ_of_lt hi, fun _ => hi⟩
  · exact (h.2 hi).trans Nat.lt_succ_iff.symm

/-- Beginning with nobody, after `k` steps the people with the numbers below `k` are there. -/
theorem one_by_one {k : ℕ} (hk : k ≤ 100) : (wants first)^[k] ∅ = {i : Fin 100 | (i : ℕ) < k} := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih (by omega), next_comes (by omega)]

/-- If nobody has a number above `99`, then all hundred together are a state at rest. -/
theorem all_at_rest {t : Fin 100 → ℕ} (ht : ∀ i, t i < 100) : wants t univ = univ := by
  have hu : (univ : Set (Fin 100)).encard = (100 : ℕ) := by simp
  exact eq_univ_of_forall fun i => ((sees hu t i).1 trivial).mpr (ht i)

theorem first_lt (i : Fin 100) : first i < 100 := i.2

theorem changed_lt (i : Fin 100) : changed i < 100 := by
  unfold changed; split_ifs <;> omega

theorem changed_lt_one (i : Fin 100) : changed i < 1 ↔ i = 0 := by
  unfold changed; split_ifs with h
  · subst h; decide
  · exact Nat.lt_one_iff.trans ⟨fun h => Fin.ext h, congrArg Fin.val⟩

/-- With `0, 1, …, 99` the only state at rest is the set of all. -/
theorem rest_first (S : Set (Fin 100)) : wants first S = S ↔ S = univ := by
  refine ⟨fun h => ?_, fun h => h ▸ all_at_rest first_lt⟩
  obtain ⟨m, hm, hle⟩ := encard_eq S
  obtain ⟨hmem, hno⟩ := at_rest hm h
  obtain rfl : m = 100 := by
    by_contra hne
    exact hno ⟨m, by omega⟩ rfl
  exact eq_univ_of_forall fun i => (hmem i).mpr (first_lt i)

/-- With `0, 2, 2, 3, …, 99` the person with `0` alone is a state at rest. -/
theorem zero_at_rest : wants changed {0} = {0} := by
  have h1 : ({0} : Set (Fin 100)).encard = (1 : ℕ) := by simp
  ext i
  by_cases hi : i ∈ ({0} : Set (Fin 100))
  · exact ((sees h1 changed i).1 hi).trans (changed_lt_one i)
  · refine ((sees h1 changed i).2 hi).trans ⟨fun h => ?_, fun h => absurd h hi⟩
    have hi : ¬ i = 0 := hi
    have h2 := mt (changed_lt_one i).mp hi
    have h3 : changed i ≠ 1 := by
      unfold changed; split_ifs with h
      · norm_num
      · intro h'; exact h (Fin.ext h')
    omega

/-- With `0, 2, 2, 3, …, 99` the states at rest are the person with `0` alone, and all. -/
theorem rest_changed (S : Set (Fin 100)) : wants changed S = S ↔ S = {0} ∨ S = univ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨m, hm, hle⟩ := encard_eq S
    obtain ⟨hmem, hno⟩ := at_rest hm h
    have hm' : m = 1 ∨ m = 100 := by
      by_contra hne
      refine hno ⟨m, by omega⟩ (ite_eq_right fun h => ?_)
      have := congrArg Fin.val h
      exact hne (Or.inl this)
    rcases hm' with rfl | rfl
    · exact Or.inl (ext fun i => (hmem i).trans (changed_lt_one i))
    · exact Or.inr (eq_univ_of_forall fun i => (hmem i).mpr (changed_lt i))
  · rintro (rfl | rfl)
    · exact zero_at_rest
    · exact all_at_rest changed_lt

/-! ### Infinitely many people, and Zoe -/

/-- The rule for the persons `some n`, `n = 0, 1, 2, …`, and for Zoe, who is `none`: person `n`
comes if all persons with smaller numbers are there, and Zoe comes if infinitely many others are
there. -/
def withZoe (S : Set (Option ℕ)) : Set (Option ℕ) :=
  {i | match i with
    | some n => ∀ k < n, some k ∈ S
    | none => (S \ {none}).Infinite}

theorem withZoe_mono {S S' : Set (Option ℕ)} (h : S ⊆ S') : withZoe S ⊆ withZoe S' := by
  rintro (_ | n) hi
  · exact Infinite.mono (sdiff_subset_sdiff_left h) hi
  · exact fun k hk => h (hi k hk)

/-- Beginning with nobody, one gets `{0}`, `{0, 1}`, `{0, 1, 2}` and so on. -/
theorem withZoe_steps (k : ℕ) : withZoe^[k] ∅ = some '' Iio k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext (_ | n)
    · refine ⟨fun h => absurd (((finite_Iio k).image some).subset sdiff_subset) h, ?_⟩
      rintro ⟨_, _, h⟩
      cases h
    · constructor
      · intro h
        refine ⟨n, ?_, rfl⟩
        by_contra hn
        obtain ⟨j, hj, he⟩ := h k (by simp only [mem_Iio] at hn; omega)
        cases he
        exact lt_irrefl k hj
      · rintro ⟨_, hj, ⟨⟩⟩ i hi
        exact ⟨i, by simp only [mem_Iio] at hj ⊢; omega, rfl⟩

/-- All these sets together contain every number and not Zoe. -/
theorem withZoe_union : ⋃ k, withZoe^[k] ∅ = range (some : ℕ → Option ℕ) := by
  simp only [withZoe_steps]
  ext i
  simp only [mem_iUnion]
  exact ⟨fun ⟨_, n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩

/-- When all numbers are there, Zoe comes as well. -/
theorem zoe_comes {S : Set (Option ℕ)} (h : range some ⊆ S) : none ∈ withZoe S :=
  (infinite_range_of_injective (Option.some_injective ℕ)).mono fun i hi =>
    ⟨h hi, by rintro ⟨⟩; obtain ⟨_, h⟩ := hi; cases h⟩

/-- The only state at rest is the set of all. -/
theorem rest_withZoe (S : Set (Option ℕ)) : withZoe S = S ↔ S = univ := by
  constructor
  · intro h
    have hn : ∀ n, some n ∈ S := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih => rw [← h]; exact ih
    have hr : range some ⊆ S := by rintro _ ⟨n, rfl⟩; exact hn n
    refine eq_univ_of_forall ?_
    rintro (_ | n)
    · rw [← h]; exact zoe_comes hr
    · exact hn n
  · rintro rfl
    refine eq_univ_of_forall ?_
    rintro (_ | n)
    · exact zoe_comes (subset_univ _)
    · exact fun _ _ => trivial

/-- **set.order.eg-who-comes**, all parts in the order of the prose: the rule is monotone; with
`0, 1, …, 99` the people come one after another until all are there; after the change of one number
only the person with `0` comes, while all hundred would stay; the description of the states at rest
with `m` members, and all states at rest in the two cases; and the case of Zoe. -/
theorem who_comes :
    (∀ {P : Type*} (t : P → ℕ) (S S' : Set P), S ⊆ S' → wants t S ⊆ wants t S') ∧
    ((∀ k ≤ 100, (wants first)^[k] ∅ = {i : Fin 100 | (i : ℕ) < k}) ∧ (wants first)^[100] ∅ = univ) ∧
    (wants changed ∅ = {0} ∧ wants changed {0} = {0} ∧ wants changed univ = univ) ∧
    (∀ {P : Type*} (t : P → ℕ) (S : Set P) (m : ℕ), S.encard = m → wants t S = S →
      (∀ i, i ∈ S ↔ t i < m) ∧ ∀ i, t i ≠ m) ∧
    (∀ S, wants first S = S ↔ S = univ) ∧
    (∀ S, wants changed S = S ↔ S = {0} ∨ S = univ) ∧
    ((∀ S S', S ⊆ S' → withZoe S ⊆ withZoe S') ∧
      (∀ k, withZoe^[k] ∅ = some '' Iio k) ∧
      ⋃ k, withZoe^[k] ∅ = range some ∧ none ∉ range (some : ℕ → Option ℕ) ∧
      withZoe (range some) = univ ∧ withZoe (range some) ≠ range some ∧
      IsLeast {S | withZoe S = S} univ) := by
  have hzoe : withZoe (range some) = univ := by
    refine eq_univ_of_forall ?_
    rintro (_ | n)
    · exact zoe_comes subset_rfl
    · exact fun k _ => ⟨k, rfl⟩
  have hnone : none ∉ range (some : ℕ → Option ℕ) := by rintro ⟨_, h⟩; cases h
  refine ⟨fun t _ _ => wants_mono t, ⟨fun k hk => one_by_one hk, ?_⟩, ⟨?_, zero_at_rest,
    all_at_rest changed_lt⟩, fun t S m => at_rest, rest_first, rest_changed,
    fun _ _ => withZoe_mono, withZoe_steps, withZoe_union, hnone, hzoe, ?_,
    (rest_withZoe _).mpr rfl, fun S hS => ((rest_withZoe S).mp hS).ge⟩
  · rw [one_by_one le_rfl]
    exact eq_univ_of_forall fun i => i.2
  · have h0 : (∅ : Set (Fin 100)).encard = (0 : ℕ) := by simp
    ext i
    exact ((sees h0 changed i).2 (notMem_empty i)).trans
      (Nat.lt_succ_iff.symm.trans (changed_lt_one i))
  · rw [hzoe]
    exact fun h => hnone (h ▸ mem_univ _)

end Arche.Lessons.Next.N8Order.WhoComes

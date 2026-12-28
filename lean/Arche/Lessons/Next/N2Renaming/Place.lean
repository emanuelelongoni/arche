import Arche.Lessons.Next.N2Renaming.NormalInSym
import Arche.Lessons.Permutations.FinitaryInSymmetric
import Mathlib.Analysis.Real.Cardinality
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# The smallest normal subgroup that contains a permutation

Certificate for `x.grp.renaming.place.solution`. The groups `FSym(X)` and `FAlt(X)` are the groups
`finitary X` and `evenFinitary X` of `Arche.Lessons.Permutations.FinitaryInSymmetric`.
-/

open Equiv Equiv.Perm

namespace Arche.Lessons.Next.N2Renaming.Place

open Permutations.FinitaryInSymmetric

/-- The list of `grp.renaming.normal-in-sym`. -/
theorem four (N : Subgroup (Perm ℕ)) (h : N.Normal) :
    N = ⊥ ∨ N = evenFinitary ℕ ∨ N = finitary ℕ ∨ N = ⊤ :=
  (NormalInSym.normal_in_sym.1 N).1 h

/-- `N` is the smallest normal subgroup that contains `σ`. -/
def Smallest {X : Type*} (σ : Perm X) (N : Subgroup (Perm X)) : Prop :=
  IsLeast {M : Subgroup (Perm X) | M.Normal ∧ σ ∈ M} N

/-! ### Step 1 -/

/-- The product of an odd number of transpositions is finitary and not in `FAlt(X)`. -/
theorem odd_not_mem {X : Type*} [DecidableEq X] (l : List (Perm X)) (h : ∀ τ ∈ l, τ.IsSwap)
    (odd : Odd l.length) : l.prod ∈ finitary X ∧ l.prod ∉ evenFinitary X := by
  obtain rfl : ‹DecidableEq X› = fun a b => Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  let _ : DecidableEq X := fun a b => Classical.propDecidable (a = b)
  obtain ⟨m, e⟩ := finSign_list l h
  refine ⟨m, ?_⟩
  rintro ⟨⟨σ, hσ⟩, even, eq⟩
  have eq' : σ = l.prod := eq
  subst eq'
  have one : finSign (⟨l.prod, hσ⟩ : finitary X) = 1 := even
  rw [e, odd.neg_one_pow] at one
  exact absurd one (by decide)

/-- An even permutation `σ ≠ e` that moves finitely many numbers. -/
theorem smallest_even {σ : Perm ℕ} (h : σ ∈ evenFinitary ℕ) (h1 : σ ≠ 1) :
    Smallest σ (evenFinitary ℕ) := by
  refine ⟨⟨evenFinitary_normal ℕ, h⟩, fun M ⟨hM, hσ⟩ => ?_⟩
  rcases four M hM with rfl | rfl | rfl | rfl
  · exact absurd (Subgroup.mem_bot.1 hσ) h1
  · exact le_rfl
  · exact evenFinitary_le ℕ
  · exact le_top

/-- An odd permutation that moves finitely many numbers. -/
theorem smallest_odd {σ : Perm ℕ} (h : σ ∈ finitary ℕ) (h1 : σ ∉ evenFinitary ℕ) :
    Smallest σ (finitary ℕ) := by
  refine ⟨⟨finitary_normal ℕ, h⟩, fun M ⟨hM, hσ⟩ => ?_⟩
  rcases four M hM with rfl | rfl | rfl | rfl
  · exact absurd ((bot_le : (⊥ : Subgroup (Perm ℕ)) ≤ _) hσ) h1
  · exact absurd hσ h1
  · exact le_rfl
  · exact le_top

/-- A permutation that moves infinitely many numbers. -/
theorem smallest_infinite {σ : Perm ℕ} (h : σ ∉ finitary ℕ) : Smallest σ ⊤ := by
  refine ⟨⟨inferInstance, Subgroup.mem_top _⟩, fun M ⟨hM, hσ⟩ => ?_⟩
  rcases four M hM with rfl | rfl | rfl | rfl
  · exact absurd ((bot_le : (⊥ : Subgroup (Perm ℕ)) ≤ _) hσ) h
  · exact absurd (evenFinitary_le ℕ hσ) h
  · exact absurd hσ h
  · exact le_rfl

/-- The exchange of `2k` and `2k + 1` for all `k ≥ m`. -/
def exchange (m : ℕ) : Perm ℕ :=
  Function.Involutive.toPerm
    (fun n => if n < 2 * m then n else if n % 2 = 0 then n + 1 else n - 1) (by
      intro n
      dsimp only
      split_ifs <;> omega)

/-- What the exchange does. -/
theorem exchange_apply (m : ℕ) :
    (∀ k, m ≤ k → exchange m (2 * k) = 2 * k + 1 ∧ exchange m (2 * k + 1) = 2 * k) ∧
      ∀ n, n < 2 * m → exchange m n = n := by
  have e (n : ℕ) : exchange m n =
      if n < 2 * m then n else if n % 2 = 0 then n + 1 else n - 1 := rfl
  refine ⟨fun k hk => ⟨?_, ?_⟩, fun n hn => ?_⟩ <;> rw [e] <;> split_ifs <;> omega

theorem exchange_infinite (m : ℕ) : exchange m ∉ finitary ℕ := by
  intro h
  have sub : Set.range (fun k => 2 * (m + k)) ⊆ moved (exchange m) := by
    rintro _ ⟨k, rfl⟩ e
    dsimp only at e
    rw [((exchange_apply m).1 (m + k) (by omega)).1] at e
    omega
  exact Set.infinite_range_of_injective (fun a b (e : 2 * (m + a) = 2 * (m + b)) => by omega)
    (Set.Finite.subset h sub)

/-! ### Step 2 -/

/-- Step 2: the kernel is one of the four and has finite index. -/
theorem trivial_hom {G : Type*} [Group G] [Finite G] (φ : Perm ℕ →* G) : φ = 1 := by
  have fin : φ.ker.index ≠ 0 := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  obtain ⟨iF, iA⟩ := (finitary_groups ℕ).2 inferInstance
  rcases four φ.ker inferInstance with h | h | h | h
  · have : Infinite (Perm ℕ) := Infinite.of_surjective _ (QuotientGroup.mk_surjective (s := finitary ℕ))
    rw [h, Subgroup.index_bot] at fin
    exact absurd Nat.card_eq_zero_of_infinite fin
  · rw [h] at fin
    exact absurd (Subgroup.index_eq_zero_iff_infinite.2 iA) fin
  · rw [h] at fin
    exact absurd (Subgroup.index_eq_zero_iff_infinite.2 iF) fin
  · exact MonoidHom.ker_eq_top_iff.1 h

/-! ### Step 3 -/

/-- `C`, the permutations of `ℝ` that move at most countably many numbers. -/
def countable : Subgroup (Perm ℝ) where
  carrier := {σ | (moved σ).Countable}
  one_mem' := by simp [moved]
  mul_mem' {σ τ} hσ hτ := by
    -- `στ` moves only numbers that `σ` or `τ` moves
    refine Set.Countable.mono (fun x hx => ?_) (hσ.union hτ)
    by_contra h
    simp only [Set.mem_union, not_or, moved, Set.mem_ofPred_eq, not_not] at h
    exact hx (by rw [mul_apply, h.2, h.1])
  inv_mem' {σ} hσ := by
    refine Set.Countable.mono (s₂ := moved σ) (fun x hx e => hx ?_) hσ
    rw [inv_eq_iff_eq, e]

theorem countable_normal : countable.Normal where
  conj_mem σ hσ ρ := by
    change (moved (ρ * σ * ρ⁻¹)).Countable
    rw [moved_conj]
    exact Set.Countable.image hσ ρ

open scoped Classical in
/-- The permutation that sends each integer `k` to `k + 1` and leaves all other numbers alone. -/
noncomputable def integers : Perm ℝ :=
  (Equiv.addRight (1 : ℤ)).extendDomain (Equiv.ofInjective ((↑) : ℤ → ℝ) Int.cast_injective)

open scoped Classical in
theorem integers_apply : (∀ k : ℤ, integers k = (k + 1 : ℤ)) ∧
    ∀ y : ℝ, y ∉ Set.range ((↑) : ℤ → ℝ) → integers y = y :=
  ⟨fun k => extendDomain_apply_image (Equiv.addRight (1 : ℤ)) (Equiv.ofInjective _ _) k,
    fun _ hy => extendDomain_apply_not_subtype _ _ hy⟩

theorem finitary_lt : finitary ℝ < countable := by
  refine lt_iff_le_and_exists_mem_notMem.2 ⟨fun σ hσ => Set.Finite.countable hσ, integers, ?_, ?_⟩
  · refine Set.Countable.mono (fun y hy => ?_) (Set.countable_range ((↑) : ℤ → ℝ))
    by_contra h
    exact hy (integers_apply.2 y h)
  · intro h
    refine Set.infinite_range_of_injective (Int.cast_injective (α := ℝ)) (Set.Finite.subset h ?_)
    rintro _ ⟨k, rfl⟩ e
    rw [integers_apply.1, Int.cast_inj] at e
    omega

theorem countable_lt : countable < ⊤ := by
  refine lt_top_iff_ne_top.2 fun h => ?_
  have m : Equiv.addRight (1 : ℝ) ∈ countable := h ▸ Subgroup.mem_top _
  have all : moved (Equiv.addRight (1 : ℝ)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x e => ?_
    have : x + 1 = x := e
    linarith
  have c : (moved (Equiv.addRight (1 : ℝ))).Countable := m
  rw [all] at c
  exact Cardinal.not_countable_real c

theorem even_lt : evenFinitary ℝ < finitary ℝ := by
  classical
  obtain ⟨a, b⟩ := odd_not_mem [swap (0 : ℝ) 1]
    (by simpa using ⟨0, 1, zero_ne_one, rfl⟩) (by decide)
  exact lt_iff_le_and_exists_mem_notMem.2 ⟨evenFinitary_le ℝ, _, a, b⟩

theorem bot_lt : ⊥ < evenFinitary ℝ := by
  classical
  refine bot_lt_iff_ne_bot.2 fun h => ?_
  have m : swap (0 : ℝ) 1 * swap 2 3 ∈ evenFinitary ℝ := mem_evenFinitary.2
    ⟨[swap 0 1, swap 2 3], by
      intro τ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl
      exacts [⟨0, 1, by norm_num, rfl⟩, ⟨2, 3, by norm_num, rfl⟩], by decide, by simp⟩
  rw [h, Subgroup.mem_bot] at m
  have e := Perm.congr_fun m 0
  rw [mul_apply, swap_apply_of_ne_of_ne (a := 2) (b := 3) (by norm_num) (by norm_num),
    swap_apply_left] at e
  exact one_ne_zero e

/-- `x.grp.renaming.place.solution`. (a) The smallest normal subgroups. (b) The homomorphisms to
finite groups. (c) Five different normal subgroups of `Sym(ℝ)`, each contained in the next. -/
theorem solution :
    (Smallest (swap 0 1 * swap 2 3) (evenFinitary ℕ) ∧
      Smallest (swap 0 1 * swap 2 3 * swap 4 5) (finitary ℕ) ∧
      Smallest (exchange 0) ⊤ ∧ Smallest (exchange 1000) ⊤ ∧
      ∀ m, (∀ k, m ≤ k → exchange m (2 * k) = 2 * k + 1 ∧ exchange m (2 * k + 1) = 2 * k) ∧
        ∀ n, n < 2 * m → exchange m n = n) ∧
    (∀ (G : Type*) [Group G] [Finite G] (φ : Perm ℕ →* G), φ = 1) ∧
    ((∀ σ, σ ∈ countable ↔ {x | σ x ≠ x}.Countable) ∧
      (⊥ < evenFinitary ℝ ∧ evenFinitary ℝ < finitary ℝ ∧ finitary ℝ < countable ∧
        countable < ⊤) ∧
      ((⊥ : Subgroup (Perm ℝ)).Normal ∧ (evenFinitary ℝ).Normal ∧ (finitary ℝ).Normal ∧
        countable.Normal ∧ (⊤ : Subgroup (Perm ℝ)).Normal) ∧
      5 ≤ {N : Subgroup (Perm ℝ) | N.Normal}.encard) := by
  have sw {a b : ℕ} (h : a ≠ b) : (swap a b).IsSwap := ⟨a, b, h, rfl⟩
  refine ⟨⟨?_, ?_, smallest_infinite (exchange_infinite 0),
    smallest_infinite (exchange_infinite 1000), exchange_apply⟩, fun G _ _ φ => trivial_hom φ,
    fun _ => Iff.rfl, ⟨bot_lt, even_lt, finitary_lt, countable_lt⟩,
    ⟨inferInstance, evenFinitary_normal ℝ, finitary_normal ℝ, countable_normal, inferInstance⟩, ?_⟩
  · refine smallest_even (mem_evenFinitary.2 ⟨[swap 0 1, swap 2 3], ?_, by decide, by simp⟩) ?_
    · intro τ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl <;> exact sw (by decide)
    · intro e
      exact absurd (Perm.congr_fun e 0) (by decide)
  · obtain ⟨a, b⟩ := odd_not_mem [swap 0 1, swap 2 3, swap 4 5] (by
      intro τ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl <;> exact sw (by decide)) (by decide)
    have e : [swap 0 1, swap 2 3, swap 4 5].prod = (swap 0 1 * swap 2 3 * swap 4 5 : Perm ℕ) := by
      simp [mul_assoc]
    rw [e] at a b
    exact smallest_odd a b
  · have h1 := bot_lt
    have h2 := even_lt
    have h3 := finitary_lt
    have h4 := countable_lt
    have five : ({⊥, evenFinitary ℝ, finitary ℝ, countable, ⊤} :
        Set (Subgroup (Perm ℝ))).encard = 5 := by
      rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_insert_of_notMem,
        Set.encard_pair h4.ne]
      · rfl
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨h3.ne, (h3.trans h4).ne⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨h2.ne, (h2.trans h3).ne, (h2.trans (h3.trans h4)).ne⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨h1.ne, (h1.trans h2).ne, (h1.trans (h2.trans h3)).ne,
          (h1.trans (h2.trans (h3.trans h4))).ne⟩
    rw [← five]
    refine Set.encard_le_encard ?_
    rintro N (rfl | rfl | rfl | rfl | rfl)
    exacts [Subgroup.normal_bot, evenFinitary_normal ℝ, finitary_normal ℝ, countable_normal,
      Subgroup.normal_top]

end Arche.Lessons.Next.N2Renaming.Place

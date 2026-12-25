import Arche.Lessons.First.W2Closure.Relation
import Arche.Developments.WhoSpeaksWhat.Claim3
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Arche.Drills.Items.WhoSpeaksWhat
open Arche.Polarity Arche.Lessons.First.W2Closure
open Arche.Developments.WhoSpeaksWhat.Claim3 (Space perp perp_eq perp_perp)

/-!
Certificates for the drills of `library/drills/dev.alg.closure.from-relation.who-speaks-what.yaml`.

A table `R` says which `x` in `X` fits which `y` in `Y`. The set `ρ(A)` of all `y` that fit every `x` in
`A` is `cols R A`, and the set `λ(B)` of all `x` that fit every `y` in `B` is `rows R B`.
-/

/-! ### Everything that fits -/

/-- The numbers from 1 to 12 that are divisible by every number in `A`. -/
def rho (A : Set ℕ) : Set ℕ := {y | (1 ≤ y ∧ y ≤ 12) ∧ ∀ a ∈ A, a ∣ y}

/-- The numbers from 1 to 12 that divide every number in `A`. -/
def lam (A : Set ℕ) : Set ℕ := {x | (1 ≤ x ∧ x ≤ 12) ∧ ∀ a ∈ A, x ∣ a}

/-- Drill `dev.alg.closure.from-relation.who-speaks-what/divisors-up-to-twelve`. The four sets are
`{12}`, `{1, 2, 3, 4, 6, 12}`, `{6, 12}` and `{1, 2, 3, 6}`, with 1, 6, 2 and 4 elements. -/
theorem divisors_up_to_twelve :
    ((rho {4, 6}).ncard = 1 ∧ (lam {12}).ncard = 6 ∧ (rho {2, 3}).ncard = 2 ∧
      (lam {6, 12}).ncard = 4) ∧
    rho {4, 6} = {12} ∧ lam {12} = {1, 2, 3, 4, 6, 12} ∧ rho {2, 3} = {6, 12} ∧
    lam {6, 12} = {1, 2, 3, 6} := by
  have h1 : rho {4, 6} = (({12} : Finset ℕ) : Set ℕ) := by
    ext y; simp [rho]; omega
  have h2 : lam {12} = (({1, 2, 3, 4, 6, 12} : Finset ℕ) : Set ℕ) := by
    ext y
    simp only [lam, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, Finset.mem_coe]
    constructor
    · rintro ⟨⟨h, h'⟩, hd⟩
      interval_cases y <;> revert hd <;> decide
    · intro h
      fin_cases h <;> decide
  have h3 : rho {2, 3} = (({6, 12} : Finset ℕ) : Set ℕ) := by
    ext y; simp [rho]; omega
  have h4 : lam {6, 12} = (({1, 2, 3, 6} : Finset ℕ) : Set ℕ) := by
    ext y
    simp only [lam, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff, forall_eq_or_imp,
      forall_eq, Finset.mem_coe]
    constructor
    · rintro ⟨⟨h, h'⟩, hd⟩
      interval_cases y <;> revert hd <;> decide
    · intro h
      fin_cases h <;> decide
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [h1, Set.ncard_coe_finset]; rfl
  · rw [h2, Set.ncard_coe_finset]; rfl
  · rw [h3, Set.ncard_coe_finset]; rfl
  · rw [h4, Set.ncard_coe_finset]; rfl
  · rw [h1]; simp
  · rw [h2]; simp
  · rw [h3]; simp
  · rw [h4]; simp

/-- The empty set demands nothing. -/
theorem cols_empty {X Y : Type*} (R : X → Y → Prop) : cols R ∅ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ h => h.elim

/-- To fit everything in a union means to fit everything in both parts. -/
theorem cols_union {X Y : Type*} (R : X → Y → Prop) (A A' : Set X) :
    cols R (A ∪ A') = cols R A ∩ cols R A' :=
  Set.ext fun _ => ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

/-- In a table in which nothing fits, only the empty set has something that fits. -/
theorem cols_false {X Y : Type*} (x : X) : cols (fun (_ : X) (_ : Y) => False) {x} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => h x rfl

/-- The example against the third rule. -/
theorem nothing_fits {X Y : Type*} [Nonempty Y] {x x' : X} (h : x ≠ x') :
    cols (fun (_ : X) (_ : Y) => False) ({x} ∩ {x'}) = Set.univ ∧
    cols (fun (_ : X) (_ : Y) => False) {x} ∪ cols (fun (_ : X) (_ : Y) => False) {x'} = ∅ ∧
    (Set.univ : Set Y) ≠ ∅ := by
  have : ({x} ∩ {x'} : Set X) = ∅ :=
    Set.eq_empty_of_forall_notMem fun z hz => h (hz.1.symm.trans hz.2)
  exact ⟨by rw [this, cols_empty], by rw [cols_false, cols_false, Set.union_empty],
    Set.univ_nonempty.ne_empty⟩

/-- Drill `dev.alg.closure.from-relation.who-speaks-what/which-rules-hold`. Options 1 and 3 hold for every
table and all subsets, options 0 and 2 do not. For every table a larger set has a smaller or equal `ρ`. If
nothing fits and `Y` is not empty, then for two different elements `x`, `x'` the third rule has all of `Y`
on the left and the empty set on the right. -/
theorem which_rules_hold :
    (¬ (∀ (X Y : Type) (R : X → Y → Prop) (A A' : Set X), A ⊆ A' → cols R A ⊆ cols R A') ∧
      (∀ (X Y : Type*) (R : X → Y → Prop) (A A' : Set X),
        cols R (A ∪ A') = cols R A ∩ cols R A') ∧
      ¬ (∀ (X Y : Type) (R : X → Y → Prop) (A A' : Set X),
        cols R (A ∩ A') = cols R A ∪ cols R A') ∧
      ∀ (X Y : Type*) (R : X → Y → Prop), cols R ∅ = Set.univ) ∧
    (∀ (X Y : Type*) (R : X → Y → Prop) (A A' : Set X), A ⊆ A' → cols R A' ⊆ cols R A) ∧
    ∀ (X Y : Type*) [Nonempty Y] (x x' : X), x ≠ x' →
      cols (fun (_ : X) (_ : Y) => False) ({x} ∩ {x'}) = Set.univ ∧
      cols (fun (_ : X) (_ : Y) => False) {x} ∪ cols (fun (_ : X) (_ : Y) => False) {x'} = ∅ ∧
      (Set.univ : Set Y) ≠ ∅ := by
  refine ⟨⟨fun h => ?_, fun X Y => cols_union, fun h => ?_, fun X Y => cols_empty⟩,
    fun X Y R A A' h => (reversing R).1 h, fun X Y _ x x' => nothing_fits⟩
  · have := h ℕ ℕ (fun _ _ => False) ∅ {1} (Set.empty_subset _)
    rw [cols_empty, cols_false] at this
    exact this (Set.mem_univ 0)
  · obtain ⟨h1, h2, h3⟩ := nothing_fits (Y := ℕ) (show (1 : ℕ) ≠ 2 by decide)
    exact h3 (h1.symm.trans ((h ℕ ℕ _ {1} {2}).trans h2))

/-! ### There and back -/

/-- The vector with the coordinates `a`, `b`, `c`. -/
noncomputable abbrev vec (a b c : ℝ) : Space := !₂[a, b, c]

/-- The multiples of `(0, 0, 1)` are the vectors perpendicular to the second set. -/
theorem perp_second : perp {vec 1 0 0, vec 0 1 0, vec 1 1 0} = {w | ∃ c : ℝ, w = c • vec 0 0 1} := by
  ext w
  simp only [perp, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  constructor
  · rintro ⟨h1, h2, -⟩
    simp [PiLp.inner_apply, Fin.sum_univ_three] at h1 h2
    refine ⟨w 2, ?_⟩
    ext i
    fin_cases i <;> simp [h1, h2]
  · rintro ⟨c, rfl⟩
    simp [PiLp.inner_apply, Fin.sum_univ_three]

theorem vec_ne {a b c : ℝ} (h : a ≠ 0 ∨ c ≠ 0) : vec a b c ≠ 0 := by
  intro e
  have h0 := congrArg (fun v : Space => v 0) e
  have h2 := congrArg (fun v : Space => v 2) e
  simp at h0 h2
  exact h.elim (· h0) (· h2)

theorem span_first : Submodule.span ℝ {vec 1 0 0, vec 2 0 0} = Submodule.span ℝ {vec 1 0 0} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (by simp))
  rintro x (rfl | rfl)
  · exact Submodule.mem_span_singleton_self _
  · refine Submodule.mem_span_singleton.2 ⟨2, ?_⟩
    ext i
    fin_cases i <;> simp

theorem perp_first : perp {vec 1 0 0, vec 2 0 0} = perp {vec 1 0 0} := by
  rw [perp_eq, perp_eq, span_first]

/-- Drill `dev.alg.closure.from-relation.who-speaks-what/perpendicular-twice`. For every set `A` of vectors
of space `(A^⊥)^⊥` is the span of `A`, and in the three cases the span has the dimension 1, 2 and 0. In the
first case `A^⊥` is a plane, and only the multiples of `(1, 0, 0)` are perpendicular to all of it; in the
second `A^⊥` consists of the multiples of `(0, 0, 1)`; for the empty set `A^⊥` is everything, and only `0`
is perpendicular to everything. -/
theorem perpendicular_twice :
    (∀ A : Set Space, perp (perp A) = (Submodule.span ℝ A : Set Space)) ∧
    (Module.finrank ℝ (Submodule.span ℝ {vec 1 0 0, vec 2 0 0}) = 1 ∧
      Module.finrank ℝ (Submodule.span ℝ {vec 1 0 0, vec 0 1 0, vec 1 1 0}) = 2 ∧
      Module.finrank ℝ (Submodule.span ℝ (∅ : Set Space)) = 0) ∧
    ((∃ E : Submodule ℝ Space, (E : Set Space) = perp {vec 1 0 0, vec 2 0 0} ∧
        Module.finrank ℝ E = 2) ∧
      perp (perp {vec 1 0 0, vec 2 0 0}) = {w | ∃ c : ℝ, w = c • vec 1 0 0}) ∧
    perp {vec 1 0 0, vec 0 1 0, vec 1 1 0} = {w | ∃ c : ℝ, w = c • vec 0 0 1} ∧
    (∀ v : Space, inner ℝ v (0 : Space) = 0) ∧
    perp ∅ = Set.univ ∧ perp Set.univ = {0} := by
  have h1 : vec 1 0 0 ≠ 0 := vec_ne (.inl one_ne_zero)
  have h3 : vec 0 0 1 ≠ 0 := vec_ne (.inr one_ne_zero)
  obtain ⟨-, -, third, -⟩ := Arche.Developments.WhoSpeaksWhat.Claim3.certificate.{0}
  have e : perp ∅ = Set.univ := Set.eq_univ_of_forall fun _ _ h => h.elim
  refine ⟨perp_perp, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, perp_second, fun v => inner_zero_right v, e, ?_⟩
  · rw [span_first, finrank_span_singleton h1]
  · have h := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ {vec 1 0 0, vec 0 1 0, vec 1 1 0})
    have hs : (Submodule.span ℝ {vec 1 0 0, vec 0 1 0, vec 1 1 0})ᗮ =
        Submodule.span ℝ {vec 0 0 1} := by
      apply SetLike.coe_injective
      rw [← perp_eq, perp_second]
      ext w
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact exists_congr fun c => eq_comm
    rw [hs, finrank_span_singleton h3, finrank_euclideanSpace_fin] at h
    omega
  · rw [Submodule.span_empty, finrank_bot]
  · rw [perp_first]
    exact (third _ h1).1
  · rw [perp_first]
    exact (third _ h1).2
  · rw [← e, perp_perp, Submodule.span_empty, Submodule.bot_coe]

/-- The numbers 1, 2, 3. -/
def three : Finset ℕ := {1, 2, 3}

section Count
variable (R : ℕ → ℕ → Prop) [DecidableRel R]

/-- All `x` that fit every `y` in `B`. -/
def fitAll (B : Finset ℕ) : Finset ℕ := three.filter fun x => ∀ y ∈ B, R x y

/-- First all `y` that fit every `x` in `A`, and then all `x` that fit every one of these `y`. -/
def back (A : Finset ℕ) : Finset ℕ := fitAll R (three.filter fun y => ∀ x ∈ A, R x y)

/-- The subsets that come back unchanged. -/
def unchanged : Finset (Finset ℕ) := three.powerset.filter fun A => back R A = A

end Count

/-- Drill `dev.alg.closure.from-relation.who-speaks-what/count-what-comes-back`. Of the 8 subsets of
`{1, 2, 3}` there come back unchanged 8, 5 and 3. For every table on any two sets these are the sets that
consist of all `x` that fit everything in some set `B`. If different numbers fit, the set that belongs to
`B` is the complement of `B`. If equal numbers fit, it is `X` for the empty set, `{b}` for `{b}`, and empty
as soon as `B` has two elements. In the last case the sets are `X`, `{1, 2}` and `{1}`. -/
theorem count_what_comes_back :
    (three.powerset.card = 8 ∧ (unchanged (· ≠ ·)).card = 8 ∧ (unchanged (· = ·)).card = 5 ∧
      (unchanged (· ≤ ·)).card = 3) ∧
    (∀ (X Y : Type*) (R : X → Y → Prop) (A : Set X),
      rows R (cols R A) = A ↔ ∃ B, rows R B = A) ∧
    (∀ B ∈ three.powerset, fitAll (· ≠ ·) B = three \ B) ∧
    (fitAll (· = ·) ∅ = three ∧ (∀ b ∈ three, fitAll (· = ·) {b} = {b}) ∧
      (∀ B ∈ three.powerset, 2 ≤ B.card → fitAll (· = ·) B = ∅) ∧
      unchanged (· = ·) = {{1, 2, 3}, {1}, {2}, {3}, ∅}) ∧
    unchanged (· ≤ ·) = {{1, 2, 3}, {1, 2}, {1}} := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun X Y R A => (images R A ∅).1, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    decide +kernel

/-! ### Find the table -/

/-- The map `f` comes from a table. -/
def FromTable (f : Set ℕ → Set ℕ) : Prop :=
  ∃ R : ℕ → ℕ → Prop, ∀ A, f A = {y | ∀ x ∈ A, R x y}

/-- Drill `dev.alg.closure.from-relation.who-speaks-what/which-come-from-a-table`. Options 0, 1 and 4 come
from a table, options 2 and 3 do not. The tables are `x ≤ y`, `x ≠ y` and "`x + y` is even". A map that
comes from a table sends the empty set to everything, which the third does not; and if it sends each set
with one element to everything, then it sends `ℕ` to everything, which the fourth does not. -/
theorem which_come_from_a_table :
    (FromTable (fun A => {y | ∀ x ∈ A, x ≤ y}) ∧ FromTable (fun A => Set.univ \ A) ∧
      ¬ FromTable (fun A => A) ∧
      (∀ f : Set ℕ → Set ℕ, (∀ A, A.Finite → f A = Set.univ) → (∀ A, ¬ A.Finite → f A = ∅) →
        ¬ FromTable f) ∧
      FromTable (fun A => {y | ∀ x ∈ A, Even (x + y)})) ∧
    (∀ A : Set ℕ, Set.univ \ A = {y | ∀ x ∈ A, x ≠ y}) ∧
    (∀ f, FromTable f → f ∅ = Set.univ) ∧
    (∀ f, FromTable f → (∀ x, f {x} = Set.univ) → f Set.univ = Set.univ) := by
  have compl : ∀ A : Set ℕ, Set.univ \ A = {y | ∀ x ∈ A, x ≠ y} := fun A => Set.ext fun y =>
    ⟨fun h x hx e => h.2 (e ▸ hx), fun h => ⟨trivial, fun hy => h y hy rfl⟩⟩
  have empty : ∀ f, FromTable f → f ∅ = Set.univ := by
    rintro f ⟨R, h⟩
    rw [h]
    exact Set.eq_univ_of_forall fun _ _ hx => hx.elim
  have single : ∀ f, FromTable f → (∀ x, f {x} = Set.univ) → f Set.univ = Set.univ := by
    rintro f ⟨R, h⟩ h1
    rw [h]
    refine Set.eq_univ_of_forall fun y x _ => ?_
    have hy : y ∈ f {x} := h1 x ▸ Set.mem_univ y
    rw [h] at hy
    exact hy x rfl
  refine ⟨⟨⟨_, fun _ => rfl⟩, ⟨_, compl⟩, fun h => ?_, fun f h1 h2 h => ?_, ⟨_, fun _ => rfl⟩⟩,
    compl, empty, single⟩
  · exact Set.empty_ne_univ (empty _ h)
  · have := single f h fun x => h1 _ (Set.finite_singleton x)
    rw [h2 _ Set.infinite_univ] at this
    exact Set.empty_ne_univ this

/-- The pairs of maps that the last drill counts. -/
abbrev Pairs (X Y : Type*) : Type _ :=
  {p : (Set X → Set Y) × (Set Y → Set X) // ∀ A B, B ⊆ p.1 A ↔ A ⊆ p.2 B}

/-- The tables on `X` and `Y` and these pairs correspond to each other. -/
def tables (X Y : Type*) : (X → Y → Prop) ≃ Pairs X Y where
  toFun R := ⟨(cols R, rows R), rectangle R⟩
  invFun p := Relation.rel p.1.1
  left_inv _ := (Relation.determined rfl).symm
  right_inv p := Subtype.ext (Prod.ext (Relation.left p.2).symm (Relation.right p.2).symm)

/-- There are as many pairs as tables, and each of the `m * n` cells is marked or not. -/
theorem count (X Y : Type*) [Finite X] [Finite Y] :
    Nat.card (Pairs X Y) = 2 ^ (Nat.card X * Nat.card Y) := by
  rw [← Nat.card_congr (tables X Y), Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Prop),
    Fintype.card_prop, ← pow_mul, mul_comm]

/-- Drill `dev.alg.closure.from-relation.who-speaks-what/how-many-connections`. For finite sets with `m` and
`n` elements there are `2 ^ (m * n)` pairs, so 2 for one element each, and 64 for two and three. Each pair
comes from exactly one table, for all sets `X` and `Y`, and each table gives a pair. -/
theorem how_many_connections :
    ((∀ (X Y : Type*) [Finite X] [Finite Y], Nat.card X = 1 → Nat.card Y = 1 →
        Nat.card (Pairs X Y) = 2) ∧
      ∀ (X Y : Type*) [Finite X] [Finite Y], Nat.card X = 2 → Nat.card Y = 3 →
        Nat.card (Pairs X Y) = 64) ∧
    (∀ (X Y : Type*) [Finite X] [Finite Y],
      Nat.card (Pairs X Y) = 2 ^ (Nat.card X * Nat.card Y)) ∧
    ∀ X Y : Type*, (∀ p : Pairs X Y, ∃! R : X → Y → Prop, p.1.1 = cols R ∧ p.1.2 = rows R) ∧
      ∀ (R : X → Y → Prop) (A : Set X) (B : Set Y), B ⊆ cols R A ↔ A ⊆ rows R B := by
  refine ⟨⟨?_, ?_⟩, fun X Y => count X Y, fun X Y => ⟨fun p => ?_, rectangle⟩⟩
  · intro X Y _ _ hX hY
    rw [count, hX, hY]
    norm_num
  · intro X Y _ _ hX hY
    rw [count, hX, hY]
    norm_num
  · exact ⟨Relation.rel p.1.1, ⟨Relation.left p.2, Relation.right p.2⟩,
      fun R hR => Relation.determined hR.1⟩

end Arche.Drills.Items.WhoSpeaksWhat

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic
import Arche.Drills.Json

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Relation

open Arche.Drills.Json

/-!
Certificate and rows for the drill family `relation`: `a ∼ b` when `a⁻¹ b ∈ S`, for a subset `S`
of a group.
-/

section General

variable {G : Type*} [Group G]

/-- `a ∼ b` when `-a + b ∈ S`. -/
def addRel {A : Type*} [AddGroup A] (S : Set A) (a b : A) : Prop := -a + b ∈ S

/-- `a ∼ b` when `a⁻¹ * b ∈ S`. -/
@[to_additive existing addRel]
def rel (S : Set G) (a b : G) : Prop := a⁻¹ * b ∈ S

@[to_additive addRefl_iff]
theorem refl_iff (S : Set G) : (∀ a, rel S a a) ↔ (1 : G) ∈ S := by simp [rel]

/-- Without the neutral element nothing is related to itself. -/
@[to_additive addNot_refl]
theorem not_refl (S : Set G) (h : (1 : G) ∉ S) (a : G) : ¬ rel S a a := by simpa [rel] using h

@[to_additive addSymm_iff]
theorem symm_iff (S : Set G) : (∀ a b, rel S a b → rel S b a) ↔ ∀ s ∈ S, s⁻¹ ∈ S := by
  constructor
  · intro h s hs
    simpa [rel] using h 1 s (by simpa [rel] using hs)
  · intro h a b hab
    simpa [rel] using h _ hab

@[to_additive addTrans_iff]
theorem trans_iff (S : Set G) :
    (∀ a b c, rel S a b → rel S b c → rel S a c) ↔ ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S := by
  constructor
  · intro h s hs t ht
    simpa [rel] using h 1 s (s * t) (by simpa [rel] using hs) (by simpa [rel] using ht)
  · intro h a b c hab hbc
    simpa [rel, mul_assoc] using h _ hab _ hbc

/-- When all three hold, `S` is a subgroup and the classes are its left cosets. -/
@[to_additive]
theorem subgroup_of_all (S : Set G) (h1 : (1 : G) ∈ S) (h2 : ∀ s ∈ S, s⁻¹ ∈ S)
    (h3 : ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S) :
    ∃ H : Subgroup G, (H : Set G) = S ∧ ∀ a, {b | rel S a b} = a • (H : Set G) := by
  refine ⟨⟨⟨⟨S, fun {a b} ha hb => h3 a ha b hb⟩, h1⟩, fun {a} ha => h2 a ha⟩, rfl, fun a => ?_⟩
  ext b
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  rfl

end General

/-- One case. `neg` is `(s, t)` with `s ∈ S` and `-s = t ∉ S`; `sum` is `(s, t, u)` with `s, t ∈ S`
and `s + t = u ∉ S`. -/
structure Row where
  n : ℕ
  S : List ℕ
  neg : Option (ℕ × ℕ)
  sum : Option (ℕ × ℕ × ℕ)
  key : List ℕ

/-- The first `s ∈ S` whose negative is not in `S`. -/
def negWitness (n : ℕ) (S : List ℕ) : Option (ℕ × ℕ) :=
  (S.map fun s => (s, (n - s) % n)).find? fun p => p.2 ∉ S

/-- The first pair in `S` whose sum is not in `S`; two different elements if possible. -/
def sumWitness (n : ℕ) (S : List ℕ) : Option (ℕ × ℕ × ℕ) :=
  let pairs := S.flatMap fun s => S.map fun t => (s, t, (s + t) % n)
  (pairs.filter (fun p => p.1 < p.2.1) ++ pairs.filter fun p => p.1 = p.2.1).find?
    fun p => p.2.2 ∉ S

def mkRow (n : ℕ) (S : List ℕ) : Row :=
  let neg := negWitness n S
  let sum := sumWitness n S
  let holds := (if 0 ∈ S then [0] else []) ++ (if neg = none then [1] else [])
    ++ (if sum = none then [2] else [])
  ⟨n, S, neg, sum, if holds = [] then [3] else holds⟩

/-- `n` is 5 or 6, and `S` runs over the subsets with 1 to 4 elements. -/
def rows : List Row :=
  [5, 6].flatMap fun n =>
    [1, 2, 3, 4].flatMap fun k => ((List.range n).sublistsLen k).reverse.map (mkRow n)

/-- The subset of `ℤ/n` that a list of numbers describes. -/
def set (n : ℕ) (S : List ℕ) : Set (ZMod n) := {x | x.val ∈ S}

/-- What is checked in a row, in terms of numbers. -/
def Checked (r : Row) : Prop :=
  0 < r.n ∧ (∀ s ∈ r.S, s < r.n) ∧ r.S.Nodup ∧ (1 ≤ r.S.length ∧ r.S.length ≤ 4) ∧
  (0 ∈ r.key ↔ 0 ∈ r.S) ∧
  (1 ∈ r.key ↔ ∀ s ∈ r.S, (r.n - s) % r.n ∈ r.S) ∧
  (2 ∈ r.key ↔ ∀ s ∈ r.S, ∀ t ∈ r.S, (s + t) % r.n ∈ r.S) ∧
  (3 ∈ r.key ↔ 0 ∉ r.key ∧ 1 ∉ r.key ∧ 2 ∉ r.key) ∧
  (∀ i ∈ r.key, i < 4)

/-- The same for the elements that the explanation names. -/
def WitnessesChecked (r : Row) : Prop :=
  (r.neg = none ↔ 1 ∈ r.key) ∧ (r.sum = none ↔ 2 ∈ r.key) ∧
  (∀ p ∈ r.neg.toList, p.1 ∈ r.S ∧ (r.n - p.1) % r.n = p.2 ∧ p.2 ∉ r.S) ∧
  (∀ p ∈ r.sum.toList, p.1 ∈ r.S ∧ p.2.1 ∈ r.S ∧ (p.1 + p.2.1) % r.n = p.2.2 ∧ p.2.2 ∉ r.S)

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
instance (r : Row) : Decidable (Checked r) := by unfold Checked; infer_instance

instance (r : Row) : Decidable (WitnessesChecked r) := by unfold WitnessesChecked; infer_instance

theorem rows_ok : ∀ r ∈ rows, Checked r ∧ WitnessesChecked r := by decide +kernel

/-- There are `30 + 56` cases, all different: every subset with 1 to 4 elements, once. -/
theorem rows_cases : (rows.map fun r => (r.n, r.S)).Nodup ∧ rows.length = 86 ∧
    ∀ r ∈ rows, (r.n = 5 ∨ r.n = 6) ∧ r.S.Pairwise (· < ·) := by decide +kernel

/-- What a row says to the reader, in `ℤ/n`. -/
def Meaning (r : Row) : Prop :=
  (0 ∈ r.key ↔ ∀ a, addRel (set r.n r.S) a a) ∧
  (1 ∈ r.key ↔ ∀ a b, addRel (set r.n r.S) a b → addRel (set r.n r.S) b a) ∧
  (2 ∈ r.key ↔ ∀ a b c, addRel (set r.n r.S) a b → addRel (set r.n r.S) b c →
    addRel (set r.n r.S) a c) ∧
  (3 ∈ r.key ↔ 0 ∉ r.key ∧ 1 ∉ r.key ∧ 2 ∉ r.key) ∧
  (∀ i ∈ r.key, i < 4) ∧
  (0 ∉ r.key → ∀ a, ¬ addRel (set r.n r.S) a a) ∧
  (r.neg = none ↔ 1 ∈ r.key) ∧ (r.sum = none ↔ 2 ∈ r.key) ∧
  (∀ p ∈ r.neg, (p.1 : ZMod r.n) ∈ set r.n r.S ∧ -(p.1 : ZMod r.n) = p.2 ∧
    (p.2 : ZMod r.n) ∉ set r.n r.S ∧
    addRel (set r.n r.S) 0 p.1 ∧ ¬ addRel (set r.n r.S) p.1 0) ∧
  (∀ p ∈ r.sum, (p.1 : ZMod r.n) ∈ set r.n r.S ∧ (p.2.1 : ZMod r.n) ∈ set r.n r.S ∧
    (p.1 : ZMod r.n) + p.2.1 = p.2.2 ∧ (p.2.2 : ZMod r.n) ∉ set r.n r.S)

theorem mem_set {n : ℕ} {S : List ℕ} {s : ℕ} (h : s < n) : (s : ZMod n) ∈ set n S ↔ s ∈ S := by
  simp [set, ZMod.val_natCast, Nat.mod_eq_of_lt h]

theorem neg_cast {n s : ℕ} (h : s ≤ n) : -(s : ZMod n) = (((n - s) % n : ℕ) : ZMod n) := by
  rw [ZMod.natCast_mod, Nat.cast_sub h]; simp

theorem add_cast (n s t : ℕ) : (s : ZMod n) + t = (((s + t) % n : ℕ) : ZMod n) := by
  rw [ZMod.natCast_mod]; simp

theorem forall_set {n : ℕ} [NeZero n] {S : List ℕ} (hS : ∀ s ∈ S, s < n) (P : ZMod n → Prop) :
    (∀ x ∈ set n S, P x) ↔ ∀ s ∈ S, P (s : ZMod n) := by
  constructor
  · intro h s hs
    exact h _ ((mem_set (hS s hs)).2 hs)
  · intro h x hx
    have := h x.val hx
    rwa [ZMod.natCast_zmod_val] at this

theorem meaning_of_checked (r : Row) (h : Checked r ∧ WitnessesChecked r) :
    Meaning r := by
  obtain ⟨⟨hn, hS, -, -, h0, h1, h2, h3, h4⟩, hneg, hsum, wneg, wsum⟩ := h
  have : NeZero r.n := ⟨hn.ne'⟩
  have hz : (0 : ZMod r.n) ∈ set r.n r.S ↔ 0 ∈ r.S := by simp [set]
  refine ⟨?_, ?_, ?_, h3, h4, ?_, hneg, hsum, ?_, ?_⟩
  · rw [addRefl_iff, hz, h0]
  · rw [addSymm_iff, forall_set hS, h1]
    refine forall₂_congr fun s hs => ?_
    rw [neg_cast (hS s hs).le, mem_set (Nat.mod_lt _ hn)]
  · rw [addTrans_iff, forall_set hS, h2]
    refine forall₂_congr fun s _ => ?_
    rw [forall_set hS]
    refine forall₂_congr fun t _ => ?_
    rw [add_cast, mem_set (Nat.mod_lt _ hn)]
  · intro h
    exact addNot_refl _ (by rwa [hz, ← h0])
  · intro p hp
    obtain ⟨a, b, c⟩ := wneg p (Option.mem_toList.2 hp)
    have hp2 : p.2 < r.n := b ▸ Nat.mod_lt _ hn
    have e : -(p.1 : ZMod r.n) = p.2 := by rw [neg_cast (hS _ a).le, b]
    refine ⟨(mem_set (hS _ a)).2 a, e, by rwa [mem_set hp2], ?_, ?_⟩
    · simpa [addRel] using (mem_set (hS _ a)).2 a
    · rw [addRel, add_zero, e, mem_set hp2]; exact c
  · intro p hp
    obtain ⟨a, b, c, d⟩ := wsum p (Option.mem_toList.2 hp)
    have hp2 : p.2.2 < r.n := c ▸ Nat.mod_lt _ hn
    exact ⟨(mem_set (hS _ a)).2 a, (mem_set (hS _ b)).2 b, by rw [add_cast, c],
      by rwa [mem_set hp2]⟩

/-- Certificate of the family `relation`. For every group and every subset: when the relation is
reflexive, symmetric and transitive, and that all three together make `S` a subgroup whose cosets
are the classes. Then, for each row, that the key holds the places of the true options and no other,
and that the elements named in the explanation do what it says. -/
theorem certificate :
    (∀ (G : Type*) [Group G] (S : Set G),
      ((∀ a, rel S a a) ↔ (1 : G) ∈ S) ∧
      ((1 : G) ∉ S → ∀ a, ¬ rel S a a) ∧
      ((∀ a b, rel S a b → rel S b a) ↔ ∀ s ∈ S, s⁻¹ ∈ S) ∧
      ((∀ a b c, rel S a b → rel S b c → rel S a c) ↔ ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S) ∧
      ((1 : G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → (∀ s ∈ S, ∀ t ∈ S, s * t ∈ S) →
        ∃ H : Subgroup G, (H : Set G) = S ∧ ∀ a, {b | rel S a b} = a • (H : Set G))) ∧
    (∀ r ∈ rows, Meaning r ∧
      (0 ∈ r.key → 1 ∈ r.key → 2 ∈ r.key → ∃ H : AddSubgroup (ZMod r.n),
        (H : Set (ZMod r.n)) = set r.n r.S ∧
        ∀ a, {b | addRel (set r.n r.S) a b} = a +ᵥ (H : Set (ZMod r.n)))) := by
  refine ⟨fun G _ S => ⟨refl_iff S, not_refl S, symm_iff S, trans_iff S, subgroup_of_all S⟩,
    fun r hr => ?_⟩
  have m := meaning_of_checked r (rows_ok r hr)
  refine ⟨m, fun h0 h1 h2 => ?_⟩
  exact addSubgroup_of_all _ ((addRefl_iff _).1 (m.1.1 h0)) ((addSymm_iff _).1 (m.2.1.1 h1))
    ((addTrans_iff _).1 (m.2.2.1.1 h2))

def Row.json (r : Row) : String :=
  let refl := if 0 ∈ r.S then "$0$ is in $S$, so each $a$ is related to itself."
    else "$0$ is not in $S$, so nothing is related to itself."
  let sym := match r.neg with
    | none => "$S$ contains the negative of each of its elements."
    | some (s, t) =>
      s!"${s}$ is in $S$ and $-{s} = {t}$ is not: $0 \\sim {s}$ but not ${s} \\sim 0$."
  let trans := match r.sum with
    | none => "$S$ is closed under addition."
    | some (s, t, u) =>
      if s = t then s!"${s}$ is in $S$ and ${s} + {s} = {u}$ is not."
      else s!"${s}$ and ${t}$ are in $S$ and their sum ${u}$ is not."
  rowObject s!"n{r.n}-S{"_".intercalate (r.S.map toString)}" "Z/n"
    (some (if r.key = [0, 1, 2] then "subgroup" else "other"))
    [("n", toString r.n), ("S", elements r.S), ("refl", refl), ("sym", sym), ("trans", trans)]
    none (numbers r.key)

def print : IO Unit := printRows (rows.map Row.json)

end Arche.Drills.Relation

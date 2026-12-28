import Arche.Lessons.Next.N2Letters.Nails

/-! # Commutators of commutators

Certificate for `x.grp.letters.shorter-cord.solution`. Words, commutators and the homomorphism `kill i`
that replaces the letter `i` by `e` are those of the file on `grp.letters.nails`. -/

namespace Arche.Lessons.Next.N2Letters.ShorterCord

open FreeGroup (IsReduced)
open Nails

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- The letter `x` occurs in the word `u`, itself or as its inverse. -/
def Occurs (x : X) (u : List (X × Bool)) : Prop := ∃ b, (x, b) ∈ u

/-- The property of Step 1: the word is reduced, not empty, and becomes `e` when any one of its
letters is replaced by `e`. -/
structure Cord (u : List (X × Bool)) : Prop where
  reduced : IsReduced u
  ne_nil : u ≠ []
  falls : ∀ x, Occurs x u → kill x (FreeGroup.mk u) = 1

/-- Replacing a letter that does not occur changes nothing. -/
theorem kill_of_not_occurs {x : X} {u : List (X × Bool)} (h : ¬ Occurs x u) :
    kill x (FreeGroup.mk u) = FreeGroup.mk u := by
  induction u with
  | nil => exact map_one _
  | cons a u ih =>
    obtain ⟨y, b⟩ := a
    have hy : y ≠ x := by
      rintro rfl
      exact h ⟨b, List.mem_cons_self⟩
    have hu : ¬ Occurs x u := fun ⟨c, hc⟩ => h ⟨c, List.mem_cons_of_mem _ hc⟩
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, ih hu]
    congr 1
    cases b
    · have : FreeGroup.mk [(y, false)] = (FreeGroup.of y)⁻¹ := rfl
      rw [this, map_inv, kill_other hy]
    · exact kill_other hy

/-- Step 1. If `u` and `v` have the property and no letter in common, `u v u⁻¹ v⁻¹` has it too. -/
theorem Cord.commutator {u v : List (X × Bool)} (hu : Cord u) (hv : Cord v)
    (apart : ∀ a ∈ u, ∀ b ∈ v, a.1 ≠ b.1) : Cord (commutator u v) where
  reduced := reduced_commutator hu.reduced hv.reduced hu.ne_nil hv.ne_nil apart
  ne_nil := by simp [Nails.commutator, hu.ne_nil]
  falls x hx := by
    rw [mk_commutator, map_mul, map_mul, map_mul, map_inv, map_inv]
    have either : Occurs x u ∨ Occurs x v := by
      obtain ⟨b, hb⟩ := hx
      simp only [Nails.commutator, List.mem_append] at hb
      rcases hb with h | h | h | h
      exacts [.inl ⟨b, h⟩, .inr ⟨b, h⟩, .inl (mem_invRev h), .inr (mem_invRev h)]
    rcases either with h | h
    · have no : ¬ Occurs x v := fun ⟨c, hc⟩ => apart _ h.choose_spec _ hc rfl
      rw [hu.falls x h, kill_of_not_occurs no]
      group
    · have no : ¬ Occurs x u := fun ⟨c, hc⟩ => apart _ hc _ h.choose_spec rfl
      rw [hv.falls x h, kill_of_not_occurs no]
      group

/-- A single letter has the property. -/
theorem Cord.letter (x : X) : Cord [(x, true)] where
  reduced := FreeGroup.IsReduced.singleton
  ne_nil := by simp
  falls y hy := by
    obtain ⟨b, hb⟩ := hy
    obtain rfl : y = x := by simpa using congrArg Prod.fst (List.mem_singleton.mp hb)
    exact kill_self y

/-- Writing a word in other letters. -/
def rename (f : X → Y) (u : List (X × Bool)) : List (Y × Bool) := u.map fun a => (f a.1, a.2)

theorem Cord.rename {f : X → Y} (hf : Function.Injective f) {u : List (X × Bool)} (hu : Cord u) :
    Cord (rename f u) where
  reduced := reduced_map hf hu.reduced
  ne_nil := by simpa [ShorterCord.rename] using hu.ne_nil
  falls y hy := by
    obtain ⟨b, hb⟩ := hy
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hb
    obtain rfl : f a.1 = y := congrArg Prod.fst e
    have : FreeGroup.mk (ShorterCord.rename f u) = FreeGroup.map f (FreeGroup.mk u) :=
      FreeGroup.map.mk.symm
    rw [this, kill_present hf, hu.falls _ ⟨a.2, ha⟩, map_one]

/-- Step 2. The word `u v u⁻¹ v⁻¹` with `u = x₁ x₂ x₁⁻¹ x₂⁻¹` and `v = x₃ x₄ x₃⁻¹ x₄⁻¹`; the letters
are the elements `0, 1, 2, 3` of `Fin 4`. -/
def four : List (Fin 4 × Bool) :=
  commutator (commutator [(0, true)] [(1, true)]) (commutator [(2, true)] [(3, true)])

theorem four_cord : Cord four :=
  ((Cord.letter 0).commutator (.letter 1) (by decide)).commutator
    ((Cord.letter 2).commutator (.letter 3) (by decide)) (by decide)

/-- The first and the second half of `2^(k+1)` letters. -/
def first (k : ℕ) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) := ⟨i, by have := i.2; rw [pow_succ]; omega⟩

@[inherit_doc first]
def second (k : ℕ) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + i, by have := i.2; rw [pow_succ]; omega⟩

theorem first_injective (k : ℕ) : Function.Injective (first k) := fun i j h =>
  Fin.ext (by simpa [first] using h)

theorem second_injective (k : ℕ) : Function.Injective (second k) := fun i j h =>
  Fin.ext (by simpa [second] using h)

/-- Step 3. For one letter the word `x₁`; for `2^(k+1)` letters the word for `2^k` letters, written
once in the first half and once in the second half, and the commutator of the two. -/
def cord : (k : ℕ) → List (Fin (2 ^ k) × Bool)
  | 0 => [(0, true)]
  | k + 1 => commutator (rename (first k) (cord k)) (rename (second k) (cord k))

theorem cord_cord (k : ℕ) : Cord (cord k) := by
  induction k with
  | zero => exact Cord.letter _
  | succ k ih =>
    refine (ih.rename (first_injective k)).commutator (ih.rename (second_injective k)) ?_
    intro a ha b hb e
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hb
    have e' : (c.1 : ℕ) = 2 ^ k + d.1 := congrArg Fin.val e
    have := c.1.2
    omega

/-- Step 3. The number of letters is `4 · 4^k = 4^(k+1)`. -/
theorem cord_length (k : ℕ) : (cord k).length = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cord, length_commutator, rename, rename, List.length_map, List.length_map, ih, pow_succ]
    omega

/-- All `2^k` letters occur in the word. -/
theorem cord_occurs (k : ℕ) (i : Fin (2 ^ k)) : Occurs i (cord k) := by
  induction k with
  | zero =>
    have : Subsingleton (Fin (2 ^ 0)) := inferInstanceAs (Subsingleton (Fin 1))
    exact ⟨true, by rw [Subsingleton.elim i 0]; exact List.mem_singleton_self _⟩
  | succ k ih =>
    by_cases h : (i : ℕ) < 2 ^ k
    · obtain ⟨b, hb⟩ := ih ⟨i, h⟩
      exact ⟨b, List.mem_append_left _ (List.mem_map.mpr ⟨_, hb, rfl⟩)⟩
    · have lt := i.2
      have two : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
      obtain ⟨b, hb⟩ := ih ⟨i - 2 ^ k, by omega⟩
      refine ⟨b, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hb, ?_⟩))⟩
      exact Prod.ext (Fin.ext (by simp only [second]; omega)) rfl

/-- `x.grp.letters.shorter-cord.solution`. The word `w₄` has `22` letters. (a) The word `four` is
reduced, has `16` letters, and becomes `e` when any one of the four letters is replaced by `e`.
(b) For `n = 2^k` letters there is such a word with `n²` letters, and it is not `e`. -/
theorem shorter_cord :
    (Nails.word 3).length = 22 ∧
    (IsReduced four ∧ four.length = 16 ∧ ∀ i, kill i (FreeGroup.mk four) = 1) ∧
    ∀ k n, n = 2 ^ k → ∃ u : List (Fin n × Bool), IsReduced u ∧ u.length = n ^ 2 ∧
      FreeGroup.mk u ≠ 1 ∧ ∀ i, kill i (FreeGroup.mk u) = 1 := by
  refine ⟨by rw [Nails.length]; rfl, ⟨four_cord.reduced, by decide, fun i =>
    four_cord.falls i (by unfold Occurs; revert i; decide)⟩, ?_⟩
  rintro k n rfl
  have c := cord_cord k
  refine ⟨cord k, c.reduced, ?_, ne_one c.reduced c.ne_nil, fun i => c.falls i (cord_occurs k i)⟩
  rw [cord_length, ← pow_mul, mul_comm, pow_mul]
  norm_num

end Arche.Lessons.Next.N2Letters.ShorterCord

import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Tactic

open Ordinal
open scoped Ordinal

namespace Arche.Lessons.Next.N8Ordinals.Purse

universe u

/-- A purse with `g` gold, `s` silver and `c` copper coins. -/
structure Coins where
  g : ℕ
  s : ℕ
  c : ℕ

/-- One move: a gold coin is paid for `m` silver coins, a silver coin for `m` copper coins, or a
copper coin for nothing. -/
inductive Move : Coins → Coins → Prop
  | gold (g s c m : ℕ) : Move ⟨g + 1, s, c⟩ ⟨g, s + m, c⟩
  | silver (g s c m : ℕ) : Move ⟨g, s + 1, c⟩ ⟨g, s, c + m⟩
  | copper (g s c : ℕ) : Move ⟨g, s, c + 1⟩ ⟨g, s, c⟩

/-- `Play n x y`: one can play `n` moves from `x` and then has the purse `y`. -/
inductive Play : ℕ → Coins → Coins → Prop
  | stop (x : Coins) : Play 0 x x
  | move {n : ℕ} {x y z : Coins} : Move x y → Play n y z → Play (n + 1) x z

/-- The value `ω ^ 2 * g + ω * s + c`. -/
noncomputable def value (x : Coins) : Ordinal.{u} := ω ^ 2 * x.g + ω * x.s + x.c

/-- Step 1, a silver coin. -/
lemma silver_lt (s k : ℕ) : (ω * s + k : Ordinal.{u}) < ω * (s + 1 : ℕ) := by
  rw [Nat.cast_succ, mul_add_one]
  exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 k)

/-- Step 1, a gold coin. -/
lemma gold_lt (g s c : ℕ) :
    (ω ^ 2 * g + ω * s + c : Ordinal.{u}) < ω ^ 2 * (g + 1 : ℕ) := by
  rw [Nat.cast_succ, mul_add_one, add_assoc]
  refine (add_lt_add_iff_left _).mpr ((silver_lt s c).trans ?_)
  rw [pow_two]
  exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) omega0_pos

/-- Step 1. Each move makes the value smaller. -/
lemma falls {x y : Coins} (h : Move x y) : value.{u} y < value x := by
  cases h with
  | gold g s c m =>
    refine (gold_lt g (s + m) c).trans_le ?_
    simp only [value, add_assoc]
    exact le_self_add
  | silver g s c m =>
    refine lt_of_lt_of_le ?_ (le_self_add : ω ^ 2 * (g : Ordinal) + ω * (s + 1 : ℕ) ≤ _)
    simp only [value, add_assoc]
    exact (add_lt_add_iff_left _).mpr (silver_lt s (c + m))
  | copper g s c =>
    exact (add_lt_add_iff_left _).mpr (by exact_mod_cast Nat.lt_succ_self c)

/-- Step 1. There is no endless sequence of falling ordinals: its members would have no smallest
one. -/
lemma no_endless (f : ℕ → Ordinal.{u}) : ¬ ∀ n, f (n + 1) < f n := by
  intro h
  obtain ⟨_, ⟨n, rfl⟩, least⟩ :=
    WellFounded.has_min (wellFounded_lt (α := Ordinal.{u})) (Set.range f) ⟨f 0, 0, rfl⟩
  exact least (f (n + 1)) ⟨n + 1, rfl⟩ (h n)

/-- A play ends only when no coin is left. -/
lemma stuck_iff (x : Coins) : (∀ y, ¬ Move x y) ↔ x = ⟨0, 0, 0⟩ := by
  constructor
  · obtain ⟨g, s, c⟩ := x
    intro h
    rcases c with _ | c
    · rcases s with _ | s
      · rcases g with _ | g
        · rfl
        · exact (h _ (Move.gold g 0 0 0)).elim
      · exact (h _ (Move.silver g s 0 0)).elim
    · exact (h _ (Move.copper g s c)).elim
  · rintro rfl y h
    cases h

/-- Step 2. Copper coins can be paid one after the other. -/
lemma pay (g s c k : ℕ) : Play k ⟨g, s, c + k⟩ ⟨g, s, c⟩ := by
  induction k with
  | zero => exact Play.stop _
  | succ k ih => exact Play.move (Move.copper g s (c + k)) ih

/-- Step 2. A silver coin gives `N + 1` moves. -/
lemma from_silver (g s c N : ℕ) : Play (N + 1) ⟨g, s + 1, c⟩ ⟨g, s, c⟩ :=
  Play.move (Move.silver g s c N) (pay g s c N)

/-- Step 2. A gold coin is changed into one silver coin first. -/
lemma from_gold (g s c N : ℕ) : Play (N + 2) ⟨g + 1, s, c⟩ ⟨g, s, c⟩ :=
  Play.move (Move.gold g s c 1) (from_silver g s c N)

/-- Step 2. With copper coins only, each move takes one of them away. -/
lemma only_copper {n : ℕ} {x y : Coins} (h : Play n x y) :
    x.g = 0 → x.s = 0 → y.g = 0 ∧ y.s = 0 ∧ y.c + n = x.c := by
  induction h with
  | stop x => exact fun hg hs => ⟨hg, hs, rfl⟩
  | move m _ ih =>
    intro hg hs
    cases m with
    | gold => simp at hg
    | silver => simp at hs
    | copper g s c =>
      obtain ⟨a, b, e⟩ := ih hg hs
      refine ⟨a, b, ?_⟩
      simp only at e ⊢
      omega

/-- Step 3. The value of a purse is the least ordinal above the values that one move can reach. -/
lemma least_above (x : Coins) (o : Ordinal.{u}) (h : ∀ y, Move x y → value.{u} y < o) :
    value.{u} x ≤ o := by
  obtain ⟨g, s, c⟩ := x
  rcases c with _ | c
  · rcases s with _ | s
    · rcases g with _ | g
      · simp [value]
      · -- all `ω ^ 2 * g + ω * m` are reached
        have reach (m : ℕ) : ω ^ 2 * (g : Ordinal.{u}) + ω * m < o := by
          simpa [value] using h _ (Move.gold g 0 0 m)
        have goal : ω ^ 2 * (g : Ordinal.{u}) + ω * ω ≤ o := by
          rw [add_le_iff_of_isSuccLimit (isSuccLimit_mul_right omega0_pos isSuccLimit_omega0)]
          intro d hd
          obtain ⟨e, he, hde⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp hd
          obtain ⟨m, rfl⟩ := lt_omega0.mp he
          exact (add_le_add_right hde.le _).trans (reach m).le
        simpa [value, mul_add_one, pow_two] using goal
    · -- all `ω ^ 2 * g + ω * s + m` are reached
      have reach (m : ℕ) : ω ^ 2 * (g : Ordinal.{u}) + ω * s + m < o := by
        simpa [value] using h _ (Move.silver g s 0 m)
      have goal : ω ^ 2 * (g : Ordinal.{u}) + ω * s + ω ≤ o := by
        rw [add_le_iff_of_isSuccLimit isSuccLimit_omega0]
        intro d hd
        obtain ⟨m, rfl⟩ := lt_omega0.mp hd
        exact (reach m).le
      simpa [value, mul_add_one, add_assoc] using goal
  · have reach := h _ (Move.copper g s c)
    have := Order.add_one_le_of_lt reach
    simpa [value, add_assoc] using this

/-- Step 3. A map that falls with each move is at least the value: look at a counterexample of
smallest value. -/
lemma smallest (σ : Coins → Ordinal.{u}) (hσ : ∀ x y, Move x y → σ y < σ x) (x : Coins) :
    value.{u} x ≤ σ x := by
  by_contra hx
  obtain ⟨z, hz, least⟩ := WellFounded.has_min
    (InvImage.wf value.{u} (wellFounded_lt (α := Ordinal.{u})))
    {x | ¬ value.{u} x ≤ σ x} ⟨x, hx⟩
  refine hz (least_above z (σ z) fun y hy => ?_)
  have good : value.{u} y ≤ σ y := by
    by_contra bad
    exact least y bad (falls hy)
  exact good.trans_lt (hσ z y hy)

/-- **logic.ordinals.purse.proof.** Parts (a), (b) and (c). -/
theorem purse :
    -- (a) each move makes the value smaller, no play is endless, and it ends at the empty purse
    ((∀ x y, Move x y → value.{u} y < value x) ∧
      (¬ ∃ f : ℕ → Coins, ∀ n, Move (f n) (f (n + 1))) ∧
      (∀ x, (∀ y, ¬ Move x y) ↔ x = ⟨0, 0, 0⟩)) ∧
    -- (b) with a gold or a silver coin there are plays of more than `N` moves
    ((∀ x : Coins, 0 < x.g ∨ 0 < x.s → ∀ N, ∃ n > N, ∃ y, Play n x y) ∧
      -- with copper only, a play cannot stop before move `c`, and it stops there
      (∀ c n y, Play n ⟨0, 0, c⟩ y → n ≤ c ∧ ((∀ z, ¬ Move y z) ↔ n = c)) ∧
      (∀ c, Play c ⟨0, 0, c⟩ ⟨0, 0, 0⟩)) ∧
    -- (c) the value is the smallest map that falls with each move
    (∀ σ : Coins → Ordinal.{u}, (∀ x y, Move x y → σ y < σ x) → ∀ x, value x ≤ σ x) := by
  refine ⟨⟨fun x y => falls, ?_, stuck_iff⟩, ⟨?_, ?_, ?_⟩, smallest⟩
  · rintro ⟨f, hf⟩
    exact no_endless (fun n => value.{0} (f n)) fun n => falls (hf n)
  · rintro ⟨g, s, c⟩ h N
    rcases s with _ | s
    · rcases g with _ | g
      · simp at h
      · exact ⟨N + 2, by omega, _, from_gold g 0 c N⟩
    · exact ⟨N + 1, by omega, _, from_silver g s c N⟩
  · intro c n y h
    obtain ⟨a, b, e⟩ := only_copper h rfl rfl
    obtain ⟨g, s, k⟩ := y
    simp only at a b e
    subst a b
    refine ⟨by omega, ?_⟩
    rw [stuck_iff]
    simp only [Coins.mk.injEq, true_and]
    omega
  · intro c
    simpa using pay 0 0 0 c

end Arche.Lessons.Next.N8Ordinals.Purse

import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Tactic

/-! The value of a position in a game without endless play, and the value of the naming game and of
two naming games side by side. -/

namespace Arche.Lessons.Next.N8Ordinals.Rank
open Set Ordinal

universe u

section general
variable {X : Type u} (move : X → X → Prop)

/-- There is no endless sequence of moves. -/
def Ends : Prop := ¬ ∃ s : ℕ → X, ∀ n, move (s n) (s (n + 1))

/-- The rule at the position `x`: `ρ(x)` is the least ordinal that is larger than `ρ(y)` for every
`y` to which one can move from `x`. -/
def RuleAt (ρ : X → Ordinal.{u}) (x : X) : Prop :=
  IsLeast {o | ∀ y, move x y → ρ y < o} (ρ x)

/-- `ρ` is a map as in (a). -/
def IsRank (ρ : X → Ordinal.{u}) : Prop := ∀ x, RuleAt move ρ x

/-- No move leads out of `A`. -/
def Closed (A : Set X) : Prop := ∀ x ∈ A, ∀ y, move x y → y ∈ A

variable {move}

/-- Step 1. A non-empty set of positions contains one from which no move leads into the set. -/
theorem exit (ends : Ends move) (Z : Set X) (hZ : Z.Nonempty) :
    ∃ x ∈ Z, ∀ y, move x y → y ∉ Z := by
  by_contra! no
  -- otherwise one can move inside `Z` without end
  choose f m inside using no
  obtain ⟨z, hz⟩ := hZ
  let s : ℕ → Z := Nat.rec ⟨z, hz⟩ fun _ x => ⟨f x x.2, inside x x.2⟩
  exact ends ⟨fun n => (s n).1, fun n => m (s n).1 (s n).2⟩

/-- The same values at all positions that can be reached in one move give the same value. -/
theorem same {ρ τ : X → Ordinal.{u}} {x : X} (hρ : RuleAt move ρ x) (hτ : RuleAt move τ x)
    (h : ∀ y, move x y → ρ y = τ y) : ρ x = τ x := by
  refine hρ.unique ?_
  have : {o | ∀ y, move x y → ρ y < o} = {o | ∀ y, move x y → τ y < o} := by
    ext o
    exact forall₂_congr fun y m => by rw [h y m]
  rw [this]
  exact hτ

/-- Step 1. Two maps that obey the rule on closed sets agree on the intersection. -/
theorem agree (ends : Ends move) {A B : Set X} (cA : Closed move A) (cB : Closed move B)
    {ρ τ : X → Ordinal.{u}} (hρ : ∀ x ∈ A, RuleAt move ρ x) (hτ : ∀ x ∈ B, RuleAt move τ x)
    (x : X) (a : x ∈ A) (b : x ∈ B) : ρ x = τ x := by
  by_contra ne
  obtain ⟨z, ⟨za, zb, zne⟩, out⟩ :=
    exit ends {x | x ∈ A ∧ x ∈ B ∧ ρ x ≠ τ x} ⟨x, a, b, ne⟩
  refine zne (same (hρ z za) (hτ z zb) fun y m => ?_)
  by_contra d
  exact out y m ⟨cA z za y m, cB z zb y m, d⟩

/-- There is a least ordinal above the values of all positions that can be reached in one move. -/
theorem least_above (ρ : X → Ordinal.{u}) (x : X) :
    ∃ a, IsLeast {o | ∀ y, move x y → ρ y < o} a :=
  ⟨_, isLeast_csInf ⟨Order.succ (⨆ y, ρ y), fun y _ => Order.lt_succ_of_le (Ordinal.le_iSup ρ y)⟩⟩

/-- Step 2. There is a map as in (a). -/
theorem exists_rank (ends : Ends move) : ∃ ρ : X → Ordinal.{u}, IsRank move ρ := by
  classical
  -- the closed sets that have such a map, and their union `U`
  let Good (A : Set X) (ρ : X → Ordinal.{u}) := Closed move A ∧ ∀ x ∈ A, RuleAt move ρ x
  let U : Set X := {x | ∃ A ρ, Good A ρ ∧ x ∈ A}
  have cU : Closed move U := fun x ⟨A, ρ, g, a⟩ y m => ⟨A, ρ, g, g.1 x a y m⟩
  -- the maps agree, so `U` has such a map too
  have mapU : ∃ ρ : X → Ordinal.{u}, ∀ x ∈ U, RuleAt move ρ x := by
    choose! A r g mem using fun x (h : x ∈ U) => h
    have eq (x) (hx : x ∈ U) (y) (hy : y ∈ A x) : r y y = r x y := by
      have yU : y ∈ U := ⟨A x, r x, g x hx, hy⟩
      exact agree ends (g y yU).1 (g x hx).1 (g y yU).2 (g x hx).2 y (mem y yU) hy
    refine ⟨fun x => r x x, fun x hx => ?_⟩
    have rule := (g x hx).2 x (mem x hx)
    have : {o | ∀ y, move x y → r y y < o} = {o | ∀ y, move x y → r x y < o} := by
      ext o
      exact forall₂_congr fun y m => by rw [eq x hx y ((g x hx).1 x (mem x hx) y m)]
    change IsLeast {o | ∀ y, move x y → r y y < o} (r x x)
    rw [this]
    exact rule
  obtain ⟨ρ, hρ⟩ := mapU
  suffices all : ∀ x, x ∈ U from ⟨ρ, fun x => hρ x (all x)⟩
  by_contra! no
  -- a position outside `U` from which all moves lead into `U`
  obtain ⟨x, hx, out⟩ := exit ends Uᶜ no
  have into (y) (m : move x y) : y ∈ U := not_not.mp (out y m)
  obtain ⟨a, ha⟩ := least_above (move := move) ρ x
  let τ : X → Ordinal.{u} := Function.update ρ x a
  have old (y) (hy : y ∈ U) : τ y = ρ y :=
    Function.update_of_ne (by rintro rfl; exact hx hy) _ _
  -- `U ∪ {x}` is closed and has such a map
  refine hx ⟨insert x U, τ, ⟨?_, ?_⟩, mem_insert _ _⟩
  · rintro z (rfl | hz) y m
    · exact mem_insert_of_mem _ (into y m)
    · exact mem_insert_of_mem _ (cU z hz y m)
  · have key (z) (moves : ∀ y, move z y → y ∈ U) :
        {o | ∀ y, move z y → τ y < o} = {o | ∀ y, move z y → ρ y < o} := by
      ext o
      exact forall₂_congr fun y m => by rw [old y (moves y m)]
    rintro z (rfl | hz)
    · change IsLeast _ (τ z)
      rw [key z into, show τ z = a from Function.update_self ..]
      exact ha
    · change IsLeast _ (τ z)
      rw [key z (cU z hz), old z hz]
      exact hρ z hz

/-- Step 3, part (b). -/
theorem least_rank (ends : Ends move) {ρ σ : X → Ordinal.{u}} (hρ : IsRank move ρ)
    (hσ : ∀ x y, move x y → σ y < σ x) (x : X) : ρ x ≤ σ x := by
  by_contra no
  obtain ⟨z, hz, out⟩ := exit ends {x | σ x < ρ x} ⟨x, not_le.mp no⟩
  have : ρ z ≤ σ z := (hρ z).2 fun y m => (not_lt.mp (out y m)).trans_lt (hσ z y m)
  exact this.not_gt hz

/-- A map to the ordinals that goes down at each move excludes endless play. -/
theorem ends_of_down (σ : X → Ordinal.{u}) (hσ : ∀ x y, move x y → σ y < σ x) : Ends move := by
  rintro ⟨s, hs⟩
  obtain ⟨_, ⟨n, rfl⟩, least⟩ :=
    (wellFounded_lt (α := Ordinal.{u})).has_min (range fun n => σ (s n)) (range_nonempty _)
  exact least _ ⟨n + 1, rfl⟩ (hσ _ _ (hs n))

/-- How a value is found: `a` is above all values that can be reached, and at most each such
ordinal. -/
theorem value {ρ : X → Ordinal.{u}} (hρ : IsRank move ρ) {x : X} {a : Ordinal.{u}}
    (above : ∀ y, move x y → ρ y < a) (least : ∀ b, (∀ y, move x y → ρ y < b) → a ≤ b) :
    ρ x = a :=
  (hρ x).unique ⟨above, least⟩

end general

/-- The naming game. `none` is the first position, `some n` the position with the number `n`. The
first move names a number, and each later move replaces it by a smaller one. -/
def Naming : Option ℕ → Option ℕ → Prop
  | none, some _ => True
  | some n, some m => m < n
  | _, none => False

/-- Two copies of the game side by side: each move is a move in one of them. -/
def Two (p q : Option ℕ × Option ℕ) : Prop :=
  (Naming p.1 q.1 ∧ q.2 = p.2) ∨ (Naming p.2 q.2 ∧ q.1 = p.1)

theorem naming_ends : Ends Naming := by
  refine ends_of_down (fun x => x.elim ω fun n => (n : Ordinal.{0})) ?_
  rintro (_ | n) (_ | m) h
  · exact h.elim
  · exact natCast_lt_omega0 m
  · exact h.elim
  · exact Nat.cast_lt.mpr h

/-- Two games side by side have no endless play: each move makes the ordinal `v` smaller. -/
theorem two_ends : Ends Two := by
  let v : Option ℕ × Option ℕ → Ordinal.{0} := fun
    | (some m, some n) => ((m + n : ℕ) : Ordinal)
    | (none, some n) => ω + n
    | (some n, none) => ω + n
    | (none, none) => ω + ω
  refine ends_of_down v ?_
  have fin (k n : ℕ) : (k : Ordinal.{0}) < ω + n := (natCast_lt_omega0 k).trans_le le_self_add
  have low (n : ℕ) : ω + (n : Ordinal.{0}) < ω + ω := by gcongr; exact natCast_lt_omega0 n
  have step {m n : ℕ} (h : m < n) : ω + (m : Ordinal.{0}) < ω + n := by gcongr
  rintro ⟨_ | m, _ | n⟩ ⟨_ | m', _ | n'⟩ (⟨h, e⟩ | ⟨h, e⟩) <;>
    simp only [Naming, reduceCtorEq, Option.some.injEq] at h e <;> try subst e
  all_goals first
    | exact low _
    | exact step h
    | exact fin _ _
    | exact Nat.cast_lt.mpr (by omega)

/-- Step 4: the number `n` has the value `n`. -/
theorem naming_number {ρ : Option ℕ → Ordinal.{0}} (hρ : IsRank Naming ρ) (n : ℕ) :
    ρ (some n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine value hρ ?_ fun b hb => ?_
    · rintro (_ | m) h
      · exact h.elim
      · rw [ih m h]
        exact Nat.cast_lt.mpr h
    · cases n with
      | zero => simp
      | succ k =>
        have := hb (some k) k.lt_succ_self
        rw [ih k k.lt_succ_self] at this
        simpa using Order.succ_le_of_lt this

/-- Step 4, part (c): the first position has the value `ω`. -/
theorem naming_first {ρ : Option ℕ → Ordinal.{0}} (hρ : IsRank Naming ρ) : ρ none = ω := by
  refine value hρ ?_ fun b hb => ?_
  · rintro (_ | m) h
    · exact h.elim
    · rw [naming_number hρ]
      exact natCast_lt_omega0 m
  · refine omega0_le.mpr fun n => ?_
    have := hb (some n) trivial
    rw [naming_number hρ] at this
    exact this.le

/-- The least ordinal above all numbers and above `ω + j` for all `j < n` is `ω + n`. -/
theorem least_bound (n : ℕ) (b : Ordinal.{0}) (num : ∀ m : ℕ, (m : Ordinal) < b)
    (h : ∀ j < n, ω + (j : Ordinal.{0}) < b) : ω + (n : Ordinal.{0}) ≤ b := by
  cases n with
  | zero => simpa using omega0_le.mpr fun m => (num m).le
  | succ j => simpa [add_assoc] using Order.succ_le_of_lt (h j j.lt_succ_self)

section two
variable {ρ : Option ℕ × Option ℕ → Ordinal.{0}} (hρ : IsRank Two ρ)
include hρ

/-- Step 5: the position `(m,n)` has the value `m + n`, by induction on `m + n`. -/
theorem two_numbers (k : ℕ) : ∀ m n : ℕ, m + n = k → ρ (some m, some n) = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m n e
    refine value hρ ?_ fun b hb => ?_
    · -- one can reach only positions with a smaller sum
      rintro ⟨_ | m', _ | n'⟩ (⟨h, e'⟩ | ⟨h, e'⟩) <;>
        simp only [Naming, reduceCtorEq, Option.some.injEq] at h e'
      all_goals
        rw [ih (m' + n') (by omega) m' n' rfl]
        exact Nat.cast_lt.mpr (by omega)
    · -- and one with the sum `m + n - 1`, if `m + n > 0`
      rcases m with _ | m
      · rcases n with _ | n
        · simp [← e]
        · have := hb (some 0, some n) (Or.inr ⟨n.lt_succ_self, rfl⟩)
          rw [ih (0 + n) (by omega) 0 n rfl] at this
          rw [← e, ← add_assoc]
          simpa using Order.succ_le_of_lt this
      · have := hb (some m, some n) (Or.inl ⟨m.lt_succ_self, rfl⟩)
        rw [ih (m + n) (by omega) m n rfl] at this
        rw [← e, show m + 1 + n = m + n + 1 by omega]
        simpa using Order.succ_le_of_lt this

/-- Step 5: the position `(s,n)` has the value `ω + n`. -/
theorem first_number (n : ℕ) : ρ (none, some n) = ω + n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine value hρ ?_ fun b hb => least_bound n b (fun m => ?_) fun j hj => ?_
    · rintro ⟨_ | m', _ | n'⟩ (⟨h, e⟩ | ⟨h, e⟩) <;>
        simp only [Naming, reduceCtorEq, Option.some.injEq] at h e
      · rw [ih n' h]
        gcongr
      · rw [two_numbers hρ _ m' n' rfl]
        exact (natCast_lt_omega0 _).trans_le le_self_add
    · have := hb (some m, some n) (Or.inl ⟨trivial, rfl⟩)
      rw [two_numbers hρ _ m n rfl] at this
      exact (Nat.cast_le.mpr (Nat.le_add_right m n)).trans_lt this
    · have := hb (none, some j) (Or.inr ⟨hj, rfl⟩)
      rwa [ih j hj] at this

/-- Step 5: the same for the position `(n,s)`. -/
theorem number_first (n : ℕ) : ρ (some n, none) = ω + n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine value hρ ?_ fun b hb => least_bound n b (fun m => ?_) fun j hj => ?_
    · rintro ⟨_ | m', _ | n'⟩ (⟨h, e⟩ | ⟨h, e⟩) <;>
        simp only [Naming, reduceCtorEq, Option.some.injEq] at h e
      · rw [ih m' h]
        gcongr
      · rw [two_numbers hρ _ m' n' rfl]
        exact (natCast_lt_omega0 _).trans_le le_self_add
    · have := hb (some n, some m) (Or.inr ⟨trivial, rfl⟩)
      rw [two_numbers hρ _ n m rfl] at this
      exact (Nat.cast_le.mpr (Nat.le_add_left m n)).trans_lt this
    · have := hb (some j, none) (Or.inl ⟨hj, rfl⟩)
      rwa [ih j hj] at this

/-- Step 5, part (d): the position `(s,s)` has the value `ω·2`. -/
theorem two_first : ρ (none, none) = ω * 2 := by
  rw [Ordinal.mul_two]
  refine value hρ ?_ fun b hb => ?_
  · rintro ⟨_ | m', _ | n'⟩ (⟨h, e⟩ | ⟨h, e⟩) <;>
      simp only [Naming, reduceCtorEq] at h e
    · rw [first_number hρ]
      gcongr
      exact natCast_lt_omega0 _
    · rw [number_first hρ]
      gcongr
      exact natCast_lt_omega0 _
  · -- the least ordinal above all `ω + n`
    have above (n : ℕ) : ω + (n : Ordinal.{0}) < b := by
      have := hb (none, some n) (Or.inr ⟨trivial, rfl⟩)
      rwa [first_number hρ] at this
    by_contra! no
    have big : ω ≤ b := le_self_add.trans (above 0).le
    obtain ⟨c, rfl⟩ := exists_add_of_le big
    obtain ⟨n, rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left _).mp no)
    exact lt_irrefl _ (above n)

end two

/-- `x.logic.ordinals.rank.solution`, parts (a) to (d). In (c) and (d) it is proved too that the
games have no endless play, so that (a) applies to them. -/
theorem rank :
    (∀ (X : Type u) (move : X → X → Prop), (¬ ∃ s : ℕ → X, ∀ n, move (s n) (s (n + 1))) →
      (∃! ρ : X → Ordinal.{u}, ∀ x, IsLeast {o | ∀ y, move x y → ρ y < o} (ρ x)) ∧
      ∀ ρ : X → Ordinal.{u}, (∀ x, IsLeast {o | ∀ y, move x y → ρ y < o} (ρ x)) →
        ∀ σ : X → Ordinal.{u}, (∀ x y, move x y → σ y < σ x) → ∀ x, ρ x ≤ σ x) ∧
    (Ends Naming ∧ ∀ ρ, IsRank Naming ρ → (∀ n : ℕ, ρ (some n) = n) ∧ ρ none = ω) ∧
    (Ends Two ∧ ∀ ρ, IsRank Two ρ →
      (∀ m n : ℕ, ρ (some m, some n) = ((m + n : ℕ) : Ordinal)) ∧
      (∀ n : ℕ, ρ (none, some n) = ω + n ∧ ρ (some n, none) = ω + n) ∧
      ρ (none, none) = ω * 2) := by
  refine ⟨fun X move ends => ⟨?_, fun ρ hρ σ hσ => least_rank ends hρ hσ⟩,
    ⟨naming_ends, fun ρ hρ => ⟨naming_number hρ, naming_first hρ⟩⟩,
    ⟨two_ends, fun ρ hρ => ⟨fun m n => two_numbers hρ _ m n rfl,
      fun n => ⟨first_number hρ n, number_first hρ n⟩, two_first hρ⟩⟩⟩
  obtain ⟨ρ, hρ⟩ := exists_rank ends
  refine ⟨ρ, hρ, fun τ hτ => funext fun x => ?_⟩
  exact agree ends (A := univ) (B := univ) (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ => mem_univ _)
    (fun x _ => hτ x) (fun x _ => hρ x) x (mem_univ x) (mem_univ x)

end Arche.Lessons.Next.N8Ordinals.Rank

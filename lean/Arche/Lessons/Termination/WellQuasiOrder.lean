import Arche.Lessons.Ramsey.Infinite

namespace Arche.Lessons.Termination.WellQuasiOrder

universe u v

/-- A relation that is reflexive and transitive. -/
structure QuasiOrder {X : Type u} (r : X → X → Prop) : Prop where
  refl : ∀ x, r x x
  trans : ∀ x y z, r x y → r y z → r x z

/-- A sequence in which no member is below a later one. -/
def Bad {X : Type u} (r : X → X → Prop) (x : ℕ → X) : Prop :=
  ∀ i j, i < j → ¬ r (x i) (x j)

/-- A quasi-order for which every sequence has places `i < j` with `x i ≤ x j`. -/
structure IsWQO {X : Type u} (r : X → X → Prop) : Prop extends QuasiOrder r where
  good : ∀ x : ℕ → X, ∃ i j, i < j ∧ r (x i) (x j)

/-- Condition (b): every sequence has an increasing infinite subsequence. -/
def Increasing {X : Type u} (r : X → X → Prop) : Prop :=
  ∀ x : ℕ → X, ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ i, r (x (n i)) (x (n (i + 1)))

/-- Condition (c): every subset has a finite subset that lies below it. -/
def FinitelyBelow {X : Type u} (r : X → X → Prop) : Prop :=
  ∀ M : Set X, ∃ F ⊆ M, F.Finite ∧ ∀ y ∈ M, ∃ x ∈ F, r x y

variable {X : Type u} {Y : Type v} {r : X → X → Prop} {s : Y → Y → Prop}

lemma not_bad_iff (x : ℕ → X) : ¬ Bad r x ↔ ∃ i j, i < j ∧ r (x i) (x j) := by
  simp [Bad]

lemma IsWQO.not_bad (h : IsWQO r) (x : ℕ → X) : ¬ Bad r x :=
  (not_bad_iff x).mpr (h.good x)

lemma isWQO_of_not_bad (q : QuasiOrder r) (h : ¬ ∃ x : ℕ → X, Bad r x) : IsWQO r :=
  ⟨q, fun x => (not_bad_iff x).mp fun b => h ⟨x, b⟩⟩

/-- In a quasi-order a chain of single steps is increasing for all pairs of places. -/
lemma QuasiOrder.chain (q : QuasiOrder r) {x : ℕ → X} (h : ∀ i, r (x i) (x (i + 1)))
    {i j : ℕ} (hij : i ≤ j) : r (x i) (x j) := by
  induction j, hij using Nat.le_induction with
  | base => exact q.refl _
  | succ j _ ih => exact q.trans _ _ _ ih (h j)

/-- Step 1, from (a) to (b). A pair of places is green if the values increase. -/
lemma increasing_of_good (h : ∀ x : ℕ → X, ∃ i j, i < j ∧ r (x i) (x j)) : Increasing r := by
  intro x
  let colour : ℕ → ℕ → Prop := fun i j => r (x (min i j)) (x (max i j))
  obtain ⟨P, hP, c, hc⟩ := Ramsey.Infinite.successive colour
    (fun i j => by simp only [colour, min_comm, max_comm])
  let n := Nat.nth (· ∈ P)
  have mono : StrictMono n := Nat.nth_strictMono hP
  have mem (i : ℕ) : n i ∈ P := Nat.nth_mem_of_infinite hP i
  have pair {i j : ℕ} (hij : i < j) : r (x (n i)) (x (n j)) = c := by
    have := hc _ (mem i) _ (mem j) (mono hij).ne
    simpa only [colour, min_eq_left (mono hij).le, max_eq_right (mono hij).le] using this
  by_cases green : c
  · exact ⟨n, mono, fun i => (pair (Nat.lt_succ_self i)).mpr green⟩
  · -- A red set would give a bad subsequence.
    obtain ⟨i, j, hij, hr⟩ := h (x ∘ n)
    exact (green ((pair hij).mp hr)).elim

/-- Step 1, from (b) to (a). -/
lemma good_of_increasing (h : Increasing r) (x : ℕ → X) : ∃ i j, i < j ∧ r (x i) (x j) := by
  obtain ⟨n, mono, hn⟩ := h x
  exact ⟨n 0, n 1, mono Nat.zero_lt_one, hn 0⟩

/-- Step 2, from (a) to (c). Choose members of `M` that are not above any earlier one. -/
lemma finitelyBelow_of_good (h : ∀ x : ℕ → X, ∃ i j, i < j ∧ r (x i) (x j)) :
    FinitelyBelow r := by
  intro M
  by_contra! none
  obtain ⟨y, -, bad⟩ := exists_seq_of_forall_finset_exists (· ∈ M) (fun a b => ¬ r a b)
    fun F hF => none (F : Set X) hF F.finite_toSet
  obtain ⟨i, j, hij, hr⟩ := h y
  exact bad i j hij hr

/-- Step 2, from (c) to (a). Go beyond the places of the finitely many members of `F`. -/
lemma good_of_finitelyBelow (h : FinitelyBelow r) (x : ℕ → X) :
    ∃ i j, i < j ∧ r (x i) (x j) := by
  obtain ⟨F, sub, fin, below⟩ := h (Set.range x)
  choose place hplace using fun y : F => sub y.property
  have := fin.to_subtype
  obtain ⟨b, hb⟩ := (Set.finite_range place).bddAbove
  obtain ⟨y, hy, hr⟩ := below (x (b + 1)) ⟨_, rfl⟩
  refine ⟨place ⟨y, hy⟩, b + 1, Nat.lt_succ_of_le (hb ⟨_, rfl⟩), ?_⟩
  rwa [hplace]

/-- The first part of (d). -/
lemma prod (hr : IsWQO r) (hs : IsWQO s) :
    IsWQO fun p q : X × Y => r p.1 q.1 ∧ s p.2 q.2 where
  refl p := ⟨hr.refl _, hs.refl _⟩
  trans p q t h k := ⟨hr.trans _ _ _ h.1 k.1, hs.trans _ _ _ h.2 k.2⟩
  good z := by
    obtain ⟨n, mono, inc⟩ := increasing_of_good hr.good fun i => (z i).1
    obtain ⟨i, j, hij, hy⟩ := hs.good fun i => (z (n i)).2
    exact ⟨n i, n j, mono hij,
      hr.toQuasiOrder.chain (x := fun i => (z (n i)).1) inc hij.le, hy⟩

/-- A bad sequence of natural numbers would be strictly decreasing. -/
lemma nat : IsWQO fun a b : ℕ => a ≤ b where
  refl := le_refl
  trans _ _ _ := le_trans
  good x := by
    by_contra! bad
    have drop (n : ℕ) : x n + n ≤ x 0 := by
      induction n with
      | zero => exact le_rfl
      | succ n ih => have := bad n (n + 1) (Nat.lt_succ_self n); omega
    have := drop (x 0 + 1)
    omega

/-- The second part of (d), by induction on the number of entries. -/
lemma vectors (n : ℕ) : IsWQO fun v w : Fin n → ℕ => ∀ i, v i ≤ w i := by
  induction n with
  | zero => exact ⟨⟨fun _ i => i.elim0, fun _ _ _ _ _ i => i.elim0⟩,
      fun _ => ⟨0, 1, Nat.zero_lt_one, fun i => i.elim0⟩⟩
  | succ n ih =>
    refine ⟨⟨fun _ _ => le_rfl, fun _ _ _ h k i => (h i).trans (k i)⟩, fun x => ?_⟩
    obtain ⟨i, j, hij, init, last⟩ :=
      (prod ih nat).good fun i => (fun k => x i k.castSucc, x i (Fin.last n))
    exact ⟨i, j, hij, Fin.lastCases last init⟩

/-- logic.termination.well-quasi-order.proof -/
theorem wellQuasiOrder :
    (∀ (X : Type u) (r : X → X → Prop), QuasiOrder r →
      (IsWQO r ↔ Increasing r) ∧ (IsWQO r ↔ FinitelyBelow r)) ∧
    (∀ (X : Type u) (Y : Type v) (r : X → X → Prop) (s : Y → Y → Prop), IsWQO r → IsWQO s →
      IsWQO fun p q : X × Y => r p.1 q.1 ∧ s p.2 q.2) ∧
    ∀ n : ℕ, IsWQO fun v w : Fin n → ℕ => ∀ i, v i ≤ w i :=
  ⟨fun _ _ q =>
    ⟨⟨fun h => increasing_of_good h.good, fun h => ⟨q, good_of_increasing h⟩⟩,
      ⟨fun h => finitelyBelow_of_good h.good, fun h => ⟨q, good_of_finitelyBelow h⟩⟩⟩,
    fun _ _ _ _ => prod, vectors⟩

end Arche.Lessons.Termination.WellQuasiOrder

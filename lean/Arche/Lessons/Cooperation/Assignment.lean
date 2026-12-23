import Arche.Lessons.Cooperation.Core
import Arche.Lessons.Convex.Birkhoff
import Arche.Lessons.Convex.Duality

open Finset Matrix
namespace Arche.Lessons.Cooperation.Assignment
open Voting.Shapley (Game)
open Arche.Lessons.Cooperation.Core

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- `M` is an assignment in `S`: its pairs have their members in `S`, and no two different pairs
have a common member. The players are the disjoint union `A ⊕ B`. -/
def Assign (S : Finset (A ⊕ B)) (M : Finset (A × B)) : Prop :=
  (∀ p ∈ M, .inl p.1 ∈ S ∧ .inr p.2 ∈ S) ∧
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2

/-- The value of an assignment. -/
def worth (a : A → B → ℝ) (M : Finset (A × B)) : ℝ := ∑ p ∈ M, a p.1 p.2

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
lemma assign_empty (S : Finset (A ⊕ B)) : Assign S ∅ := by simp [Assign]

open Classical in
/-- The largest value of an assignment in `S`. -/
noncomputable def best (a : A → B → ℝ) (S : Finset (A ⊕ B)) : ℝ :=
  (univ.filter (Assign S)).sup' ⟨∅, by simp [assign_empty]⟩ (worth a)

omit [DecidableEq A] [DecidableEq B] in
lemma best_spec (a : A → B → ℝ) (S : Finset (A ⊕ B)) :
    IsGreatest (worth a '' {M | Assign S M}) (best a S) := by
  classical
  constructor
  · obtain ⟨M, hM, e⟩ := exists_mem_eq_sup' (s := univ.filter (Assign S))
      ⟨∅, by simp [assign_empty]⟩ (worth a)
    exact ⟨M, by simpa using hM, e.symm⟩
  · rintro _ ⟨M, hM, rfl⟩
    exact le_sup' (worth a) (by simpa using hM)

omit [DecidableEq A] [DecidableEq B] in
lemma le_best {a : A → B → ℝ} {S : Finset (A ⊕ B)} {M : Finset (A × B)} (h : Assign S M) :
    worth a M ≤ best a S := (best_spec a S).2 ⟨M, h, rfl⟩

omit [DecidableEq A] [DecidableEq B] in
lemma best_le {a : A → B → ℝ} {S : Finset (A ⊕ B)} {c : ℝ} (h : ∀ M, Assign S M → worth a M ≤ c) :
    best a S ≤ c := by
  obtain ⟨M, hM, e⟩ := (best_spec a S).1
  exact e ▸ h M hM

/-- The assignment game. -/
noncomputable def game (a : A → B → ℝ) : Game (A ⊕ B) where
  v := best a
  empty := by
    refine le_antisymm (best_le fun M h => ?_) (by simpa [worth] using le_best (assign_empty _))
    have : M = ∅ := eq_empty_of_forall_notMem fun p hp => by simpa using (h.1 p hp).1
    simp [this, worth]

/-- The players with a partner in `M`. -/
def partners (M : Finset (A × B)) : Finset (A ⊕ B) := (M.image Prod.fst).disjSum (M.image Prod.snd)

omit [Fintype A] [Fintype B] in
-- The pairs of an assignment have different members.
lemma members {S : Finset (A ⊕ B)} {M : Finset (A × B)} (h : Assign S M) (x : A ⊕ B → ℝ) :
    ∑ p ∈ M, (x (.inl p.1) + x (.inr p.2)) = ∑ k ∈ partners M, x k := by
  rw [partners, sum_disjSum, sum_image, sum_image, sum_add_distrib]
  · exact fun p hp q hq e => by_contra fun ne => (h.2 p hp q hq ne).2 e
  · exact fun p hp q hq e => by_contra fun ne => (h.2 p hp q hq ne).1 e

omit [Fintype A] [Fintype B] in
lemma partners_sub {S : Finset (A ⊕ B)} {M : Finset (A × B)} (h : Assign S M) :
    partners M ⊆ S := by
  rintro (i | j) hk
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hk)
    exact (h.1 p hp).1
  · obtain ⟨p, hp, rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hk)
    exact (h.1 p hp).2

omit [Fintype A] [Fintype B] in
-- Step 1, second claim
lemma worth_le {a : A → B → ℝ} {x : A ⊕ B → ℝ} (nn : ∀ k, 0 ≤ x k)
    (hp : ∀ i j, a i j ≤ x (.inl i) + x (.inr j)) {S : Finset (A ⊕ B)} {M : Finset (A × B)}
    (h : Assign S M) : worth a M ≤ ∑ k ∈ S, x k := by
  calc
    _ ≤ ∑ p ∈ M, (x (.inl p.1) + x (.inr p.2)) := sum_le_sum fun p _ => hp _ _
    _ = ∑ k ∈ partners M, x k := members h x
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (partners_sub h) fun k _ _ => nn k

omit [DecidableEq A] [DecidableEq B] in
lemma single (a : A → B → ℝ) (k : A ⊕ B) : best a {k} = 0 := by
  refine le_antisymm (best_le fun M h => ?_) (by simpa [worth] using le_best (assign_empty _))
  have : M = ∅ := eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨u, v⟩ := h.1 p hp
    exact Sum.inl_ne_inr ((mem_singleton.mp u).trans (mem_singleton.mp v).symm)
  simp [this, worth]

lemma pair {a : A → B → ℝ} (ha : ∀ i j, 0 ≤ a i j) (i : A) (j : B) :
    best a {.inl i, .inr j} = a i j := by
  apply le_antisymm
  · refine best_le fun M h => ?_
    have sub : M ⊆ {(i, j)} := fun p hp => by
      have := h.1 p hp
      simp at this
      simp [Prod.ext_iff, this]
    simpa [worth] using sum_le_sum_of_subset_of_nonneg (f := fun p => a p.1 p.2) sub
      fun p _ _ => ha _ _
  · have : Assign ({.inl i, .inr j} : Finset (A ⊕ B)) {(i, j)} := by simp [Assign]
    simpa [worth] using le_best (a := a) this

-- Step 1, part (a)
lemma mem_core {a : A → B → ℝ} (ha : ∀ i j, 0 ≤ a i j) (x : A ⊕ B → ℝ) :
    x ∈ core (game a) ↔ (∀ k, 0 ≤ x k) ∧ (∀ i j, a i j ≤ x (.inl i) + x (.inr j)) ∧
      ∑ k, x k = (game a).v univ := by
  constructor
  · rintro ⟨total, h⟩
    refine ⟨fun k => ?_, fun i j => ?_, total⟩
    · have t : best a {k} ≤ _ := h {k}
      rwa [single, sum_singleton] at t
    · have t := h {.inl i, .inr j}
      rw [sum_pair Sum.inl_ne_inr] at t
      exact (pair ha i j).symm.trans_le t
  · rintro ⟨nn, hp, total⟩
    exact ⟨total, fun S => best_le fun M hM => worth_le nn hp hM⟩

-- The square matrix of Step 2, with the columns of `A` before those of `B`.
def square (y : A → B → ℝ) : Matrix (A ⊕ B) (A ⊕ B) ℝ :=
  fromBlocks (diagonal fun i => 1 - ∑ j, y i j) (Matrix.of y) (Matrix.of y)ᵀ
    (diagonal fun j => 1 - ∑ i, y i j)

lemma square_mem {y : A → B → ℝ} (nn : ∀ i j, 0 ≤ y i j) (hr : ∀ i, ∑ j, y i j ≤ 1)
    (hs : ∀ j, ∑ i, y i j ≤ 1) : square y ∈ doublyStochastic ℝ (A ⊕ B) := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · simp only [square, fromBlocks_apply₁₁, diagonal_apply]
      split
      · linarith [hr i]
      · exact le_rfl
    · exact nn i j
    · exact nn j i
    · simp only [square, fromBlocks_apply₂₂, diagonal_apply]
      split
      · linarith [hs i]
      · exact le_rfl
  · rintro (i | i) <;> simp [square, Fintype.sum_sum_type, diagonal_apply]
  · rintro (i | i) <;> simp [square, Fintype.sum_sum_type, diagonal_apply]

-- Step 2. The entries 1 of a permutation matrix in the block of `Y` form an assignment.
lemma fractions {a y : A → B → ℝ} (nn : ∀ i j, 0 ≤ y i j) (hr : ∀ i, ∑ j, y i j ≤ 1)
    (hs : ∀ j, ∑ i, y i j ≤ 1) (ne : Nonempty (A ⊕ B)) :
    ∑ p : A × B, a p.1 p.2 * y p.1 p.2 ≤ best a univ := by
  obtain ⟨K, _, t, Q, ht, one, hQ, e⟩ :=
    mem_convexHull_iff_exists_fintype.mp (Convex.Birkhoff.birkhoff (square_mem nn hr hs))
  choose σ hσ using hQ
  let M := fun k => univ.filter fun p : A × B => σ k (.inl p.1) = .inr p.2
  have ok (k : K) : Assign univ (M k) := by
    refine ⟨by simp, fun p hp q hq ne => ⟨fun e => ne ?_, fun e => ne ?_⟩⟩
    all_goals
      have hp' : σ k (.inl p.1) = .inr p.2 := by simpa [M] using hp
      have hq' : σ k (.inl q.1) = .inr q.2 := by simpa [M] using hq
    · rw [e, hq'] at hp'
      exact Prod.ext e (Sum.inr_injective hp').symm
    · rw [e, ← hq'] at hp'
      exact Prod.ext (Sum.inl_injective ((σ k).injective hp')) e
  have entry (p : A × B) : y p.1 p.2 =
      ∑ k, t k * if σ k (.inl p.1) = .inr p.2 then 1 else 0 := by
    have z := congrFun (congrFun e (.inl p.1)) (.inr p.2)
    rw [Matrix.sum_apply] at z
    simpa [square, ← hσ, PEquiv.toMatrix_apply, Option.mem_def] using z.symm
  have value (k : K) : ∑ p : A × B, a p.1 p.2 * (if σ k (.inl p.1) = .inr p.2 then 1 else 0) =
      worth a (M k) := by
    simp [worth, M, sum_filter]
  calc
    _ = ∑ k, t k * worth a (M k) := by
      simp_rw [entry, ← value, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun p _ => by ring
    _ ≤ ∑ k, t k * best a univ :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_best (ok k)) (ht k)
    _ = _ := by rw [← sum_mul, one, one_mul]

-- The conditions of Step 2: one row for each player, one column for each pair.
def conditions (A B : Type) [DecidableEq A] [DecidableEq B] : Matrix (A ⊕ B) (A × B) ℝ :=
  Matrix.of (Sum.elim (fun i p => if p.1 = i then 1 else 0) (fun j p => if p.2 = j then 1 else 0))

-- Step 3, part (b)
lemma nonempty_core {a : A → B → ℝ} (ha : ∀ i j, 0 ≤ a i j) (ne : Nonempty (A ⊕ B)) :
    (core (game a)).Nonempty := by
  let c : A × B → ℝ := fun p => a p.1 p.2
  have bound : ∀ y ∈ Convex.Duality.X (conditions A B) 1, c ⬝ᵥ y ≤ best a univ := by
    rintro y ⟨nn, h⟩
    refine fractions (y := fun i j => y (i, j)) (fun i j => nn _) (fun i => ?_) (fun j => ?_) ne
    · simpa [conditions, mulVec, dotProduct, Fintype.sum_prod_type_right, ite_mul] using h (.inl i)
    · simpa [conditions, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul] using h (.inr j)
  obtain ⟨m, ⟨⟨y, hy, ey⟩, -⟩, ⟨x, ⟨nn, hx⟩, ex⟩, -⟩ :=
    (Convex.Duality.duality (conditions A B) 1 c).2 ⟨0, le_rfl, by simp⟩
      ⟨best a univ, by rintro _ ⟨y, hy, rfl⟩; exact bound y hy⟩
  have small : ∑ k, x k ≤ best a univ := by
    have t := bound y hy
    simp only at ex ey
    rw [ey, ← ex] at t
    simpa [dotProduct] using t
  have pairs (i : A) (j : B) : a i j ≤ x (.inl i) + x (.inr j) := by
    simpa [c, conditions, mulVec, dotProduct, Fintype.sum_sum_type, ite_mul] using hx (i, j)
  exact ⟨x, (mem_core ha x).mpr ⟨nn, pairs,
    le_antisymm small (best_le fun M hM => worth_le nn pairs hM)⟩⟩

-- Step 4, part (c)
lemma shares {a : A → B → ℝ} (ha : ∀ i j, 0 ≤ a i j) {x : A ⊕ B → ℝ} (hx : x ∈ core (game a))
    {M : Finset (A × B)} (hM : Assign univ M) (top : worth a M = (game a).v univ) :
    (∀ p ∈ M, x (.inl p.1) + x (.inr p.2) = a p.1 p.2) ∧
      ∀ k, (∀ p ∈ M, k ≠ .inl p.1 ∧ k ≠ .inr p.2) → x k = 0 := by
  obtain ⟨nn, hp, total⟩ := (mem_core ha x).mp hx
  have first : worth a M ≤ ∑ p ∈ M, (x (.inl p.1) + x (.inr p.2)) := sum_le_sum fun p _ => hp _ _
  have rest := sum_sdiff (f := x) (subset_univ (partners M))
  have nn' : 0 ≤ ∑ k ∈ univ \ partners M, x k := sum_nonneg fun k _ => nn k
  rw [← members hM x] at rest
  constructor
  · have eq : ∑ p ∈ M, a p.1 p.2 = ∑ p ∈ M, (x (.inl p.1) + x (.inr p.2)) := by
      change worth a M = _
      linarith
    exact fun p h => ((sum_eq_sum_iff_of_le fun p _ => hp _ _).mp eq p h).symm
  · intro k hk
    have zero : ∑ k ∈ univ \ partners M, x k = 0 := by linarith
    refine (sum_eq_zero_iff_of_nonneg fun k _ => nn k).mp zero k ?_
    rw [mem_sdiff]
    refine ⟨mem_univ _, fun h => ?_⟩
    rcases k with i | j
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp (inl_mem_disjSum.mp h)
      exact (hk p hp).1 rfl
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp (inr_mem_disjSum.mp h)
      exact (hk p hp).2 rfl

/-- comb.cooperation.assignment.proof (Shapley and Shubik): the core of the assignment game is
described by single players and pairs, it is not empty, and partners in a best assignment share
exactly their gain while everybody else gets 0. -/
theorem shapley_shubik [Nonempty (A ⊕ B)] (a : A → B → ℝ) (ha : ∀ i j, 0 ≤ a i j) :
    (∀ x, x ∈ core (game a) ↔ (∀ k, 0 ≤ x k) ∧ (∀ i j, a i j ≤ x (.inl i) + x (.inr j)) ∧
      ∑ k, x k = (game a).v univ) ∧
    (core (game a)).Nonempty ∧
    ∀ x ∈ core (game a), ∀ M, Assign univ M → worth a M = (game a).v univ →
      (∀ p ∈ M, x (.inl p.1) + x (.inr p.2) = a p.1 p.2) ∧
        ∀ k, (∀ p ∈ M, k ≠ .inl p.1 ∧ k ≠ .inr p.2) → x k = 0 :=
  ⟨mem_core ha, nonempty_core ha inferInstance, fun _ hx _ hM top => shares ha hx hM top⟩

end Arche.Lessons.Cooperation.Assignment

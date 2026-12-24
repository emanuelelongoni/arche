import Mathlib.LinearAlgebra.Matrix.Rank
import Arche.Lessons.LowerBounds.Protocol

/-!
# Fooling sets and rank

`logic.lower-bounds.fooling`: the leaves of a protocol are counted from below.
-/

namespace Arche.Lessons.LowerBounds.Fooling

open Protocol

variable {X Y Z : Type*}

/-- The number of the leaves with the label `z`. -/
noncomputable def count (P : Prot X Y Z) (z : Z) : ℕ := Nat.card {l : P.Leaf // P.label l = z}

/-- Step 1. A tree with at most `c` inner nodes on every path has at most `2 ^ c` leaves. -/
theorem card_leaf_le (P : Prot X Y Z) : Fintype.card P.Leaf ≤ 2 ^ P.cost := by
  induction P with
  | leaf z => exact le_of_eq (Fintype.card_unit)
  | alice a p q hp hq =>
    have h : Fintype.card (Prot.alice a p q).Leaf = Fintype.card p.Leaf + Fintype.card q.Leaf :=
      Fintype.card_sum
    have h1 := Nat.pow_le_pow_right two_pos (le_max_left p.cost q.cost)
    have h2 := Nat.pow_le_pow_right two_pos (le_max_right p.cost q.cost)
    rw [h, Prot.cost_alice, pow_succ]
    omega
  | bob b p q hp hq =>
    have h : Fintype.card (Prot.bob b p q).Leaf = Fintype.card p.Leaf + Fintype.card q.Leaf :=
      Fintype.card_sum
    have h1 := Nat.pow_le_pow_right two_pos (le_max_left p.cost q.cost)
    have h2 := Nat.pow_le_pow_right two_pos (le_max_right p.cost q.cost)
    rw [h, Prot.cost_bob, pow_succ]
    omega

/-- Step 1. The conditions for reaching a leaf are a condition on `x`, from the nodes of Alice on
the path, and a condition on `y`, from the nodes of Bob. -/
theorem rectangle (P : Prot X Y Z) (l : P.Leaf) :
    ∃ (A : Set X) (B : Set Y), ∀ x y, P.reach x y = l ↔ x ∈ A ∧ y ∈ B := by
  induction P with
  | leaf z => exact ⟨Set.univ, Set.univ, fun x y => by simp [Prot.reach]; rfl⟩
  | alice a p q hp hq =>
    rcases l with l | l
    · obtain ⟨A, B, h⟩ := hp l
      refine ⟨{x | a x = false ∧ x ∈ A}, B, fun x y => ?_⟩
      by_cases hx : a x = true <;> simp [Prot.reach, hx, ← h]
      exact Sum.inl_injective.eq_iff
    · obtain ⟨A, B, h⟩ := hq l
      refine ⟨{x | a x = true ∧ x ∈ A}, B, fun x y => ?_⟩
      by_cases hx : a x = true <;> simp [Prot.reach, hx, ← h]
      exact Sum.inr_injective.eq_iff
  | bob b p q hp hq =>
    rcases l with l | l
    · obtain ⟨A, B, h⟩ := hp l
      refine ⟨A, {y | b y = false ∧ y ∈ B}, fun x y => ?_⟩
      by_cases hy : b y = true <;> simp [Prot.reach, hy, ← h]
      exact Sum.inl_injective.eq_iff
    · obtain ⟨A, B, h⟩ := hq l
      refine ⟨A, {y | b y = true ∧ y ∈ B}, fun x y => ?_⟩
      by_cases hy : b y = true <;> simp [Prot.reach, hy, ← h]
      exact Sum.inr_injective.eq_iff

/-- Step 2. Different elements of a fooling set reach different leaves. -/
theorem fooling_set {P : Prot X Y Z} {f : X → Y → Z} (hP : P.Computes f) (z : Z)
    (S : Finset (X × Y)) (hz : ∀ s ∈ S, f s.1 s.2 = z)
    (hS : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → f s.1 t.2 ≠ z ∨ f t.1 s.2 ≠ z) : S.card ≤ count P z := by
  have key : Function.Injective fun s : S =>
      (⟨P.reach s.1.1 s.1.2, (hP _ _).trans (hz _ s.2)⟩ : {l : P.Leaf // P.label l = z}) := by
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    have h' : P.reach s.1 s.2 = P.reach t.1 t.2 := congrArg Subtype.val h
    by_contra hne
    have hst : s ≠ t := fun e => hne (Subtype.ext e)
    obtain ⟨A, B, hAB⟩ := rectangle P (P.reach t.1 t.2)
    have h1 := (hAB _ _).1 h'
    have h2 := (hAB _ _).1 rfl
    have e1 : f s.1 t.2 = z := by
      rw [← hP, Prot.run, (hAB _ _).2 ⟨h1.1, h2.2⟩]
      exact (hP _ _).trans (hz _ ht)
    have e2 : f t.1 s.2 = z := by
      rw [← hP, Prot.run, (hAB _ _).2 ⟨h2.1, h1.2⟩]
      exact (hP _ _).trans (hz _ ht)
    rcases hS s hs t ht hst with h | h
    · exact h e1
    · exact h e2
  simpa [count] using Nat.card_le_card_of_injective _ key

/-- The table of `f` as a matrix. -/
def table (K : Type*) [Zero K] [One K] (f : X → Y → Bool) : Matrix X Y K :=
  Matrix.of fun x y => if f x y = true then 1 else 0

/-- The rank of a sum is at most the sum of the ranks. -/
theorem rank_sum_le {K ι : Type*} [Field K] [Fintype X] [Fintype Y] (s : Finset ι)
    (E : ι → Matrix X Y K) : (∑ i ∈ s, E i).rank ≤ ∑ i ∈ s, (E i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine le_trans ?_ (Nat.add_le_add_left ih _)
    simp only [← Matrix.finrank_span_range_col]
    refine le_trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rintro _ ⟨y, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨y, rfl⟩) (Submodule.subset_span ⟨y, rfl⟩)

/-- Step 3. The table is a sum of matrices of rank at most `1`, one for each leaf with the
label `1`. -/
theorem rank_le [Fintype X] [Fintype Y] (K : Type*) [Field K] {P : Prot X Y Bool}
    {f : X → Y → Bool} (hP : P.Computes f) : (table K f).rank ≤ count P true := by
  classical
  choose A B h using rectangle P
  have hsum : table K f = ∑ l : {l : P.Leaf // P.label l = true},
      Matrix.vecMulVec (fun x => if x ∈ A l then (1 : K) else 0)
        (fun y => if y ∈ B l then (1 : K) else 0) := by
    ext x y
    have e : ∀ l : {l : P.Leaf // P.label l = true},
        (if x ∈ A l then (1 : K) else 0) * (if y ∈ B l then (1 : K) else 0) =
          if P.reach x y = l then 1 else 0 := by
      intro l
      by_cases hx : x ∈ A l <;> by_cases hy : y ∈ B l <;> simp [h, hx, hy]
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, e, table, Matrix.of_apply]
    by_cases hf : f x y = true
    · rw [ite_eq_left hf, Finset.sum_eq_single ⟨P.reach x y, (hP x y).trans hf⟩]
      · simp
      · intro l _ hl
        exact ite_eq_right fun e => hl (Subtype.ext e.symm)
      · simp
    · rw [ite_eq_right hf, Finset.sum_eq_zero]
      intro l _
      refine ite_eq_right fun e => hf ?_
      rw [← hP, Prot.run, e, l.2]
  rw [hsum, count, Nat.card_eq_fintype_card]
  refine (rank_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun l _ => Matrix.rank_vecMulVec_le _ _).trans ?_
  simp

/-- `logic.lower-bounds.fooling.proof`. (a) A protocol with the cost `c` has at most `2 ^ c`
leaves, and the inputs that reach a leaf form a set `A × B`. (b) The bound by fooling sets.
(c) The bound by the rank of the table over any field. -/
theorem fooling {X Y : Type*} [Fintype X] [Fintype Y] :
    (∀ (Z : Type*) (P : Prot X Y Z) (f : X → Y → Z), P.Computes f →
      Fintype.card P.Leaf ≤ 2 ^ P.cost ∧
      (∀ l : P.Leaf, ∃ (A : Set X) (B : Set Y), {s : X × Y | P.reach s.1 s.2 = l} = A ×ˢ B) ∧
      ∀ (z : Z) (S : Finset (X × Y)), (∀ s ∈ S, f s.1 s.2 = z) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → f s.1 t.2 ≠ z ∨ f t.1 s.2 ≠ z) → S.card ≤ count P z) ∧
    (∀ (P : Prot X Y Bool) (f : X → Y → Bool), P.Computes f →
      ∀ (K : Type*) [Field K], (table K f).rank ≤ count P true) := by
  refine ⟨fun Z P f hP => ⟨card_leaf_le P, fun l => ?_, fun z S => fooling_set hP z S⟩,
    fun P f hP K _ => rank_le K hP⟩
  obtain ⟨A, B, h⟩ := rectangle P l
  exact ⟨A, B, Set.ext fun s => h s.1 s.2⟩

/-- If at least `N` leaves have the label `1` and there is an input with the value `0`, then
`N < 2 ^ c`. This is the last step of the lower bounds that follow. -/
theorem lt_two_pow {P : Prot X Y Bool} {f : X → Y → Bool} (hP : P.Computes f) {N : ℕ}
    (hN : N ≤ count P true) {x : X} {y : Y} (h0 : f x y = false) : N < 2 ^ P.cost := by
  classical
  refine lt_of_lt_of_le ?_ (card_leaf_le P)
  rw [count, Nat.card_eq_fintype_card] at hN
  refine hN.trans_lt (Fintype.card_subtype_lt (x := P.reach x y) fun h => ?_)
  have : f x y = true := (hP x y).symm.trans h
  simp [h0] at this

/-- Disjointness of two subsets of `{1, …, n}`. -/
def disjointness (n : ℕ) (x y : Finset (Fin n)) : Bool := decide (Disjoint x y)

/-- Equality of two words of length `n`. -/
def equality (n : ℕ) (x y : Fin n → Bool) : Bool := decide (x = y)

/-- Alice sends her subset with `n` bits, and Bob sends the value. -/
theorem exists_disjointness (n : ℕ) :
    ∃ P : Prot (Finset (Fin n)) (Finset (Fin n)) Bool,
      P.Computes (disjointness n) ∧ P.cost = n + 1 :=
  Prot.exists_send (fun x i => decide (i ∈ x))
    (fun x x' h => Finset.ext fun i => by simpa using congrFun h i) _

/-- Alice sends her word, and Bob sends the value. -/
theorem exists_equality (n : ℕ) :
    ∃ P : Prot (Fin n → Bool) (Fin n → Bool) Bool, P.Computes (equality n) ∧ P.cost = n + 1 :=
  Prot.exists_send id Function.injective_id _

/-- For `n ≥ 1` two sets are not always disjoint. -/
theorem disjointness_zero {n : ℕ} (hn : 1 ≤ n) :
    disjointness n Finset.univ Finset.univ = false := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp [disjointness]

/-- For `n ≥ 1` two words are not always equal. -/
theorem equality_zero {n : ℕ} (hn : 1 ≤ n) :
    equality n (fun _ => false) (fun _ => true) = false := by
  simp only [equality, decide_eq_false_iff_not]
  exact fun h => Bool.false_ne_true (congrFun h ⟨0, hn⟩)

end Arche.Lessons.LowerBounds.Fooling

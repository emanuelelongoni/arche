import Arche.Lessons.First.W2Closure.Congruences
import Arche.Lessons.First.W2Closure.Families
import Arche.Lessons.First.W2Structures.Clock

/-! # Joining closed sets

Atom: `alg.closure.eg-joins`. The join of closed sets is the least closed set that contains them. -/

namespace Arche.Lessons.First.W2Closure.Joins
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.IrreducibleGroups (abAlg)
open Arche.Lessons.First.W2Structures.Clock (rem)
open Arche.Lessons.First.W2Laws.Shared (gen)
open Subalgebras Families Congruences

/-! ## Two points -/

/-- A point is a convex set. -/
lemma point_closed (p : ℝ × ℝ) : {p} ∈ convexSets := by
  rintro _ rfl _ rfl
  rw [segment_same]

/-- Two different points are not a convex set: their midpoint is missing. -/
lemma points_not_closed {p q : ℝ × ℝ} (h : p ≠ q) : ({p} ∪ {q} : Set (ℝ × ℝ)) ∉ convexSets := by
  intro hc
  rcases hc p (.inl rfl) q (.inr rfl) (midpoint_mem_segment p q) with e | e
  · exact h ((midpoint_eq_left_iff (R := ℝ)).mp e)
  · exact h ((midpoint_eq_right_iff (R := ℝ)).mp e)

/-- The segment is the least convex set around the two points. -/
lemma segment_least (p q : ℝ × ℝ) :
    IsLeast {C | C ∈ convexSets ∧ {p} ∪ {q} ⊆ C} (segment ℝ p q) := by
  refine ⟨⟨?_, ?_⟩, fun C hC => hC.1 p (hC.2 (.inl rfl)) q (hC.2 (.inr rfl))⟩
  · exact fun a ha b hb => (convex_segment p q).segment_subset ha hb
  · rintro _ (rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _

/-- For a closure operator the closure of `S` is the least closed set around `S`. -/
lemma closure_eq {X : Type*} {𝓕 : Set (Set X)} (c : ClosureOperator (Set X))
    (hc : closedSets c = 𝓕) {S C : Set X} (h : IsLeast {C | C ∈ 𝓕 ∧ S ⊆ C} C) : c S = C := by
  subst hc
  rw [apply_eq c S]
  exact Set.Subset.antisymm (Set.sInter_subset_of_mem h.1) (Set.subset_sInter fun _ hD => h.2 hD)

/-! ## Two remainders -/

/-- The same remainder modulo `4`. -/
def α : Cong (abAlg (ZMod 12)) := ker (rem (show 4 ∣ 12 by decide))
/-- The same remainder modulo `6`. -/
def β : Cong (abAlg (ZMod 12)) := ker (rem (show 6 ∣ 12 by decide))
/-- The same remainder modulo `2`. -/
def γ : Cong (abAlg (ZMod 12)) := ker (rem (show 2 ∣ 12 by decide))

/-- The three relations in terms of the numbers `0, …, 11`. -/
lemma rel_iff (a b : ZMod 12) : (α.rel a b ↔ a.val % 4 = b.val % 4) ∧
    (β.rel a b ↔ a.val % 6 = b.val % 6) ∧ (γ.rel a b ↔ a.val % 2 = b.val % 2) :=
  (by decide : ∀ a b : ZMod 12,
    (ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) a = ZMod.castHom (show 4 ∣ 12 by decide) _ b ↔
      a.val % 4 = b.val % 4) ∧
    (ZMod.castHom (show 6 ∣ 12 by decide) (ZMod 6) a = ZMod.castHom (show 6 ∣ 12 by decide) _ b ↔
      a.val % 6 = b.val % 6) ∧
    (ZMod.castHom (show 2 ∣ 12 by decide) (ZMod 2) a = ZMod.castHom (show 2 ∣ 12 by decide) _ b ↔
      a.val % 2 = b.val % 2)) a b

/-- `0 β 6` and `6 α 2`, but neither relates `0` and `2`. -/
lemma zero_two : β.rel (0 : ZMod 12) (6 : ZMod 12) ∧ α.rel (6 : ZMod 12) (2 : ZMod 12) ∧
    ¬ α.rel (0 : ZMod 12) (2 : ZMod 12) ∧ ¬ β.rel (0 : ZMod 12) (2 : ZMod 12) := by
  rw [(rel_iff 0 6).2.1, (rel_iff 6 2).1, (rel_iff 0 2).1, (rel_iff 0 2).2.1]
  decide

/-- The links of the chain `a, a + 6, a + 2`. -/
lemma links (a : ZMod 12) : β.rel a (a + 6 : ZMod 12) ∧ α.rel (a + 6 : ZMod 12) (a + 2 : ZMod 12) := by
  rw [(rel_iff _ _).2.1, (rel_iff _ _).1]
  revert a
  decide

/-- The chain `a, a + 6, a + 2`. -/
lemma chain_two (a : ZMod 12) : Chain ![α, β] a (a + 2 : ZMod 12) :=
  ⟨2, fun j => if j = 0 then a else if j = 1 then (a + 6 : ZMod 12) else (a + 2 : ZMod 12),
    rfl, rfl, fun j hj => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact ⟨1, (links a).1⟩
      · exact ⟨0, (links a).2⟩⟩

/-- Numbers with the same remainder modulo `2` are joined by a chain. -/
lemma chain_of_rel {a b : ZMod 12} (h : γ.rel a b) : Chain ![α, β] a b := by
  have steps (k : ℕ) : Chain ![α, β] a (a + 2 * k : ZMod 12) := by
    induction k with
    | zero => simpa using Chain.refl (α := ![α, β]) a
    | succ k ih =>
      have e : (a + 2 * (k + 1 : ℕ) : ZMod 12) = a + 2 * k + 2 := by push_cast; ring
      rw [e]
      exact ih.trans (chain_two _)
  have even : ∀ a b : ZMod 12, a.val % 2 = b.val % 2 → ∃ k : Fin 6, b = a + 2 * (k.val : ZMod 12) := by
    decide
  obtain ⟨k, rfl⟩ := even a b ((rel_iff a b).2.2.mp h)
  exact steps k

/-- `α` and `β` relate only numbers with the same remainder modulo `2`. -/
lemma below : α ≤ γ ∧ β ≤ γ := by
  constructor <;> intro (a : ZMod 12) (b : ZMod 12) h
  · have := (rel_iff a b).1.mp h
    exact (rel_iff a b).2.2.mpr (by omega)
  · have := (rel_iff a b).2.1.mp h
    exact (rel_iff a b).2.2.mpr (by omega)

/-- The join is given by the chains, and it is `γ`. -/
lemma join_eq : α ⊔ β = γ ∧ ∀ a b, γ.rel a b ↔ Chain ![α, β] a b := by
  have lub := isLUB_chi ![α, β]
  have le : chi ![α, β] ≤ γ := lub.2 (by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact below.1
    · exact below.2)
  have e : chi ![α, β] = γ := le_antisymm le fun _ _ h => chain_of_rel h
  refine ⟨?_, fun a b => ⟨chain_of_rel, le a b⟩⟩
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at lub
  exact isLUB_pair.unique (e ▸ lub)

/-! ## An operation for a closure

The letters `a`, `b`, `c` are the numbers `0`, `1`, `2` of `Fin 3`. -/

/-- All subsets of `{a, b, c}` except `{a, b}`. -/
def 𝓕 : Set (Set (Fin 3)) := {C | C ≠ {0, 1}}

/-- The only other subset that contains `{a, b}` is the whole set. -/
lemma eq_univ {C : Set (Fin 3)} (hC : C ∈ 𝓕) (h : {0, 1} ⊆ C) : C = Set.univ := by
  have h2 : (2 : Fin 3) ∈ C := by
    by_contra h2
    refine hC (Set.Subset.antisymm (fun x hx => ?_) h)
    fin_cases x
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd hx h2
  refine Set.eq_univ_of_forall fun x => ?_
  fin_cases x
  · exact h (.inl rfl)
  · exact h (.inr rfl)
  · exact h2

/-- So `{a, b}` is not an intersection of other subsets. -/
lemma family_closed : InterClosed 𝓕 := by
  intro 𝓖 h𝓖 (e : ⋂₀ 𝓖 = {0, 1})
  have all : ⋂₀ 𝓖 = Set.univ := Set.sInter_eq_univ.mpr fun C hC =>
    eq_univ (h𝓖 hC) (e ▸ Set.sInter_subset_of_mem hC)
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := (e.symm.trans all).symm ▸ Set.mem_univ 2
  simp at h2

/-- The operation: `s(a, b) = c` and `s(x, y) = x` for all other pairs. -/
def s (x y : Fin 3) : Fin 3 := if x = 0 ∧ y = 1 then 2 else x

/-- The set `{a, b, c}` with the operation `s`. -/
def letters : Alg.{0,0} ⟨Unit, fun _ => 2⟩ := ⟨Fin 3, fun _ x => s (x 0) (x 1)⟩

/-- A subset is closed under `s` unless it contains `a` and `b` and not `c`. -/
lemma closed_iff (C : Set (Fin 3)) :
    (∀ x ∈ C, ∀ y ∈ C, s x y ∈ C) ↔ ¬ (0 ∈ C ∧ 1 ∈ C ∧ 2 ∉ C) := by
  constructor
  · rintro h ⟨h0, h1, h2⟩
    exact h2 (h 0 h0 1 h1)
  · intro h x hx y hy
    unfold s
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      by_contra h2
      exact h ⟨hx, hy, h2⟩
    · exact hx

lemma unless_iff (C : Set (Fin 3)) : ¬ (0 ∈ C ∧ 1 ∈ C ∧ 2 ∉ C) ↔ C ∈ 𝓕 := by
  constructor
  · rintro h rfl
    exact h (by simp)
  · rintro hC ⟨h0, h1, h2⟩
    exact h2 (eq_univ hC (Set.pair_subset h0 h1) ▸ Set.mem_univ 2)

lemma subalgebras_letters : subalgebras letters = 𝓕 := by
  refine Set.ext fun (C : Set (Fin 3)) => Iff.trans ?_ ((closed_iff C).trans (unless_iff C))
  constructor
  · rintro ⟨U, rfl⟩ x hx y hy
    exact U.closed () ![x, y] (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
  · exact fun h => ⟨⟨C, fun _ x hx => h _ (hx (0 : Fin 2)) _ (hx (1 : Fin 2))⟩, rfl⟩

/-- `alg.closure.eg-joins`, all three parts. The closure operators are arbitrary ones with the given
closed sets, and such operators exist. -/
theorem eg_joins :
    -- two points
    (∀ p q : ℝ × ℝ, p ≠ q →
      {p} ∈ convexSets ∧ {q} ∈ convexSets ∧ ({p} ∪ {q} : Set (ℝ × ℝ)) ∉ convexSets ∧
      IsLeast {C | C ∈ convexSets ∧ {p} ∪ {q} ⊆ C} (segment ℝ p q) ∧
      (∃ c : ClosureOperator (Set (ℝ × ℝ)), closedSets c = convexSets) ∧
      ∀ c : ClosureOperator (Set (ℝ × ℝ)), closedSets c = convexSets →
        c ({p} ∪ {q}) = segment ℝ p q) ∧
    -- two remainders
    ((∀ a b : ZMod 12, (α.rel a b ↔ a.val % 4 = b.val % 4) ∧
        (β.rel a b ↔ a.val % 6 = b.val % 6) ∧ (γ.rel a b ↔ a.val % 2 = b.val % 2)) ∧
      (β.rel (0 : ZMod 12) (6 : ZMod 12) ∧ α.rel (6 : ZMod 12) (2 : ZMod 12) ∧
        ¬ α.rel (0 : ZMod 12) (2 : ZMod 12) ∧ ¬ β.rel (0 : ZMod 12) (2 : ZMod 12)) ∧
      (¬ ∀ a b d, α.rel a b ∨ β.rel a b → α.rel b d ∨ β.rel b d → α.rel a d ∨ β.rel a d) ∧
      (α ⊔ β).rel (0 : ZMod 12) (2 : ZMod 12) ∧
      (∀ a : ZMod 12, β.rel a (a + 6 : ZMod 12) ∧ α.rel (a + 6 : ZMod 12) (a + 2 : ZMod 12)) ∧
      α ⊔ β = γ ∧ (∀ a b, (α ⊔ β).rel a b ↔ Chain ![α, β] a b) ∧ α ≤ γ ∧ β ≤ γ ∧
      Nat.gcd 4 6 = 2) ∧
    -- an operation for a closure
    ((∀ C ∈ 𝓕, {0, 1} ⊆ C → C = Set.univ) ∧ InterClosed 𝓕 ∧
      (∃ c : ClosureOperator (Set (Fin 3)), closedSets c = 𝓕) ∧
      (∀ c : ClosureOperator (Set (Fin 3)), closedSets c = 𝓕 → c {0, 1} = Set.univ ∧
        ∀ S : Set (Fin 3), c S = (gen (A := letters) S).set) ∧
      (s 0 1 = 2 ∧ ∀ x y, ¬ (x = 0 ∧ y = 1) → s x y = x) ∧
      (∀ C : Set (Fin 3), (∀ x ∈ C, ∀ y ∈ C, s x y ∈ C) ↔ ¬ (0 ∈ C ∧ 1 ∈ C ∧ 2 ∉ C)) ∧
      ∀ C : Set (Fin 3), (∀ x ∈ C, ∀ y ∈ C, s x y ∈ C) ↔ C ∈ 𝓕) := by
  refine ⟨fun p q h => ⟨point_closed p, point_closed q, points_not_closed h, segment_least p q,
      convex_algebraic.1, fun c hc => closure_eq c hc (segment_least p q)⟩,
    ⟨rel_iff, zero_two, fun h => ?_, ?_, links, join_eq.1, fun a b => ?_, below.1, below.2, rfl⟩,
    ⟨fun _ => eq_univ, family_closed, ⟨_, closedSets_ofFamily family_closed⟩, fun c hc => ⟨?_, ?_⟩,
      ⟨rfl, fun _ _ h => ite_eq_right h⟩, closed_iff, fun C => (closed_iff C).trans (unless_iff C)⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := zero_two
    exact (h _ _ _ (.inr h1) (.inl h2)).elim h3 h4
  · -- the chain `0, 6, 2`
    rw [join_eq.1]
    exact (join_eq.2 _ _).mpr ⟨2,
      fun j => if j = 0 then (0 : ZMod 12) else if j = 1 then (6 : ZMod 12) else (2 : ZMod 12),
      rfl, rfl, fun j hj => by
        obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · exact ⟨1, zero_two.1⟩
        · exact ⟨0, zero_two.2.1⟩⟩
  · rw [join_eq.1]
    exact join_eq.2 a b
  · have h : c {0, 1} ∈ 𝓕 := hc ▸ c.idempotent _
    exact eq_univ h (c.le_closure _)
  · intro S
    have e := apply_eq c S
    rw [hc, ← subalgebras_letters] at e
    exact e.trans (gen_eq (A := letters) S).symm

end Arche.Lessons.First.W2Closure.Joins

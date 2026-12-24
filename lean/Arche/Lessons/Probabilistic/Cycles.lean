import Arche.Lessons.Probabilistic.Choices
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Choose one vertex from each part of a cycle such that no two chosen vertices are neighbours. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Probabilistic.Cycles
open Choices

variable {m n : ℕ} (f : Fin (m + 1) → Fin n)

/-- One vertex from each part. -/
abbrev Choice : Type := ∀ i : Fin n, {x : Fin (m + 1) // f x = i}

/-- The event of the edge from `x` to `x + 1`: both ends are chosen. -/
def both (x : Fin (m + 1)) (c : Choice f) : Prop :=
  (c (f x) : Fin (m + 1)) = x ∧ (c (f (x + 1)) : Fin (m + 1)) = x + 1

/-- The two parts in which the ends lie. -/
def parts (x : Fin (m + 1)) : Finset (Fin n) := {f x, f (x + 1)}

/-- The event depends only on the choices in the two parts. -/
lemma both_depends (x : Fin (m + 1)) : UsesOnly (both f x) (parts f x) := by
  intro c c' h
  rw [both, both, h (f x) (by simp [parts]), h (f (x + 1)) (by simp [parts])]

lemma card_part (hf : ∀ i, (univ.filter fun x => f x = i).card = 11) (i : Fin n) :
    Fintype.card {x : Fin (m + 1) // f x = i} = 11 := by
  rw [Fintype.card_subtype]; exact hf i

/-- Step 1. Ends in different sets are both chosen with the probability `1/121`. -/
lemma chance_different (hf : ∀ i, (univ.filter fun x => f x = i).card = 11)
    [∀ i, Nonempty {x : Fin (m + 1) // f x = i}] (x : Fin (m + 1)) (h : f x ≠ f (x + 1)) :
    chance (both f x) = 1 / 121 := by
  have e : both f x = fun c => c (f x) = ⟨x, rfl⟩ ∧ c (f (x + 1)) = ⟨x + 1, rfl⟩ := by
    funext c; simp [both, Subtype.ext_iff]
  rw [e, chance_and (fun c : Choice f => c (f x) = ⟨x, rfl⟩)
    (fun c : Choice f => c (f (x + 1)) = ⟨x + 1, rfl⟩) {f x} {f (x + 1)}
    (fun c c' hc => by simp only [hc _ (mem_singleton_self _)])
    (fun c c' hc => by simp only [hc _ (mem_singleton_self _)]) (by simpa using h),
    chance_value, chance_value, card_part f hf, card_part f hf]
  norm_num

/-- Step 1. Ends in the same set are never both chosen. -/
lemma chance_same (hm : 1 ≤ m) (x : Fin (m + 1)) (h : f x = f (x + 1)) :
    chance (both f x) = 0 := by
  have : ∀ c, ¬ both f x c := by
    rintro c ⟨h₁, h₂⟩
    have : NeZero m := ⟨by omega⟩
    rw [← h, h₁] at h₂
    simp at h₂
  simp [chance, this]

/-- The other edges that have an end in the two parts of the edge from `x` to `x + 1`. -/
def meeting (x : Fin (m + 1)) : Finset (Fin (m + 1)) :=
  univ.filter fun y => y ≠ x ∧ (f y ∈ parts f x ∨ f (y + 1) ∈ parts f x)

/-- Step 2. The two sets have at most `22` vertices, each on two edges, and among these `44`
the edge itself counts twice. -/
lemma card_meeting (hf : ∀ i, (univ.filter fun x => f x = i).card = 11) (x : Fin (m + 1)) :
    (meeting f x).card ≤ 42 := by
  let T : Finset (Fin (m + 1)) := univ.filter fun y => f y ∈ parts f x
  let T' : Finset (Fin (m + 1)) := univ.filter fun y => f (y + 1) ∈ parts f x
  have hT : T.card ≤ 22 := by
    have : T ⊆ (univ.filter fun y => f y = f x) ∪ univ.filter fun y => f y = f (x + 1) := by
      intro y hy; simpa [T, parts] using hy
    exact (card_le_card this).trans ((card_union_le _ _).trans (by rw [hf, hf]))
  have hT' : T'.card = T.card :=
    card_equiv (Equiv.addRight 1) fun y => by simp [T, T']
  have both : x ∈ T ∩ T' := by simp [T, T', parts]
  have e : meeting f x = (T ∪ T').erase x := by
    ext y; simp [meeting, T, T']
  have := card_union_add_card_inter T T'
  have := card_pos.mpr ⟨x, both⟩
  rw [e, card_erase_of_mem (mem_union_left _ (mem_inter.mp both).1)]
  omega

/-- Step 2. The local lemma with `d = 42`, as `e · 43 / 121 < 0.97`. -/
theorem numbers : Real.exp 1 * (1 / 121) * ((42 : ℕ) + 1) < 0.97 := by
  have := Real.exp_one_lt_d9
  norm_num at this ⊢
  linarith

theorem choose (hm : 1 ≤ m) (hf : ∀ i, (univ.filter fun x => f x = i).card = 11) :
    ∃ c : Choice f, ∀ x, ¬ both f x c := by
  have ne (i) : Nonempty {x : Fin (m + 1) // f x = i} :=
    Fintype.card_pos_iff.mp (by rw [card_part f hf]; norm_num)
  refine avoidAll (both f) (parts f) (both_depends f) (meeting f) ?_ 42 (1 / 121)
    (card_meeting f hf) (fun x => ?_) (numbers.le.trans (by norm_num))
  · intro x y hy h
    obtain ⟨i, hi, hj⟩ := not_disjoint_iff.mp h
    refine mem_filter.mpr ⟨mem_univ _, hy, ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact Or.inl hi
    · exact Or.inr (mem_singleton.mp hj ▸ hi)
  · by_cases h : f x = f (x + 1)
    · rw [chance_same f hm x h]; norm_num
    · exact (chance_different f hf x h).le

/-- `x.comb.probabilistic.cycles.solution`: the vertices of a cycle with `11 n` vertices are
divided into the `n` sets `{x | f x = i}` with `11` elements each. -/
theorem solution (n : ℕ) (f : Fin (11 * n) → Fin n)
    (hf : ∀ i, (univ.filter fun x => f x = i).card = 11) :
    ∃ c : Fin n → Fin (11 * n), (∀ i, f (c i) = i) ∧
      ∀ i j, ¬ (SimpleGraph.cycleGraph (11 * n)).Adj (c i) (c j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨m, hm⟩ : ∃ m, 11 * n = m + 1 := ⟨11 * n - 1, by omega⟩
  revert f
  rw [hm]
  intro f hf
  obtain ⟨c, hc⟩ := choose f (by omega) hf
  have key (i j : Fin n) (h : (c j : Fin (m + 1)) = c i + 1) : False := by
    refine hc (c i) ⟨congrArg (fun k => (c k : Fin (m + 1))) (c i).2, ?_⟩
    rw [← h]
    exact congrArg (fun k => (c k : Fin (m + 1))) (c j).2
  refine ⟨fun i => c i, fun i => (c i).2, fun i j h => ?_⟩
  rw [SimpleGraph.cycleGraph_eq_circulantGraph, SimpleGraph.circulantGraph_adj] at h
  rcases h.2 with h | h
  · exact key j i (by rw [← Set.mem_singleton_iff.mp h]; abel)
  · exact key i j (by rw [← Set.mem_singleton_iff.mp h]; abel)

end Arche.Lessons.Probabilistic.Cycles

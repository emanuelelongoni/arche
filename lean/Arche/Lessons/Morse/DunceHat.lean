import Arche.Lessons.Morse.Paths

/-! The dunce hat with 8 vertices: no free simplex, and matchings (top.morse.false-collapsible.witness).
The vertices `1, …, 8` of the text are here `0, …, 7`. -/
noncomputable section
namespace Arche.Lessons.Morse.DunceHat
open Matching Finset Paths Relation
open Arche.Lessons.Simplicial.Chains (Complex simplex)
open Arche.Lessons.Simplicial.Collapse
open Arche.Lessons.Simplicial.Components (Parts edge)
open Arche.Lessons.Morse.Inequalities (critical inequalities)

/-- The 17 triangles `124, 125, …, 468`, with all numbers one smaller. -/
def triangles : List (Finset (Fin 8)) :=
  [{0,1,3},{0,1,4},{0,1,7},{0,2,5},{0,2,6},{0,2,7},{0,3,4},{0,5,6},{1,2,3},{1,2,4},{1,2,6},{1,5,6},
    {1,5,7},{2,3,5},{2,4,7},{3,4,7},{3,5,7}]

/-- The complex `K`: the triangles with all their edges and vertices. -/
def hat : Complex (Fin 8) where
  faces := {s | ∃ t ∈ triangles, s ⊆ t}
  empty := ⟨{0,1,3},by simp [triangles],empty_subset _⟩
  down := fun ⟨t,h,a⟩ sub => ⟨t,h,sub.trans a⟩

instance : DecidablePred (· ∈ hat.faces) := fun s =>
  inferInstanceAs (Decidable (∃ t ∈ triangles, s ⊆ t))

/-- There are 24 edges. Three of them lie in three triangles, and all others in two. -/
theorem edges : (univ.filter fun s : Finset (Fin 8) => s ∈ hat.faces ∧ s.card = 2).card = 24 ∧
    ∀ s : Finset (Fin 8), s ∈ hat.faces → s.card = 2 → (triangles.filter (s ⊆ ·)).length =
      if s = {0,1} ∨ s = {0,2} ∨ s = {1,2} then 3 else 2 := by
  constructor <;> decide +kernel

/-- No simplex is contained in exactly one other simplex: if `s ∪ {a}` is a simplex with `a ∉ s`, there
is another vertex `b` such that `s ∪ {b}` is one. -/
lemma other : ∀ s : Finset (Fin 8), s.Nonempty → ∀ a, a ∉ s → insert a s ∈ hat.faces →
    ∃ b, b ∉ s ∧ b ≠ a ∧ insert b s ∈ hat.faces := by decide +kernel

theorem notFree (s : Finset (Fin 8)) (a : Fin 8) : ¬ Free hat s a := by
  rintro ⟨pos,ha,large,only⟩
  obtain ⟨b,hb,ne,h⟩ := other s pos a ha large
  rcases only _ h (subset_insert _ _) with e | e
  · exact hb (e ▸ mem_insert_self _ _)
  · exact ne ((mem_insert.mp (e ▸ mem_insert_self b s : b ∈ insert a s)).resolve_right hb)

/-- `K` does not collapse to a smaller complex. -/
theorem collapsesOnlyToItself {L : Complex (Fin 8)} (h : Steps hat L) : L = hat := by
  rcases ReflTransGen.cases_head h with e | ⟨N,⟨s,a,f,_⟩,_⟩
  · exact e.symm
  · exact (notFree s a f).elim

/-- `K` does not collapse to a vertex. -/
theorem notCollapsible : ¬ Collapsible hat := by
  rintro ⟨v,h⟩
  have e : ({0,1,3} : Finset (Fin 8)) ∈ (simplex {v}).faces := by
    rw [collapsesOnlyToItself h]
    exact (by decide +kernel : ({0,1,3} : Finset (Fin 8)) ∈ hat.faces)
  have := card_le_card (show ({0,1,3} : Finset (Fin 8)) ⊆ {v} from e)
  rw [card_singleton] at this
  exact absurd this (by decide)

/-- The 23 pairs of a matching with the critical simplices `{7}`, `{0,6}` and `{0,1,7}`. -/
def pairs : List (Finset (Fin 8) × Finset (Fin 8)) :=
  [({0,7},{0,2,7}),({1,7},{1,5,7}),({1,5},{1,5,6}),({1,6},{1,2,6}),({2,6},{0,2,6}),({0,2},{0,2,5}),
    ({0,5},{0,5,6}),({2,5},{2,3,5}),({2,3},{1,2,3}),({1,2},{1,2,4}),({1,3},{0,1,3}),({0,1},{0,1,4}),
    ({0,3},{0,3,4}),({2,4},{2,4,7}),({3,4},{3,4,7}),({3,5},{3,5,7}),({1},{1,4}),({2},{2,7}),({3},{3,7}),
    ({0},{0,4}),({4},{4,7}),({6},{5,6}),({5},{5,7})]

lemma allPairs {P : Finset (Fin 8) × Finset (Fin 8) → Prop} [DecidablePred P]
    (h : (pairs.all fun p => decide (P p)) = true) : ∀ p ∈ pairs, P p :=
  fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

def matching : SimplexMatching hat where
  pairs := {p | p ∈ pairs}
  lower := allPairs (P := fun p => p.1 ∈ hat.faces ∧ p.1.Nonempty) (by decide +kernel)
  upper := allPairs (P := fun p => p.2 ∈ hat.faces ∧ p.2.Nonempty) (by decide +kernel)
  under := allPairs (P := fun p => p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1) (by decide +kernel)
  disjoint := by
    have h : (pairs.all fun p => pairs.all fun q => decide (p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)) = true := by decide +kernel
    exact fun p hp q hq => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq)

/-- The matching is acyclic: along a path the pairs come later in the list. -/
theorem matchingAcyclic : matching.Acyclic := by
  refine acyclicOf (f := fun s => 23 - (pairs.map Prod.fst).idxOf s) ?_
  have h : (pairs.all fun p => pairs.all fun q => decide (p ≠ q → p.1.card = q.1.card → q.1 ⊆ p.2 →
      23 - (pairs.map Prod.fst).idxOf q.1 < 23 - (pairs.map Prod.fst).idxOf p.1)) = true := by
    decide +kernel
  exact fun p hp q hq => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq)

/-- It has exactly 3 critical simplices. -/
theorem matchingCritical (s : Finset (Fin 8)) :
    matching.Critical s ↔ s = {7} ∨ s = {0,6} ∨ s = {0,1,7} := by
  have h : ∀ s : Finset (Fin 8), ((s ∈ hat.faces ∧ s.Nonempty) ∧
      (pairs.all fun p => decide (s ≠ p.1 ∧ s ≠ p.2)) = true) ↔
      s = {7} ∨ s = {0,6} ∨ s = {0,1,7} := by decide +kernel
  rw [← h s]
  exact and_congr_right fun _ => ⟨fun g => List.all_eq_true.mpr fun p hp => decide_eq_true (g p hp),
    allPairs⟩

/-- By the theorem on critical simplices no acyclic matching on `K` has only one critical simplex:
this would be a vertex, and `K` would collapse to it. -/
theorem notOne (M : SimplexMatching hat) (hM : M.Acyclic) : {s | M.Critical s}.ncard ≠ 1 := by
  intro h
  obtain ⟨c,hc⟩ := Set.ncard_eq_one.mp h
  have crit (s : Finset (Fin 8)) : M.Critical s ↔ s = c := Set.ext_iff.mp hc s
  -- there is a critical vertex
  obtain ⟨_,le,_⟩ := inequalities ℚ hat M hM
  have pos : 0 < critical M 0 := by
    refine lt_of_lt_of_le ?_ (le 0)
    rw [bettiZero]
    have := Fintype.ofFinite (Parts (edge hat))
    exact Nat.card_pos_iff.mpr ⟨⟨Quotient.mk _ ⟨0,(by decide +kernel : ({0} : Finset (Fin 8)) ∈
      hat.faces)⟩⟩,inferInstance⟩
  obtain ⟨s,hs,card⟩ := (Set.ncard_pos (Set.toFinite _)).mp pos
  obtain ⟨v,rfl⟩ := card_eq_one.mp card
  refine notCollapsible ⟨v,(Building.building hat M hM).2 (simplex {v}) ?_ ?_ ?_⟩
  · exact fun t ht => hat.down hs.1.1 ht
  · intro t ht
    rw [(crit t).mp ht,← (crit _).mp hs]
    exact Subset.refl _
  · intro p hp
    have no (t : Finset (Fin 8)) (ne : t.Nonempty) (h : {v} ≠ t) : t ∉ (simplex {v}).faces := fun g =>
      (subset_singleton_iff.mp g).elim ne.ne_empty fun e => h e.symm
    exact iff_of_false (no _ (M.lower p hp).2 (hs.2 p hp).1) (no _ (M.upper p hp).2 (hs.2 p hp).2)

end Arche.Lessons.Morse.DunceHat

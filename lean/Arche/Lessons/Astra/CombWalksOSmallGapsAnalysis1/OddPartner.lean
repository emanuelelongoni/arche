import Arche.Lessons.Counting.Handshake
import Mathlib.Combinatorics.SimpleGraph.Metric

open Finset
open Arche.Lessons.Counting.Handshake

namespace Arche.Lessons.Astra.CombWalksOSmallGapsAnalysis1.OddPartner

/-- Adjacency records the existence of an edge label joining the given vertices. -/
def adjacency {V E : Type*} (a b : E → V) (noLoops : ∀ e, a e ≠ b e) :
    SimpleGraph V where
  Adj u v := ∃ e, (a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u)
  symm := ⟨by
    intro u v
    rintro ⟨e, h | h⟩
    · exact ⟨e, Or.inr h⟩
    · exact ⟨e, Or.inl h⟩⟩
  loopless := ⟨by
    rintro u ⟨e, h | h⟩ <;> exact noLoops e (h.1.trans h.2.symm)⟩

/-- Degree counts incident labels, including different labels with the same endpoints. -/
noncomputable def degreeOf {V E : Type*} [Fintype E] (a b : E → V) (v : V) : ℕ := by
  classical
  exact degree a b v

/-- Each odd-degree vertex reaches a distinct odd-degree vertex by a shortest path. -/
theorem oddPartner {V E : Type*} [Fintype V] [Fintype E] (a b : E → V)
    (noLoops : ∀ e, a e ≠ b e) (x : V) (hx : Odd (degreeOf a b x)) :
    ∃ z : V, z ≠ x ∧ Odd (degreeOf a b z) ∧ Nonempty ((adjacency a b noLoops).Path x z) := by
  classical
  let G := adjacency a b noLoops
  let C := {v : V // G.Reachable x v}
  let D := {e : E // G.Reachable x (a e) ∧ G.Reachable x (b e)}
  have edge (e : E) : G.Adj (a e) (b e) := ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  let left (e : D) : C := ⟨a e, e.property.1⟩
  let right (e : D) : C := ⟨b e, e.property.2⟩
  let root : C := ⟨x, SimpleGraph.Reachable.rfl⟩
  have hd (v : C) : degree left right v = degreeOf a b v.val := by
    let inside (e : E) := G.Reachable x (a e) ∧ G.Reachable x (b e)
    let weight (e : E) : ℕ := if v.val = a e ∨ v.val = b e then 1 else 0
    change (∑ e : D, if v = left e ∨ v = right e then 1 else 0) = ∑ e, weight e
    have same (e : D) : (v = left e ∨ v = right e) ↔ (v.val = a e ∨ v.val = b e) := by
      refine or_congr ⟨congrArg Subtype.val, ?_⟩ ⟨congrArg Subtype.val, ?_⟩
      · intro h
        exact Subtype.ext h
      · intro h
        exact Subtype.ext h
    simp only [same, ← show ∀ e : D, weight e.val =
      (if v.val = a e ∨ v.val = b e then 1 else 0) by intros; rfl]
    rw [← Finset.sum_subtype (p := inside) (univ.filter inside) (by simp) weight]
    refine sum_subset (filter_subset _ _) ?_
    intro e _ he
    have hn : ¬ (v.val = a e ∨ v.val = b e) := by
      intro hi
      apply he
      simp only [mem_filter, mem_univ, true_and, inside]
      rcases hi with h | h
      · have ha : G.Reachable x (a e) := h ▸ v.property
        exact ⟨ha, ha.trans (edge e).reachable⟩
      · have hb : G.Reachable x (b e) := h ▸ v.property
        exact ⟨hb.trans (edge e).symm.reachable, hb⟩
    simp [weight, hn]
  have hr : Odd (degree left right root) := by simpa only [hd] using hx
  let odds : Finset C := univ.filter (fun v => Odd (degree left right v))
  have he : Even odds.card := oddCount left right fun e =>
    fun h => noLoops e (congrArg Subtype.val h)
  have hroot : root ∈ odds := by simp [odds, hr]
  have other : ∃ z ∈ odds, z ≠ root := by
    by_contra! h
    have ho : odds = {root} := by
      ext z
      simp only [mem_singleton]
      exact ⟨h z, fun hz => hz.symm ▸ hroot⟩
    simp [ho] at he
  obtain ⟨z, hz, hzroot⟩ := other
  have hne : z.val ≠ x := fun h => hzroot (Subtype.ext h)
  have hodd : Odd (degreeOf a b z.val) := by
    change z ∈ univ.filter (fun v => Odd (degree left right v)) at hz
    rw [← hd]
    exact (mem_filter.mp hz).2
  obtain ⟨p, hp, _⟩ := z.property.exists_path_of_dist
  exact ⟨z.val, hne, hodd, ⟨⟨p, hp⟩⟩⟩

end Arche.Lessons.Astra.CombWalksOSmallGapsAnalysis1.OddPartner

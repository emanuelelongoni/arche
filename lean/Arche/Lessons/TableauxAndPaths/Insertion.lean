import Mathlib
import Arche.Lessons.TableauxAndPaths.Tableaux

namespace Arche.Lessons.TableauxAndPaths.Insertion
open Arche.Lessons.TableauxAndPaths.Tableaux YoungDiagram Finset

/- A filling is its chain of subdiagrams of entries < j. Thus the label j
occurs in row r exactly when that row grows across cut j. During one
insertion compare the old and new filling at the same cut. An extra box
in row r is the pending replacement in that row. Scan labels in increasing
order, stopping at the first larger entry in r. In reverse scan decreasing
labels, stopping at the largest smaller entry in the pending row. -/

variable {a b c d : Y} {r m : ℕ}

lemma rowsLe (h : a ≤ b) (i : ℕ) : a.rowLen i ≤ b.rowLen i := by
  by_contra! e
  have t : (i,b.rowLen i) ∈ a := mem_iff_lt_rowLen.mpr e
  exact lt_irrefl _ (mem_iff_lt_rowLen.mp (show (i,b.rowLen i) ∈ b from h t))

lemma diagramLe (h : ∀ i, a.rowLen i ≤ b.rowLen i) : a ≤ b := by
  rintro ⟨i,j⟩ p
  exact mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp p).trans_le (h i))

lemma hits (h : Edge a c) (e : a.rowLen r ≠ c.rowLen r) : AddRow a c r := by
  obtain ⟨k,t⟩ := strictRow h (by rintro rfl; contradiction)
  by_cases eq : r = k
  · exact eq.symm ▸ t
  exact (e (by simp [(addFacts t).2.2,eq])).elim

lemma longer (t : AddRow a b r) : b.rowLen r = a.rowLen r + 1 := by
  simp [(addFacts t).2.2]

/-- At the next larger entry in this row we bump it into the next row.
At a skipped label the column is unchanged in both scans. -/
inductive Pass : Y → Y → Y → Y → ℕ → Prop
| waiting (a c : Y) : Pass a a c c 0
| start {a d : Y} (t : AddRow a d 0) : Pass a a a d 1
| skip {a b c d : Y} {r : ℕ} (t : AddRow a b r) (u : AddRow c d r)
    (old : a.rowLen r = c.rowLen r) (new : b.rowLen r = d.rowLen r) : Pass a b c d 0
| replace {a b d : Y} {r : ℕ} (t : AddRow a b r) (u : AddRow b d (r+1))
    (column : b.rowLen (r+1) ≤ a.rowLen r) : Pass a b b d 0

lemma columnBound (t : AddRow a b r) : b.rowLen (r+1) ≤ a.rowLen r := by
  simpa [(addFacts t).2.2] using a.rowLen_anti r (r+1) (by omega)

lemma insertStep (h : Edge a b) (g : Edge a c) (k : ℕ) (hk : k ≤ 1)
    (fresh : k = 1 → a = b ∧ a = c) : ∃ d, Pass a b c d k ∧ Edge b d ∧ Edge c d := by
  by_cases one : k = 1
  · obtain ⟨rfl,rfl⟩ := fresh one
    obtain ⟨d,t⟩ := grow a 0 (by omega)
    exact ⟨d,one.symm ▸ Pass.start t,addEdge t,addEdge t⟩
  have zero : k = 0 := by omega
  subst k
  by_cases pending : a = b
  · subst b
    exact ⟨c,.waiting a c,g,same _⟩
  obtain ⟨r,t⟩ := strictRow h pending
  by_cases miss : a.rowLen r = c.rowLen r
  · -- The row has not reached its next larger entry. The box above
    -- already exists, so the pending box is legal at this cut too.
    obtain ⟨d,u⟩ := grow c r (by
      intro i hi
      have above := b.rowLen_anti i r hi.le
      rw [longer t,(addFacts t).2.2 i,ite_eq_right hi.ne] at above
      have := rowsLe g.1 i
      omega)
    have le : b ≤ d := diagramLe fun i => by
      rw [(addFacts t).2.2,(addFacts u).2.2]
      exact Nat.add_le_add_right (rowsLe g.1 i) _
    have size := g.2
    have := (addFacts t).2.1
    have := (addFacts u).2.1
    exact ⟨d,.skip t u miss (by rw [longer t,longer u,miss]),⟨le,by omega⟩,addEdge u⟩
  -- The displaced entry is in this column. The next row has at most
  -- this many earlier entries, hence the bump goes weakly left.
  have e := nextUnique t (hits g miss)
  subst c
  have col := columnBound t
  obtain ⟨d,u⟩ := grow b (r+1) (by
    intro i hi
    apply lt_of_lt_of_le _ (b.rowLen_anti i r (by omega))
    rw [longer t]
    omega)
  exact ⟨d,.replace t u col,addEdge u,addEdge u⟩

lemma reverseStep (h : Edge b d) (g : Edge c d) :
    ∃ a k, Pass a b c d k ∧ Edge a b ∧ Edge a c := by
  by_cases done : c = d
  · subst c
    exact ⟨b,0,.waiting b d,same _,h⟩
  obtain ⟨r,u⟩ := strictRow g done
  by_cases miss : b.rowLen r = d.rowLen r
  · obtain ⟨a,t⟩ := shrink b r (by
      have below := rowsLe h.1 (r+1)
      rw [(addFacts u).2.2 (r+1)] at below
      simp at below
      have := c.rowLen_anti r (r+1) (by omega)
      have := longer u
      omega)
    have le : a ≤ c := diagramLe fun i => by
      have p := rowsLe h.1 i
      rw [(addFacts t).2.2,(addFacts u).2.2] at p
      exact Nat.le_of_add_le_add_right p
    have size := h.2
    have := (addFacts t).2.1
    have := (addFacts u).2.1
    exact ⟨a,0,.skip t u (by rw [longer t,longer u] at miss; omega) miss,
      addEdge t,le,by omega⟩
  have e := prevUnique (hits h miss) u
  subst c
  cases r with
  | zero => exact ⟨b,1,.start u,same _,same _⟩
  | succ r =>
    -- The entry directly above guarantees that the upward search can start.
    obtain ⟨a,t⟩ := shrink b r (by
      have above := d.rowLen_anti r (r+1) (by omega)
      rw [longer u,(addFacts u).2.2 r] at above
      simpa using above)
    exact ⟨a,0,.replace t u (columnBound t),addEdge t,addEdge t⟩

lemma sizeChange (h : Pass a b c d m) : sz d + sz a = sz b + sz c + m := by
  cases h with
  | waiting => omega
  | start t => have := (addFacts t).2.1; omega
  | skip t u _ _ | replace t u _ =>
    have := (addFacts t).2.1; have := (addFacts u).2.1; omega


lemma insertUnique {e : Y} (h : Pass a b c d m) (g : Pass a b c e m) : d = e := by
  cases h <;> cases g <;> grind [rowUnique,nextUnique,longer]

lemma reverseUniqueStep {e : Y} {k : ℕ} (h : Pass a b c d m) (g : Pass e b c d k) :
    a = e ∧ m = k := by
  cases h <;> cases g <;> try grind [rowUnique,prevUnique,longer]
  all_goals
    rename_i t
    have := (addFacts t).2.1
    omega

def insertion : Process where
  rel := Pass
  push := insertStep
  pop := reverseStep
  size := sizeChange
  unique := insertUnique
  reverse := reverseUniqueStep

/-- comb.tableaux.square-sum.proof-by-insertion. Read one value at a time,
record the successive final shapes, and undo the last insertion first. -/
theorem squareSum (n : ℕ) : ∑ a : Shape n, f a ^ 2 = n.factorial := by
  have undo : Function.Injective (insertion.pair (n := n)) := insertion.oneToOne
  have recover : Function.Surjective (insertion.pair (n := n)) := insertion.onto
  let e : Perm n ≃ Pairs n := Equiv.ofBijective _ ⟨undo,recover⟩
  have count := Fintype.card_congr e
  unfold Pairs at count
  rw [Fintype.card_sigma,Fintype.card_perm,Fintype.card_fin] at count
  simpa only [Fintype.card_prod,f,pow_two] using count.symm

end Arche.Lessons.TableauxAndPaths.Insertion

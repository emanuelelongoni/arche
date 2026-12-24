import Mathlib
import Arche.Lessons.Graphs.Basic

open SimpleGraph Finset
namespace Arche.Lessons.Graphs.Colouring
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma greedy {D : ℕ} (h : ∀ v, G.degree v ≤ D) (s : Finset V) :
    ∃ c : V → Fin (D+1), ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert v s hv ih =>
    obtain ⟨c,hc⟩ := ih
    let bad := (G.neighborFinset v ∩ s).image c
    have small : bad.card < Fintype.card (Fin (D+1)) := by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans
        ((card_le_card inter_subset_left).trans (by simpa using h v)))
    obtain ⟨b,hb⟩ := exists_mem_notMem_of_card_lt_card
      (show bad.card < (univ : Finset (Fin (D+1))).card by simpa using small)
    have free (x) (hx : x ∈ s) (a : G.Adj v x) : c x ≠ b :=
      fun e => hb.2 (mem_image.mpr ⟨x,by simp [hx,a],e⟩)
    refine ⟨Function.update c v b, ?_⟩
    intro x hx' y hy' a
    have nx : x ∈ s → x ≠ v := by grind
    have ny : y ∈ s → y ≠ v := by grind
    rcases mem_insert.mp hx' with rfl | hx <;> rcases mem_insert.mp hy' with rfl | hy
    · exact (a.ne rfl).elim
    · simpa [ny hy] using (free _ hy a).symm
    · simpa [nx hx] using free _ hx a.symm
    · simpa [nx hx,ny hy] using hc _ hx _ hy a

/-- comb.graphs.colouring.proof (a), avoiding earlier neighbours' colours. -/
theorem upper {D : ℕ} (h : ∀ v, G.degree v ≤ D) :
    G.chromaticNumber ≤ ↑(D+1) := by
  obtain ⟨c,hc⟩ := greedy G h univ
  exact chromaticNumber_le_iff_colorable.mpr
    ⟨Coloring.mk c fun {_ _} a => hc _ (mem_univ _) _ (mem_univ _) a⟩

omit [DecidableRel G.Adj] in
/-- comb.graphs.colouring.proof (b), counting the fibres of an optimal colouring. -/
theorem lower {a : ℕ} (h : ∀ s : Finset V,
    (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) → s.card ≤ a) :
    Fintype.card V ≤ a * G.chromaticNumber.toNat := by
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  let k := G.chromaticNumber.toNat
  have bound (i : Fin k) : #{x | c x = i} ≤ a := by
    apply h
    intro x hx y hy e
    exact c.valid e ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  calc
    _ = ∑ i : Fin k, #{x | c x = i} :=
      card_eq_sum_card_fiberwise (f := c) fun _ _ => mem_univ _
    _ ≤ ∑ _ : Fin k, a := sum_le_sum fun i _ => bound i
    _ = _ := by simp [k,mul_comm]

/-- comb.graphs.colouring.proof, both bounds for a finite graph. -/
theorem bounds :
    (∀ D : ℕ, (∀ v, G.degree v ≤ D) → G.chromaticNumber ≤ ↑(D+1)) ∧
    (∀ a : ℕ, (∀ s : Finset V, (∀ x ∈ s, ∀ y ∈ s, ¬G.Adj x y) → s.card ≤ a) →
      Fintype.card V ≤ a * G.chromaticNumber.toNat) :=
  ⟨fun _ h => upper G h,fun _ h => lower G h⟩
end Arche.Lessons.Graphs.Colouring

import Mathlib.Topology.Instances.Irrational
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevTopNearnessTouchingFromOutside1.Intervals
open Set

def rationals : Set ℝ := range ((↑) : ℚ → ℝ)
def pieces : Set (Set ℝ) :=
  {Iio 0, Ioi 5} ∪ (fun i : Fin 5 => Ioo (i.val : ℝ) (i.val + 1)) '' univ
def ends : Set ℝ := range (fun i : Fin 6 => (i.val : ℝ))

def Mixed (A U : Set ℝ) : Prop :=
  A ∩ U = rationals ∩ U ∨ A ∩ U = rationalsᶜ ∩ U

lemma cover (x : ℝ) : x ∈ ends ∨ ∃ U ∈ pieces, x ∈ U := by
  simp [ends,pieces,Fin.exists_fin_succ]
  grind

lemma opened {U : Set ℝ} (h : U ∈ pieces) : IsOpen U := by
  rcases h with (h|h)|⟨i,_,rfl⟩
  · rw [h]; exact isOpen_Iio
  · change U = Ioi 5 at h
    rw [h]; exact isOpen_Ioi
  · exact isOpen_Ioo

lemma both {A U : Set ℝ} (o : IsOpen U) (m : Mixed A U) :
    closure U ⊆ frontier A := by
  have q : Dense rationals := Rat.denseRange_cast
  have t : Dense rationalsᶜ := dense_irrational
  have aux {D : Set ℝ} (d : Dense D) (dc : Dense Dᶜ) (e : A ∩ U = D ∩ U) :
      closure U ⊆ frontier A := by
    rw [frontier_eq_closure_inter_closure]
    have left : U ∩ D ⊆ A := by
      rw [inter_comm, ← e]; exact inter_subset_left
    have right : U ∩ Dᶜ ⊆ Aᶜ := by
      intro x hx ha
      exact hx.2 (show x ∈ D ∩ U from e ▸ (show x ∈ A ∩ U from ⟨ha,hx.1⟩)).1
    exact subset_inter (closure_minimal ((d.open_subset_closure_inter o).trans
      (closure_mono left)) isClosed_closure) (closure_minimal
        ((dc.open_subset_closure_inter o).trans (closure_mono right)) isClosed_closure)
  exact m.elim (aux q t) (aux t (by rwa [compl_compl]))

def met (A : Set ℝ) := {U ∈ pieces | (A ∩ U).Nonempty}

theorem certificate (A : Set ℝ)
    (h : ∀ U ∈ pieces, A ∩ U = ∅ ∨ A ∩ U = U ∨ Mixed A U) :
    closure A = (⋃ U ∈ met A, closure U) ∪ (A ∩ ends) ∧
    ∀ i : Fin 5, Mixed A (Ioo (i.val : ℝ) (i.val + 1)) →
      Icc (i.val : ℝ) (i.val + 1) ⊆ frontier A := by
  have fin : pieces.Finite := ((finite_singleton _).insert _).union (finite_univ.image _)
  have f : (met A).Finite := fin.subset fun _ hu => hu.1
  have g : (A ∩ ends).Finite := (finite_range _).subset inter_subset_right
  constructor
  · apply le_antisymm
    · refine closure_minimal ?_ ((f.isClosed_biUnion fun _ _ => isClosed_closure).union g.isClosed)
      intro x hx
      rcases cover x with he|⟨U,hu,hxU⟩
      · exact Or.inr ⟨hx,he⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨U,⟨hu,x,hx,hxU⟩,subset_closure hxU⟩)
    · apply union_subset _ (inter_subset_left.trans subset_closure)
      apply iUnion₂_subset
      intro U hu
      rcases h U hu.1 with empty|full|mix
      · exact (hu.2.ne_empty empty).elim
      · exact closure_mono (full ▸ (show A ∩ U ⊆ A from inter_subset_left))
      · exact (both (opened hu.1) mix).trans frontier_subset_closure
  · intro i hm
    rw [← closure_Ioo (by linarith : (i.val : ℝ) ≠ i.val + 1)]
    exact both isOpen_Ioo hm

example : (0 : ℝ) ∈ ends ∧ (5 : ℝ) ∈ ends :=
  ⟨⟨0, by norm_num⟩,⟨5, by norm_num⟩⟩

example : Mixed rationals (Ioo 0 1) := Or.inl rfl

end Arche.Lessons.Astra.ClaimsDevTopNearnessTouchingFromOutside1.Intervals

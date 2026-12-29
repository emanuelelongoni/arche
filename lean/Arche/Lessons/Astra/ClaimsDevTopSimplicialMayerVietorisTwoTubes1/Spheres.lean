import Arche.Lessons.Simplicial.Cone

open Arche.Lessons.Simplicial.Chains Arche.Lessons.Simplicial.Cone
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes1.Spheres

/-- The chain model adjoins the empty face. Remove it to read the actual simplices. -/
def faces {V : Type} [Finite V] (K : Complex V) : Set (Finset V) :=
  {s | s.Nonempty ∧ s ∈ K.faces}

abbrev V (n : ℕ) := Fin (n+2)
def last (n : ℕ) : V n := Fin.last (n+1)
def base (n : ℕ) : Finset (V n) := Finset.univ.erase (last n)

lemma inBase (n : ℕ) : (0 : V n) ∈ base n := by
  have h : (0 : V n) ≠ last n := by
    intro e
    have u := congrArg Fin.val e
    simp [last] at u
  simp [base,h]

def S (n : ℕ) : Complex (V n) := shell Finset.univ Finset.univ_nonempty
def A (n : ℕ) := simplex (base n)
def lower (n : ℕ) := shell (base n) ⟨0,inBase n⟩

lemma proper (n : ℕ) : base n ⊂ Finset.univ := by
  refine ⟨Finset.subset_univ _, fun h => ?_⟩
  exact Finset.notMem_erase _ _ (h (Finset.mem_univ (last n)))

def B (n : ℕ) : Complex (V n) where
  faces := {s | insert (last n) s ∈ (S n).faces}
  empty := by
    refine ⟨Finset.subset_univ _, fun h => ?_⟩
    have h0 := h (Finset.mem_univ (0:V n))
    have e : (0:V n) = last n := by simpa using h0
    exact (Finset.mem_erase.mp (inBase n)).1 e
  down := fun h g => (S n).down h (Finset.insert_subset_insert _ g)

theorem certificate (n : ℕ) (_hn : 1 ≤ n) :
    (∀ s, s ∈ faces (B n) ↔ s ∈ faces (S n) ∧ insert (last n) s ∈ faces (S n)) ∧
    faces (S n) = faces (A n) ∪ faces (B n) ∧
    Apex (A n) 0 ∧ Apex (B n) (last n) ∧
    faces (A n) ∩ faces (B n) = faces (lower n) := by
  have sub (s : Finset (V n)) (h : s ∈ (B n).faces) : s ∈ (S n).faces :=
    (S n).down h (Finset.subset_insert _ _)
  refine ⟨fun s => ⟨fun h => ⟨⟨h.1,sub s h.2⟩,Finset.insert_nonempty _ _,h.2⟩,
    fun h => ⟨h.1.1,h.2.2⟩⟩, ?_, ?_, ?_, ?_⟩
  · ext s
    constructor
    · rintro ⟨ne,h⟩
      by_cases e : last n ∈ s
      · right
        exact ⟨ne,show insert (last n) s ∈ (S n).faces by rw [Finset.insert_eq_of_mem e]; exact h⟩
      left
      exact ⟨ne,Finset.subset_erase.mpr ⟨Finset.subset_univ _,e⟩⟩
    rintro (⟨ne,h⟩ | ⟨ne,h⟩)
    · exact ⟨ne,lt_of_le_of_lt (show s ≤ base n from h) (proper n)⟩
    exact ⟨ne,sub s h⟩
  · exact fun s hs => Finset.insert_subset (inBase n) hs
  · intro s hs
    change insert (last n) (insert (last n) s) ∈ (S n).faces
    rw [Finset.insert_idem]
    exact hs
  ext s
  constructor
  · rintro ⟨⟨ne,ha⟩,⟨_,hb⟩⟩
    refine ⟨ne,ha,fun h => ?_⟩
    apply (show insert (last n) s ⊂ Finset.univ from hb).2
    intro i hi
    by_cases e : i = last n
    · exact Finset.mem_insert.mpr (Or.inl e)
    exact Finset.mem_insert.mpr (.inr (h (Finset.mem_erase.mpr ⟨e,hi⟩)))
  rintro ⟨ne,hs,h⟩
  refine ⟨⟨ne,hs⟩,ne,Finset.subset_univ _,fun full => h ?_⟩
  intro i hi
  exact (Finset.mem_insert.mp (full (Finset.mem_univ i))).resolve_left (Finset.mem_erase.mp hi).1

end Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes1.Spheres

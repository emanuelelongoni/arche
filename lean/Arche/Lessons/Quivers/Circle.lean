import Arche.Lessons.Quivers.Barcode

/-! The bar code of a triangle that is built up simplex by simplex. -/

namespace Arche.Lessons.Quivers.Circle

open Finset Rep Homology Reduction Ranks IntervalOrder Barcode

/-- The field with two elements. -/
abbrev F := ZMod 2

/-- The simplices `a, b, c, ab, bc, ac, abc`, where `a, b, c` are the numbers `0, 1, 2`. -/
def σ : Fin 7 → Finset (Fin 3) := ![{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}, {0, 1, 2}]

lemma filtration : Filtration σ where
  inj := by decide
  cpx := by unfold IsComplex; decide

instance (T : Matrix (Fin 7) (Fin 7) F) (i j : Fin 7) (b : F) : Decidable (T i j = b) :=
  inferInstance

instance {n : ℕ} (c : Fin n → F) (i : Fin n) (b : F) : Decidable (c i = b) := inferInstance

/-- The boundary matrix. Its columns are `0, 0, 0, a + b, b + c, a + c, ab + bc + ac`. -/
def M : Matrix (Fin 7) (Fin 7) F :=
  !![0, 0, 0, 1, 0, 1, 0;
     0, 0, 0, 1, 1, 0, 0;
     0, 0, 0, 0, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0]

/-- The reduced matrix. The sixth column has become `0`. -/
def R : Matrix (Fin 7) (Fin 7) F :=
  !![0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 1, 0, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 0]

lemma bdS_apply (t s : Finset (Fin 3)) : bdS F t s =
    if 2 ≤ t.card then ∑ p ∈ t, (if s = t.erase p then sgn F t p else 0) else 0 := by
  unfold bdS
  split_ifs
  · rw [_root_.sum_apply]
    exact sum_congr rfl fun p _ => Finsupp.single_apply
  · rfl

lemma bdMatrix_eq : bdMatrix F σ = M := by
  ext i j
  change bdS F (σ j) (σ i) = M i j
  rw [bdS_apply, eq_comm]
  unfold sgn
  revert i j
  decide

/-- Step 1, the reduction: the fifth column is added to the sixth one, and then the fourth one. -/
lemma reach : Reach (bdMatrix F σ) R := by
  rw [bdMatrix_eq]
  have h := Reach.step (Reach.step (Reach.refl (M := M)) (j := 4) (k := 5) (by decide) 1)
    (j := 3) (k := 5) (by decide) 1
  convert h using 1
  decide

/-- Step 1, the result: the last entries of the nonzero columns `4, 5, 7` are in the rows
`2, 3, 6`. -/
lemma isLow_iff (i j : Fin 7) :
    IsLow R i j ↔ (i, j) = (1, 3) ∨ (i, j) = (2, 4) ∨ (i, j) = (5, 6) := by
  unfold IsLow
  revert i j
  decide

lemma reduced : Reduced R := by
  intro i j k h1 h2
  rw [isLow_iff] at h1 h2
  revert i j k
  decide

/-- The first and the last stage of the four bars. The numbers of the stages are `1, …, 7` in the
text and `0, …, 6` here: the bars are `[1, ∞)`, `[2, 4)`, `[3, 5)`, `[6, 7)`. -/
def lo : Fin 4 → Fin 7 := ![0, 1, 2, 5]
/-- See `lo`. -/
def hi : Fin 4 → Fin 7 := ![6, 2, 3, 5]

/-- Step 2: the pairs, and the only zero column whose number is not the row of a pair. -/
lemma exists_bars : ∃ e : Fin 4 ≃ Bar R, ∀ x, birth R (e x) = lo x ∧ last R (e x) = hi x := by
  have low {i j : Fin 7} (h : (i, j) = (1, 3) ∨ (i, j) = (2, 4) ∨ (i, j) = (5, 6)) :
      IsLow R i j := (isLow_iff i j).2 h
  have h0 : (∀ l, R l 0 = 0) ∧ ∀ j, ¬ IsLow R 0 j := by
    simp only [isLow_iff]; decide
  let f : Fin 4 → Bar R := ![.inr ⟨0, h0⟩, .inl ⟨(1, 3), low (by simp)⟩,
    .inl ⟨(2, 4), low (by simp)⟩, .inl ⟨(5, 6), low (by simp)⟩]
  have hf : ∀ x, birth R (f x) = lo x ∧ last R (f x) = hi x := by
    intro x; fin_cases x <;> exact ⟨rfl, rfl⟩
  have inj : Function.Injective f := by
    intro x y e
    have := congrArg (birth R) e
    rw [(hf x).1, (hf y).1] at this
    clear e
    exact (by decide : Function.Injective lo) this
  have surj : Function.Surjective f := by
    have hs (x : Bar R) : birth R x ∈ univ.image lo := by
      rcases x with ⟨⟨i, j⟩, h⟩ | ⟨i, h1, h2⟩
      · have := (isLow_iff i j).1 h
        change i ∈ _
        clear h
        revert i j; decide
      · simp only [isLow_iff] at h2
        change i ∈ _
        have h3 : ∀ i : Fin 7, (∀ l, R l i = 0) → (∀ j : Fin 7, ¬ ((i, j) = (1, 3) ∨
          (i, j) = (2, 4) ∨ (i, j) = (5, 6))) → i ∈ univ.image lo := by decide
        exact h3 i h1 h2
    intro x
    obtain ⟨y, -, hy⟩ := mem_image.1 (hs x)
    exact ⟨y, birth_inj reduced ((hf y).1.trans hy)⟩
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, hf⟩

/-- Step 2: the homology of the stages is the sum of the four bars. -/
theorem total_bars : (homRep F (stage σ) (stage_mono σ)).Iso
    (dsum fun x => interval (up 7) (lo x) (hi x)) := by
  obtain ⟨e, he⟩ := exists_bars
  have h := ((barcode.2 7 σ filtration).2 R reach reduced).2.trans (dsum_reindex e _)
  simp only [he] at h
  exact h

end Arche.Lessons.Quivers.Circle

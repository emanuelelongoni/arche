import Arche.Lessons.GraphMinors.Wagner

open SimpleGraph
namespace Arche.Lessons.GraphMinors.Petersen

/-- Petersen's graph. The vertex `a i` is `Sum.inl i` and `b i` is `Sum.inr i`. -/
def P : SimpleGraph (ZMod 5 ⊕ ZMod 5) where
  Adj
    | .inl i, .inl j => j = i - 1 ∨ j = i + 1
    | .inr i, .inr j => j = i - 2 ∨ j = i + 2
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
  symm := ⟨by rintro (i | i) (j | j) <;> revert i j <;> decide⟩
  loopless := ⟨by rintro (i | i) <;> revert i <;> decide⟩

/-- The three neighbours of each vertex, as in the problem. -/
lemma neighbours (i : ZMod 5) : P.neighborSet (.inl i) = {.inl (i - 1), .inl (i + 1), .inr i} ∧
    P.neighborSet (.inr i) = {.inr (i - 2), .inr (i + 2), .inl i} := by
  constructor <;> ext (j | j) <;> simp [P, eq_comm]

/-- Step 1: the sets `{a i, b i}` are branch sets for `K5`. -/
lemma minor : IsMinor K5 P := by
  let B : ZMod 5 → Set (ZMod 5 ⊕ ZMod 5) := fun i => {.inl i, .inr i}
  have spoke : ∀ i, P.Adj (.inl i) (.inr i) := fun i => rfl
  have diff : ∀ i j : ZMod 5, i ≠ j → (j = i - 1 ∨ j = i + 1) ∨ (j = i - 2 ∨ j = i + 2) := by decide
  refine ⟨B, fun i => connected_iff.2 ⟨⟨.inl i, by simp [B]⟩, ?_⟩, fun i j ne => ?_, fun i j e => ?_⟩
  · have l : Link P (B i) (.inl i) (.inr i) := .single ⟨spoke i, by simp [B], by simp [B]⟩
    rintro x (rfl | rfl) y (rfl | rfl)
    exacts [.refl, l, l.symm, .refl]
  · rw [Set.disjoint_left]
    rintro x (rfl | rfl) (h | h)
    exacts [ne (Sum.inl_injective h), Sum.inl_ne_inr h, Sum.inr_ne_inl h, ne (Sum.inr_injective h)]
  · rcases diff i j e with h | h
    exacts [⟨.inl i, by simp [B], .inl j, by simp [B], h⟩,
      ⟨.inr i, by simp [B], .inr j, by simp [B], h⟩]

/-- x.comb.minors.petersen.solution. (a) Petersen's graph is not planar. (b) It contains no
subdivision of `K5`. The last part is the remark: it contains a subdivision of `K33`. -/
theorem petersen : ¬ Planar P ∧ ¬ HasSubdiv K5 P ∧ HasSubdiv K33 P := by
  have a : ¬ Planar P := fun h => ((Wagner.wagner P).1 h).1 minor
  -- step 2: a branch vertex would have four neighbours
  have b : ¬ HasSubdiv K5 P := by
    rintro ⟨b, L, S⟩
    have four := S.four 0
    have three : ∀ v, (P.neighborSet v).ncard ≤ 3 := by
      have c : ∀ p q r : ZMod 5 ⊕ ZMod 5, ({p, q, r} : Set _).ncard ≤ 3 := fun p q r =>
        (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))
      rintro (i | i)
      · rw [(neighbours i).1]; exact c _ _ _
      · rw [(neighbours i).2]; exact c _ _ _
    have := three (b 0)
    omega
  refine ⟨a, b, ?_⟩
  by_contra c
  exact a ((Kuratowski.kuratowski P).2 ⟨b, c⟩)

end Arche.Lessons.GraphMinors.Petersen

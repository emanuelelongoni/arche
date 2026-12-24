import Arche.Lessons.SurfaceWords.Rotations
import Arche.Lessons.SurfaceWords.CutFold

/-! Cutting and gluing polygons: the idea and Step 1 of top.surfaces.moves.proof.

* `exists_cut_map`, `cut`: a polygon with the word `PQ` arises from two polygons with the words `Pc` and `Qc⁻¹` by gluing
  along `c`; read backwards, this is the cut along a diagonal.
* `fold`: `Xaa⁻¹` and `X`.

`two V W` are the two polygons with the words `V` and `W`, with names from the same alphabet. -/

open Set Topology
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.CutFold
open Arche.Lessons.SurfaceWords.Rotations
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
namespace Arche.Lessons.SurfaceWords.CutGlue
noncomputable section

variable {α : Type*}

/-- Two polygons. -/
abbrev two (V W : Word α) := (poly V).sum (poly W)

/-- The sides of `PQ` and two more ones are the sides of `Pc` and `Qc⁻¹`. -/
def cutSides (P Q : Word α) (c d : α × Bool) :
    Fin (P ++ Q).length ⊕ Bool ≃ Fin (P ++ [c]).length ⊕ Fin (Q ++ [d]).length :=
  Equiv.ofBijective
    (Sum.elim (fun i => if h : (i : ℕ) < P.length then Sum.inl ⟨i, by simp; omega⟩
        else Sum.inr ⟨i - P.length, by have := i.2; simp at this ⊢; omega⟩)
      fun b => if b then Sum.inr ⟨Q.length, by simp⟩ else Sum.inl ⟨P.length, by simp⟩)
    (by
      constructor
      · rintro (i | b) (j | b') e
        · have hi := i.2; have hj := j.2
          simp only [List.length_append] at hi hj
          simp only [Sum.elim_inl] at e
          split_ifs at e <;> simp at e <;> refine congrArg _ (Fin.ext ?_) <;> omega
        · have hi := i.2
          simp only [List.length_append] at hi
          simp only [Sum.elim_inl, Sum.elim_inr] at e
          split_ifs at e <;> simp at e <;> omega
        · have hi := j.2
          simp only [List.length_append] at hi
          simp only [Sum.elim_inl, Sum.elim_inr] at e
          split_ifs at e <;> simp at e <;> omega
        · cases b <;> cases b' <;> simp at e ⊢
      · rintro (i | i)
        · have hi := i.2
          simp only [List.length_append, List.length_singleton] at hi
          rcases Nat.lt_or_ge i P.length with h | h
          · exact ⟨Sum.inl ⟨i, by simp; omega⟩, by simp [h]⟩
          · exact ⟨Sum.inr false, by simp; exact Fin.ext (by simp; omega)⟩
        · have hi := i.2
          simp only [List.length_append, List.length_singleton] at hi
          rcases Nat.lt_or_ge i Q.length with h | h
          · exact ⟨Sum.inl ⟨P.length + i, by simp; omega⟩, by simp⟩
          · exact ⟨Sum.inr true, by simp; exact Fin.ext (by simp; omega)⟩)

lemma cutSides_letter (P Q : Word α) (c d : α × Bool) (i : Fin (P ++ Q).length) :
    (two (P ++ [c]) (Q ++ [d])).letter (cutSides P Q c d (Sum.inl i)) = (poly (P ++ Q)).letter i := by
  have hi := lt_append i
  by_cases h : (i : ℕ) < P.length
  · have e : cutSides P Q c d (Sum.inl i) = Sum.inl ⟨i, by simp; omega⟩ := dite_eq_left h
    rw [e]
    change ((P ++ [c])[(i : ℕ)]'(by simp; omega)).1 = ((P ++ Q)[(i : ℕ)]).1
    rw [List.getElem_append_left h, List.getElem_append_left h]
  · have e : cutSides P Q c d (Sum.inl i) = Sum.inr ⟨i - P.length, by simp; omega⟩ := dite_eq_right h
    rw [e]
    change ((Q ++ [d])[(i - P.length : ℕ)]'(by simp; omega)).1 = ((P ++ Q)[(i : ℕ)]).1
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]

lemma cutSides_diagonal (P Q : Word α) (c : α × Bool) (b : Bool) :
    (two (P ++ [c]) (Q ++ [bar c])).letter (cutSides P Q c (bar c) (Sum.inr b)) = c.1 := by
  rcases b with _ | _
  · change ((P ++ [c])[P.length]'(by simp)).1 = c.1; simp
  · change ((Q ++ [bar c])[Q.length]'(by simp)).1 = c.1; simp

lemma path_diagonal (P Q : Word α) (c : α × Bool) (t : unitInterval) :
    (two (P ++ [c]) (Q ++ [bar c])).path (cutSides P Q c (bar c) (Sum.inr false)) t
      = Sum.inl (circ (P.length + 1) (P.length + dir c.2 t)) := by
  refine congrArg Sum.inl (path_val (by simp) ?_ rfl)
  change (P ++ [c])[P.length]'(by simp) = c
  simp

/-- The two polygons `Pc` and `Qc⁻¹`, glued along `c`, are the polygon `PQ`. The homeomorphism `E` comes
from a map `f` of the two discs onto one, which carries the sides of `P` and `Q` to themselves and the two
sides `c` to the diagonal from the corner `0` to the corner `P.length`. -/
theorem exists_cut_map {P Q : Word α} (hP : P ≠ []) (hQ : Q ≠ []) (c : α × Bool)
    (fP : c.1 ∉ names P) (fQ : c.1 ∉ names Q) :
    ∃ (f : Disc ⊕ Disc → Disc) (E : (two (P ++ [c]) (Q ++ [bar c])).Space ≃ₜ Surface (P ++ Q)),
      (∀ p, E ((two (P ++ [c]) (Q ++ [bar c])).pt p) = (poly (P ++ Q)).pt (f p)) ∧
      (∀ i t, f ((two (P ++ [c]) (Q ++ [bar c])).path (cutSides P Q c (bar c) (Sum.inl i)) t)
        = (poly (P ++ Q)).path i t) ∧
      f (Sum.inl (circ (P.length + 1) P.length)) = circ (P ++ Q).length P.length ∧
      f (Sum.inl (circ (P.length + 1) (P.length + 1))) = circ (P ++ Q).length 0 := by
  have hm := List.length_pos_iff.mpr hP
  have hn := List.length_pos_iff.mpr hQ
  obtain ⟨f, cf, sf, f1, f2, f3, f4⟩ := exists_cut hm hn
  have l1 : (P ++ [c]).length = P.length + 1 := by simp
  have l2 : (Q ++ [bar c]).length = Q.length + 1 := by simp
  -- the points of the sides
  have side (i : Fin (P ++ Q).length) (t : unitInterval) :
      f ((two (P ++ [c]) (Q ++ [bar c])).path (cutSides P Q c (bar c) (Sum.inl i)) t)
        = (poly (P ++ Q)).path i t := by
    have hi := lt_append i
    have d := dir_mem (P ++ Q)[(i : ℕ)].2 t
    by_cases h : (i : ℕ) < P.length
    · have e : cutSides P Q c (bar c) (Sum.inl i) = Sum.inl ⟨i, by simp; omega⟩ := dite_eq_left h
      rw [e]
      change f (Sum.inl ((poly (P ++ [c])).path ⟨i, _⟩ t)) = _
      rw [path_val (y := (P ++ Q)[(i : ℕ)]) l1 (by
        change (P ++ [c])[(i : ℕ)]'(by simp; omega) = _
        rw [List.getElem_append_left h, List.getElem_append_left h]) rfl]
      have : ((i : ℕ) : ℝ) + 1 ≤ P.length := by exact_mod_cast h
      rw [f1 _ ⟨add_nonneg (Nat.cast_nonneg _) d.1, by dsimp only; linarith [d.2]⟩]
      exact (path_val (by simp) rfl rfl).symm
    · have e : cutSides P Q c (bar c) (Sum.inl i) = Sum.inr ⟨i - P.length, by simp; omega⟩ :=
        dite_eq_right h
      rw [e]
      change f (Sum.inr ((poly (Q ++ [bar c])).path ⟨i - P.length, _⟩ t)) = _
      rw [path_val (y := (P ++ Q)[(i : ℕ)]) l2 (by
        change (Q ++ [bar c])[(i - P.length : ℕ)]'(by simp; omega) = _
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]) rfl]
      have : ((i - P.length : ℕ) : ℝ) + 1 ≤ Q.length := by exact_mod_cast (by omega : i - P.length + 1 ≤ Q.length)
      rw [f2 _ ⟨add_nonneg (Nat.cast_nonneg _) d.1, by dsimp only; linarith [d.2]⟩]
      refine (path_val (by simp) rfl ?_).symm
      dsimp only; rw [Nat.cast_sub (by omega)]; ring
  -- the two copies of the diagonal
  have p1 := path_diagonal P Q c
  have p2 (t : unitInterval) :
      (two (P ++ [c]) (Q ++ [bar c])).path (cutSides P Q c (bar c) (Sum.inr true)) t
        = Sum.inr (circ (Q.length + 1) (Q.length + (1 - dir c.2 t))) := by
    refine congrArg Sum.inr (path_val (y := bar c) l2 ?_ (by rw [dir_not]))
    change (Q ++ [bar c])[Q.length]'(by simp) = bar c
    simp
  have fresh (i : Fin (P ++ Q).length) : (poly (P ++ Q)).letter i ≠ c.1 := by
    intro e
    have : c.1 ∈ names (P ++ Q) := e ▸ List.mem_map_of_mem (List.getElem_mem i.2)
    rw [names, List.map_append, List.mem_append] at this
    exact this.elim fP fQ
  obtain ⟨E, hE⟩ := collapse (G := two (P ++ [c]) (Q ++ [bar c])) (H := poly (P ++ Q)) cf sf
    (cutSides P Q c (bar c)) c.1 (cutSides_letter P Q c (bar c))
    (cutSides_diagonal P Q c)
    fresh side (fun t => by rw [p1, p2]; exact f3 _ (dir_mem _ t))
    (fun p q e => by
      rcases f4 p q e with h | ⟨t, ht, h⟩
      · exact Or.inl h
      · right
        refine ⟨⟨dir c.2 t, dir_mem c.2 ⟨t, ht⟩⟩, ?_⟩
        have dd : dir c.2 (dir c.2 t) = t := by unfold dir; split <;> ring
        rw [p1, p2]; dsimp only; rw [dd]; exact h)
  refine ⟨f, E, hE, side, ?_, ?_⟩
  · rw [f1 _ ⟨Nat.cast_nonneg _, le_rfl⟩, List.length_append]
  · have := circ_zero (P.length + 1) (by omega)
    push_cast at this
    rw [this, f1 _ ⟨le_rfl, Nat.cast_nonneg _⟩, List.length_append]

/-- A corner is an end of a side. -/
lemma corner_end (W : Word α) {j : ℕ} (hj : j < W.length) :
    ∃ i, (poly W).path i 0 = circ W.length j ∨ (poly W).path i 1 = circ W.length j :=
  ⟨⟨j, hj⟩, (poly_ends W ⟨j, hj⟩).imp And.left And.left⟩

/-- Cut and glue: the spaces are homeomorphic, and if in one of them all corners are glued to one point,
then in the other one too, because the ends of the diagonal are corners. -/
theorem cut {P Q : Word α} (hP : P ≠ []) (hQ : Q ≠ []) (c : α × Bool)
    (fP : c.1 ∉ names P) (fQ : c.1 ∉ names Q) :
    (two (P ++ [c]) (Q ++ [bar c])).Equi (poly (P ++ Q)) := by
  obtain ⟨f, E, hE, side, e1, e2⟩ := exists_cut_map hP hQ c fP fQ
  have hm := List.length_pos_iff.mpr hP
  have hn := List.length_pos_iff.mpr hQ
  have corner {j : ℕ} (hj : j < (P ++ Q).length) {x} (e : f x = circ (P ++ Q).length j) :
      ∃ i, E ((two (P ++ [c]) (Q ++ [bar c])).pt x) = (poly (P ++ Q)).pt ((poly (P ++ Q)).path i 0) ∨
        E ((two (P ++ [c]) (Q ++ [bar c])).pt x) = (poly (P ++ Q)).pt ((poly (P ++ Q)).path i 1) := by
    obtain ⟨i, hi⟩ := corner_end (P ++ Q) hj
    exact ⟨i, hi.imp (fun h => by rw [hE, e, h]) fun h => by rw [hE, e, h]⟩
  -- the ends of the diagonal
  have diag (t : unitInterval) (ht : t = 0 ∨ t = 1) :
      ∃ j < (P ++ Q).length, f ((two (P ++ [c]) (Q ++ [bar c])).path
        (cutSides P Q c (bar c) (Sum.inr false)) t) = circ (P ++ Q).length j := by
    have : dir c.2 t = 0 ∨ dir c.2 t = 1 := by
      unfold dir; rcases ht with rfl | rfl <;> split <;> simp
    rw [path_diagonal]
    rcases this with h | h
    · exact ⟨P.length, by simp; omega, by rw [h, add_zero, e1]⟩
    · exact ⟨0, by simp; omega, by rw [h, e2, Nat.cast_zero]⟩
  refine equi_of E (fun s => ?_) fun t => ⟨cutSides P Q c (bar c) (Sum.inl t), Or.inl ?_⟩
  · obtain ⟨u, rfl⟩ := (cutSides P Q c (bar c)).surjective s
    rcases u with i | b
    · exact ⟨⟨i, Or.inl (by rw [hE, side])⟩, ⟨i, Or.inr (by rw [hE, side])⟩⟩
    · have same := (two (P ++ [c]) (Q ++ [bar c])).pt_eq_of
        ((cutSides_diagonal P Q c b).trans (cutSides_diagonal P Q c false).symm)
      rw [same, same]
      obtain ⟨j, hj, h0⟩ := diag 0 (Or.inl rfl)
      obtain ⟨j', hj', h1⟩ := diag 1 (Or.inr rfl)
      exact ⟨corner hj h0, corner hj' h1⟩
  · rw [hE, hE, side, side]; exact ⟨rfl, rfl⟩

/-- The sides of `X` and two more ones are the sides of `Xaa⁻¹`. -/
def foldSides (X : Word α) (a b : α × Bool) : Fin X.length ⊕ Bool ≃ Fin (X ++ [a, b]).length :=
  Equiv.ofBijective
    (Sum.elim (fun i => ⟨i, by simp; omega⟩)
      fun e => if e then ⟨X.length + 1, by simp⟩ else ⟨X.length, by simp⟩)
    (by
      constructor
      · rintro (i | b) (j | b') e
        · exact congrArg _ (Fin.ext (by simpa using congrArg Fin.val e))
        · have := congrArg Fin.val e
          cases b' <;> simp at this <;> omega
        · have := congrArg Fin.val e
          cases b <;> simp at this <;> omega
        · cases b <;> cases b' <;> simp at e ⊢
      · intro i
        have hi := lt_append i
        simp only [List.length_cons, List.length_nil] at hi
        rcases (by omega : (i : ℕ) < X.length ∨ (i : ℕ) = X.length ∨ (i : ℕ) = X.length + 1)
          with h | h | h
        · exact ⟨Sum.inl ⟨i, h⟩, rfl⟩
        · exact ⟨Sum.inr false, Fin.ext h.symm⟩
        · exact ⟨Sum.inr true, Fin.ext h.symm⟩)

/-- Two neighbouring sides `aa⁻¹` are glued. If `X` is not empty, the result is a disc with the border
`X`. -/
theorem fold {X : Word α} (hX : X ≠ []) (a : α × Bool) (fX : a.1 ∉ names X) :
    Nonempty (Surface (X ++ [a, bar a]) ≃ₜ Surface X) := by
  obtain ⟨f, cf, sf, f1, f2, f3⟩ := exists_fold (List.length_pos_iff.mpr hX)
  have l1 : (X ++ [a, bar a]).length = X.length + 2 := by simp
  have g0 : (X ++ [a, bar a])[X.length]'(by simp) = a := by simp
  have g1 : (X ++ [a, bar a])[X.length + 1]'(by simp) = bar a := by simp
  have p1 (t : unitInterval) : (poly (X ++ [a, bar a])).path (foldSides X a (bar a) (Sum.inr false)) t
      = circ (X.length + 2) (X.length + dir a.2 t) := path_val l1 g0 rfl
  have p2 (t : unitInterval) : (poly (X ++ [a, bar a])).path (foldSides X a (bar a) (Sum.inr true)) t
      = circ (X.length + 2) (X.length + 1 + (1 - dir a.2 t)) := path_val l1 g1 (by
        rw [dir_not]
        change ((X.length + 1 : ℕ) : ℝ) + _ = _
        push_cast; rfl)
  obtain ⟨E, -⟩ := collapse (G := poly (X ++ [a, bar a])) (H := poly X) cf sf
    (foldSides X a (bar a)) a.1
    (fun i => by
      change ((X ++ [a, bar a])[(i : ℕ)]'(by simp; omega)).1 = (X[(i : ℕ)]).1
      rw [List.getElem_append_left i.2])
    (by
      rintro (_ | _)
      · exact congrArg Prod.fst g0
      · exact (congrArg Prod.fst g1 :))
    (fun i e => fX (e ▸ List.mem_map_of_mem (List.getElem_mem i.2)))
    (fun i t => by
      have d := dir_mem X[(i : ℕ)].2 t
      rw [path_val (y := X[(i : ℕ)]) l1 (List.getElem_append_left i.2) rfl]
      have : ((i : ℕ) : ℝ) + 1 ≤ X.length := by exact_mod_cast i.2
      exact f1 _ ⟨add_nonneg (Nat.cast_nonneg _) d.1, by
        change ((i : ℕ) : ℝ) + _ ≤ _; linarith [d.2]⟩)
    (fun t => by rw [p1, p2]; exact f2 _ (dir_mem _ t))
    (fun p q e => by
      rcases f3 p q e with h | ⟨t, ht, h⟩
      · exact Or.inl h
      · right
        refine ⟨⟨dir a.2 t, dir_mem a.2 ⟨t, ht⟩⟩, ?_⟩
        have dd : dir a.2 (dir a.2 t) = t := by unfold dir; split <;> ring
        rw [p1, p2]; dsimp only; rw [dd]; exact h)
  exact ⟨E⟩

end
end Arche.Lessons.SurfaceWords.CutGlue

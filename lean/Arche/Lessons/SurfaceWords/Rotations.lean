import Arche.Lessons.SurfaceWords.Words

/-! Rotations and reflections of a polygon (Step 1 of top.surfaces.moves.proof): the word `XY` becomes
`YX`, and the word `W` becomes `W⁻¹`. The homeomorphisms of the disc are the multiplication by a number of
norm 1 and the complex conjugation. -/

open Set Topology
open Arche.Lessons.SurfaceWords.Discs
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
namespace Arche.Lessons.SurfaceWords.Rotations
noncomputable section

variable {α : Type*}

/-- Multiplication by a number of norm 1. -/
def turn (u : ℂ) (hu : ‖u‖ = 1) : Disc ≃ₜ Disc where
  toFun z := ⟨u * z, by
    have := z.2; rw [mem_closedBall_zero_iff] at this ⊢; rwa [norm_mul, hu, one_mul]⟩
  invFun z := ⟨u⁻¹ * z, by
    have := z.2; rw [mem_closedBall_zero_iff] at this ⊢; rwa [norm_mul, norm_inv, hu, inv_one, one_mul]⟩
  left_inv z := Subtype.ext (inv_mul_cancel_left₀ (by rintro rfl; simp at hu) _)
  right_inv z := Subtype.ext (mul_inv_cancel_left₀ (by rintro rfl; simp at hu) _)
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

lemma turn_circ (k : ℕ) (a x : ℝ) : turn (circ k a) (norm_circ k a) (circ k x) = circ k (a + x) := by
  apply Subtype.ext
  change (circ k a : ℂ) * circ k x = _
  rw [circ_val, circ_val, circ_val, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Complex conjugation. -/
def reflect : Disc ≃ₜ Disc where
  toFun z := ⟨starRingEnd ℂ z, by
    have := z.2; rw [mem_closedBall_zero_iff] at this ⊢; rwa [RCLike.norm_conj]⟩
  invFun z := ⟨starRingEnd ℂ z, by
    have := z.2; rw [mem_closedBall_zero_iff] at this ⊢; rwa [RCLike.norm_conj]⟩
  left_inv z := Subtype.ext (Complex.conj_conj _)
  right_inv z := Subtype.ext (Complex.conj_conj _)
  continuous_toFun := by refine Continuous.subtype_mk ?_ _; fun_prop
  continuous_invFun := by refine Continuous.subtype_mk ?_ _; fun_prop

lemma reflect_circ {k : ℕ} (hk : 0 < k) (x : ℝ) : reflect (circ k x) = circ k (k - x) := by
  rw [show (k : ℝ) - x = -x + k by ring, circ_add k hk]
  apply Subtype.ext
  change starRingEnd ℂ (circ k x : ℂ) = _
  rw [circ_val, circ_val, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma lt_append {X Y : Word α} (i : Fin (X ++ Y).length) : (i : ℕ) < X.length + Y.length := by
  simpa using i.2

/-- The points of a side, from the length of the word, the letter and the number of the side. -/
lemma path_val {W : Word α} {i : Fin W.length} {t : unitInterval} {n : ℕ} {x : ℝ} {y : α × Bool}
    (hn : W.length = n) (hy : W[(i : ℕ)] = y) (hx : ((i : ℕ) : ℝ) + dir y.2 t = x) :
    (poly W).path i t = circ n x := by subst hn hy hx; rfl

/-- The sides of `XY` and `YX`. -/
def rotSides (X Y : Word α) : Fin (X ++ Y).length ≃ Fin (Y ++ X).length :=
  ⟨fun i => ⟨if (i : ℕ) < X.length then i + Y.length else i - X.length, by
      have := lt_append i; simp only [List.length_append]; split_ifs <;> omega⟩,
    fun i => ⟨if (i : ℕ) < Y.length then i + X.length else i - Y.length, by
      have := lt_append i; simp only [List.length_append]; split_ifs <;> omega⟩,
    fun i => by
      have := lt_append i
      apply Fin.ext; dsimp only; split_ifs <;> omega,
    fun i => by
      have := lt_append i
      apply Fin.ext; dsimp only; split_ifs <;> omega⟩

lemma rotSides_get (X Y : Word α) (i : Fin (X ++ Y).length) :
    (Y ++ X)[(rotSides X Y i : ℕ)] = (X ++ Y)[(i : ℕ)] := by
  have := lt_append i
  simp only [rotSides, Equiv.coe_fn_mk]
  split_ifs with h
  · rw [List.getElem_append_right (by omega), List.getElem_append_left h]; simp
  · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]

/-- A rotation of the polygon. -/
def rotate (X Y : Word α) : Iso (poly (X ++ Y)) (poly (Y ++ X)) where
  e := turn (circ (X ++ Y).length Y.length) (norm_circ _ _)
  σ := rotSides X Y
  letter i := congrArg Prod.fst (rotSides_get X Y i)
  path i t := by
    have hi := lt_append i
    change _ = turn _ _ (circ _ ((i : ℕ) + dir (X ++ Y)[(i : ℕ)].2 t))
    rw [turn_circ]
    have l : (Y ++ X).length = (X ++ Y).length := by simp [add_comm]
    have l' : ((X ++ Y).length : ℝ) = X.length + Y.length := by simp
    by_cases h : (i : ℕ) < X.length
    · refine path_val l (rotSides_get X Y i) ?_
      have : ((rotSides X Y i : ℕ) : ℝ) = i + Y.length := by
        rw [show (rotSides X Y i : ℕ) = i + Y.length from ite_eq_left h]; push_cast; rfl
      rw [this]; ring
    · have : ((rotSides X Y i : ℕ) : ℝ) = i - X.length := by
        rw [show (rotSides X Y i : ℕ) = i - X.length from ite_eq_right h, Nat.cast_sub (by omega)]
      rw [path_val l (rotSides_get X Y i) rfl, ← circ_add _ (by simp; omega), this]
      congr 1; rw [l']; ring

lemma invRev_get (W : Word α) (i : Fin W.length) :
    (FreeGroup.invRev W)[(W.length - (i + 1) : ℕ)]'(by
      have := i.2; simp only [FreeGroup.invRev_length]; omega) = bar W[(i : ℕ)] := by
  have hi := i.2
  have e : W.length - 1 - (W.length - (i + 1)) = (i : ℕ) := by omega
  simp only [FreeGroup.invRev, List.getElem_reverse, List.getElem_map, List.length_map, e]

/-- A reflection of the polygon. -/
def invert (W : Word α) : Iso (poly W) (poly (FreeGroup.invRev W)) where
  e := reflect
  σ := (Fin.revPerm).trans (finCongr FreeGroup.invRev_length.symm)
  letter i := (congrArg Prod.fst (invRev_get W i) :)
  path i t := by
    have hi := i.2
    change _ = reflect (circ _ ((i : ℕ) + dir W[(i : ℕ)].2 t))
    rw [reflect_circ (by omega)]
    refine path_val (y := bar W[(i : ℕ)]) FreeGroup.invRev_length (invRev_get W i) ?_
    rw [dir_not]
    change ((W.length - (i + 1) : ℕ) : ℝ) + _ = _
    rw [Nat.cast_sub (by omega)]; push_cast; ring

end
end Arche.Lessons.SurfaceWords.Rotations

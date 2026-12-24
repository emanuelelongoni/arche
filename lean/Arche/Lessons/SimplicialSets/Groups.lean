import Arche.Lessons.SimplicialSets.Horns
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Tactic

/-!
# Simplicial groups are Kan complexes

A horn in a simplicial group is filled by correcting one face after the other: `w` is replaced by
`w * s_r ((d_r w)⁻¹ * y_r)` for the faces `r < k`, in increasing order, and by
`w * s_{r-1} ((d_r w)⁻¹ * y_r)` for the faces `r > k`, in decreasing order.
-/

universe u

open CategoryTheory Opposite
open scoped Simplicial

namespace Arche.Lessons.SimplicialSets.Groups

open Horns

variable (G : SimplexCategoryᵒᵖ ⥤ GrpCat.{u})

/-- The simplicial set of a simplicial group: forget the multiplication. -/
abbrev underlying : SSet.{u} := G ⋙ forget GrpCat.{u}

/-- The group of `n`-simplices. -/
abbrev Simp (n : ℕ) : Type u := G.obj (op ⦋n⦌)

/-- The face `d_i`, a homomorphism. -/
def d {n : ℕ} (i : Fin (n + 2)) : Simp G (n + 1) →* Simp G n :=
  (G.map (SimplexCategory.δ i).op).hom

/-- The degeneracy `s_i`, a homomorphism. -/
def s {n : ℕ} (i : Fin (n + 1)) : Simp G n →* Simp G (n + 1) :=
  (G.map (SimplexCategory.σ i).op).hom

/-! The rules for faces and degeneracies of `cat.simplicial.set`, read in the groups. -/

theorem d_d {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) (x : Simp G (n + 2)) :
    d G i (d G j.succ x) = d G j (d G i.castSucc x) :=
  SSet.δ_comp_δ_apply (S := underlying G) h x

theorem d_s_self {n : ℕ} (i : Fin (n + 1)) (x : Simp G n) : d G i.castSucc (s G i x) = x :=
  SSet.δ_comp_σ_self_apply (S := underlying G) i x

theorem d_s_succ {n : ℕ} (i : Fin (n + 1)) (x : Simp G n) : d G i.succ (s G i x) = x :=
  SSet.δ_comp_σ_succ_apply (S := underlying G) i x

theorem d_s_of_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (h : i ≤ j.castSucc)
    (x : Simp G (n + 1)) : d G i.castSucc (s G j.succ x) = s G j (d G i x) :=
  SSet.δ_comp_σ_of_le_apply (S := underlying G) h x

theorem d_s_of_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (h : j.castSucc < i)
    (x : Simp G (n + 1)) : d G i.succ (s G j.castSucc x) = s G j (d G i x) :=
  SSet.δ_comp_σ_of_gt_apply (S := underlying G) h x

variable {G}

/-- The faces of a horn, as elements of the group of `n`-simplices. -/
abbrev GFaces (G : SimplexCategoryᵒᵖ ⥤ GrpCat.{u}) (n : ℕ) (k : Fin (n + 2)) :=
  ∀ i : Fin (n + 2), i ≠ k → Simp G n

/-- The horn condition for elements of the groups. -/
abbrev Horn {n : ℕ} {k : Fin (n + 2)} (y : GFaces G n k) : Prop := IsHorn (X := underlying G) y

/-- The horn condition in the groups. -/
theorem horn_d {n : ℕ} {k : Fin (n + 3)} {y : GFaces G (n + 1) k} (hy : Horn y)
    {i j : Fin (n + 2)} (hi : i.castSucc ≠ k) (hj : j.succ ≠ k) (h : i ≤ j) :
    d G i (y j.succ hj) = d G j (y i.castSucc hi) := hy i j hi hj h

/-- The correction `z = (d_r w)⁻¹ y_r` has trivial faces `i < r` if `d_i w = y_i`. -/
theorem lower_face {n : ℕ} {k : Fin (n + 3)} {y : GFaces G (n + 1) k} (hy : Horn y)
    (w : Simp G (n + 2)) {i j : Fin (n + 2)} (hi : i.castSucc ≠ k) (hj : j.succ ≠ k) (h : i ≤ j)
    (hw : d G i.castSucc w = y i.castSucc hi) :
    d G i ((d G j.succ w)⁻¹ * y j.succ hj) = 1 := by
  calc d G i ((d G j.succ w)⁻¹ * y j.succ hj)
      = (d G i (d G j.succ w))⁻¹ * d G i (y j.succ hj) := by rw [map_mul, map_inv]
    _ = (d G j (d G i.castSucc w))⁻¹ * d G i (y j.succ hj) := by rw [d_d G h]
    _ = (d G j (y i.castSucc hi))⁻¹ * d G i (y j.succ hj) := by rw [hw]
    _ = 1 := by rw [horn_d hy hi hj h, inv_mul_cancel]

/-- The correction `z = (d_r w)⁻¹ y_r` has trivial faces `i - 1` for `i > r` if `d_i w = y_i`. -/
theorem upper_face {n : ℕ} {k : Fin (n + 3)} {y : GFaces G (n + 1) k} (hy : Horn y)
    (w : Simp G (n + 2)) {i j : Fin (n + 2)} (hi : i.castSucc ≠ k) (hj : j.succ ≠ k) (h : i ≤ j)
    (hw : d G j.succ w = y j.succ hj) :
    d G j ((d G i.castSucc w)⁻¹ * y i.castSucc hi) = 1 := by
  calc d G j ((d G i.castSucc w)⁻¹ * y i.castSucc hi)
      = (d G j (d G i.castSucc w))⁻¹ * d G j (y i.castSucc hi) := by rw [map_mul, map_inv]
    _ = (d G i (d G j.succ w))⁻¹ * d G j (y i.castSucc hi) := by rw [d_d G h]
    _ = (d G i (y j.succ hj))⁻¹ * d G j (y i.castSucc hi) := by rw [hw]
    _ = 1 := by rw [horn_d hy hi hj h, inv_mul_cancel]

/-- One correction in Step 1: the face `r` becomes right, the faces `i < r` do not change. -/
theorem correct_before {n : ℕ} {k : Fin (n + 2)} {y : GFaces G n k} (hy : Horn y)
    (r : Fin (n + 1)) (hr : r.castSucc < k) (w : Simp G (n + 1))
    (hw : ∀ i hi, i < r.castSucc → d G i w = y i hi) :
    ∀ i hi, i ≤ r.castSucc →
      d G i (w * s G r ((d G r.castSucc w)⁻¹ * y r.castSucc hr.ne)) = y i hi := by
  intro i hi hir
  rw [map_mul]
  rcases hir.eq_or_lt with rfl | hlt
  · rw [d_s_self, mul_inv_cancel_left]
  · -- `d_i s_r z = s_{r-1} d_i z = 1`
    cases n with
    | zero => exact absurd hlt (by have := r.isLt; simp only [Fin.lt_def, Fin.val_castSucc]; omega)
    | succ n =>
      obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1), r = j.succ :=
        Fin.exists_succ_eq_of_ne_zero (by rintro rfl; simp at hlt) |>.imp fun _ h => h.symm
      obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 2), i = i'.castSucc :=
        ⟨i.castLT (by simp only [Fin.lt_def, Fin.val_castSucc] at hlt; omega), rfl⟩
      have hij : i ≤ j.castSucc := by
        simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
      have hz : d G i ((d G j.castSucc.succ w)⁻¹ * y j.castSucc.succ hr.ne) = 1 :=
        lower_face hy w (j := j.castSucc) hi hr.ne hij (hw _ hi hlt)
      rw [d_s_of_le G hij]
      erw [hz]
      rw [map_one, mul_one, hw _ hi hlt]

/-- Step 1. There is `w` with `d_i w = y_i` for all `i < k`. -/
theorem faces_before {n : ℕ} {k : Fin (n + 2)} {y : GFaces G n k} (hy : Horn y) :
    ∃ w : Simp G (n + 1), ∀ i hi, i < k → d G i w = y i hi := by
  suffices h : ∀ r : ℕ, r ≤ k.val →
      ∃ w : Simp G (n + 1), ∀ i hi, i.val < r → d G i w = y i hi from h k.val le_rfl
  intro r
  induction r with
  | zero => exact fun _ => ⟨1, fun i _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro hr
    obtain ⟨w, hw⟩ := ih (by omega)
    have hrn : r < n + 1 := by have := k.isLt; omega
    exact ⟨_, fun i hi h => correct_before hy ⟨r, hrn⟩ (Fin.lt_def.2 hr) w
      (fun i hi h => hw i hi h) i hi (Fin.le_def.2 (Nat.lt_succ_iff.1 h))⟩

/-- One correction in Step 2, with `r = p + 1 > k`: the face `r` becomes right, the faces `i < k`
and `i > r` do not change. -/
theorem correct_after {n : ℕ} {k : Fin (n + 2)} {y : GFaces G n k} (hy : Horn y)
    (p : Fin (n + 1)) (hp : k < p.succ) (w : Simp G (n + 1))
    (hw : ∀ i hi, i < k ∨ p.succ < i → d G i w = y i hi) :
    ∀ i hi, i < k ∨ p.succ ≤ i →
      d G i (w * s G p ((d G p.succ w)⁻¹ * y p.succ hp.ne')) = y i hi := by
  intro i hi hip
  rw [map_mul]
  by_cases hEq : i = p.succ
  · subst hEq
    rw [d_s_succ, mul_inv_cancel_left]
  cases n with
  | zero =>
    exfalso
    have := i.isLt; have := p.isLt
    simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_succ] at *
    omega
  | succ n =>
    rcases hip with hlt | hge
    · -- `i < k ≤ r - 1`: `d_i s_{r-1} z = s_{r-2} d_i z = 1`
      obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1), p = j.succ :=
        Fin.exists_succ_eq_of_ne_zero (by
          rintro rfl
          simp only [Fin.lt_def, Fin.val_succ, Fin.val_zero] at hp hlt
          omega) |>.imp fun _ h => h.symm
      obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 2), i = i'.castSucc :=
        ⟨i.castLT (by have := k.isLt; simp only [Fin.lt_def] at hlt; omega), rfl⟩
      have hij : i ≤ j.castSucc := by
        simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hlt hp ⊢; omega
      have hz := lower_face hy w hi hp.ne'
        (hij.trans (Fin.castSucc_lt_succ (i := j)).le) (hw _ hi (Or.inl hlt))
      rw [d_s_of_le G hij, hz, map_one, mul_one, hw _ hi (Or.inl hlt)]
    · -- `i > r`: `d_i s_{r-1} z = s_{r-1} d_{i-1} z = 1`
      have hgt : p.succ < i := lt_of_le_of_ne hge (Ne.symm hEq)
      obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 2), i = i'.succ :=
        Fin.exists_succ_eq_of_ne_zero (by rintro rfl; simp at hgt) |>.imp fun _ h => h.symm
      obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1), p = j.castSucc :=
        ⟨p.castLT (by
          have := i.isLt; simp only [Fin.lt_def, Fin.val_succ] at hgt; omega), rfl⟩
      have hji : j.succ ≤ i := by
        simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hgt ⊢; omega
      have hz : d G i ((d G j.succ.castSucc w)⁻¹ * y j.succ.castSucc hp.ne') = 1 :=
        upper_face hy w (i := j.succ) hp.ne' hi hji (hw _ hi (Or.inr hgt))
      rw [d_s_of_gt G (lt_of_lt_of_le Fin.castSucc_lt_succ hji)]
      erw [hz]
      rw [map_one, mul_one, hw _ hi (Or.inr hgt)]

/-- Step 2. There is `w` with `d_i w = y_i` for all `i ≠ k`. -/
theorem faces_all {n : ℕ} {k : Fin (n + 2)} {y : GFaces G n k} (hy : Horn y) :
    ∃ w : Simp G (n + 1), ∀ i hi, d G i w = y i hi := by
  -- after `t` corrections the faces `i < k` and the last `t` faces are right
  suffices h : ∀ t : ℕ, t + k.val ≤ n + 1 → ∃ w : Simp G (n + 1),
      ∀ i hi, i < k ∨ n + 1 < i.val + t → d G i w = y i hi by
    have := k.isLt
    obtain ⟨w, hw⟩ := h (n + 1 - k.val) (by omega)
    refine ⟨w, fun i hi => hw i hi ?_⟩
    have : i.val ≠ k.val := fun h => hi (Fin.ext h)
    rw [Fin.lt_def]
    omega
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨w, hw⟩ := faces_before hy
    exact ⟨w, fun i hi h => hw i hi (h.resolve_right (by have := i.isLt; omega))⟩
  | succ t ih =>
    intro ht
    obtain ⟨w, hw⟩ := ih (by omega)
    have hp : k < (⟨n - t, by omega⟩ : Fin (n + 1)).succ := by
      simp only [Fin.lt_def, Fin.val_succ]; omega
    refine ⟨_, fun i hi h => correct_after hy ⟨n - t, by omega⟩ hp w
      (fun i hi h => hw i hi (h.imp_right fun h => ?_)) i hi (h.imp_right fun h => ?_)⟩
    · simp only [Fin.lt_def, Fin.val_succ] at h; omega
    · simp only [Fin.le_def, Fin.val_succ]; omega

/-- `cat.simplicial.groups.proof`: a simplicial group, that is a functor `Δᵒᵖ → Grp`, is a Kan
complex as a simplicial set. -/
theorem simplicialGroup_isKan (G : SimplexCategoryᵒᵖ ⥤ GrpCat.{u}) :
    IsKan (G ⋙ forget GrpCat.{u}) := by
  intro n k y hy
  obtain ⟨w, hw⟩ := faces_all (G := G) hy
  exact ⟨w, fun i hi => hw i hi⟩

end Arche.Lessons.SimplicialSets.Groups

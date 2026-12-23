import Arche.Lessons.SimplicialSets.Horns
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Tactic

/-!
# Inner horns do not give outer horns

In the nerve of the ordered set `0 < 1` every inner horn has a filler, but the outer horn `Λ_0[2]`
with `x₀₁ = f : 0 → 1` and `x₀₂ = 1₀` has none: a filler would contain an arrow `1 → 0`.
-/

universe u

open CategoryTheory Opposite
open scoped Simplicial

namespace Arche.Lessons.SimplicialSets.FalseHorn

open Horns

section Inner

/-! ### Inner horns in the nerve of an ordered set

A simplex of the nerve is an increasing string of corners. All corners, and all steps from one
corner to the next, lie in the face `0` or in the last face, and an inner horn has both. -/

variable {P : Type u} [Preorder P]

/-- The simplicial identity on corners. -/
theorem succAbove_comm {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) (t : Fin (n + 1)) :
    j.succ.succAbove (i.succAbove t) = i.castSucc.succAbove (j.succAbove t) := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.le_def, Fin.ext_iff] at *
  split_ifs <;> simp_all <;> omega

/-- Two faces of a horn have the same value at a common corner, first for `i < j`. -/
theorem agree_lt {n : ℕ} {k : Fin (n + 3)} {y : Faces (nerve P) (n + 1) k} (hy : IsHorn y)
    {i j : Fin (n + 2)} (hij : i ≤ j) (hi : i.castSucc ≠ k) (hj : j.succ ≠ k)
    (p q : Fin (n + 2)) (h : i.castSucc.succAbove p = j.succ.succAbove q) :
    (y i.castSucc hi).obj p = (y j.succ hj).obj q := by
  have hp : p ≠ j := by
    rintro rfl
    rw [Fin.succAbove_of_le_castSucc _ _ (by simpa using hij)] at h
    exact Fin.succAbove_ne _ _ h.symm
  obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hp
  rw [← succAbove_comm hij] at h
  obtain rfl := Fin.succAbove_right_injective h
  have := congrArg (fun z : ComposableArrows P n => z.obj t) (hy i j hi hj hij)
  exact this.symm

/-- Two faces of a horn have the same value at a common corner. -/
theorem agree {n : ℕ} {k : Fin (n + 3)} {y : Faces (nerve P) (n + 1) k} (hy : IsHorn y)
    {a b : Fin (n + 3)} (ha : a ≠ k) (hb : b ≠ k) (p q : Fin (n + 2))
    (h : a.succAbove p = b.succAbove q) : (y a ha).obj p = (y b hb).obj q := by
  have key : ∀ {a b : Fin (n + 3)} (ha : a ≠ k) (hb : b ≠ k) (p q : Fin (n + 2)), a < b →
      a.succAbove p = b.succAbove q → (y a ha).obj p = (y b hb).obj q := by
    intro a b ha hb p q hab h
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hab)
    obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 2), i.castSucc = a :=
      ⟨a.castLT (by have := j.succ.isLt; simp only [Fin.lt_def] at hab; omega), rfl⟩
    exact agree_lt hy (Fin.castSucc_lt_succ_iff.1 hab) ha hb p q h
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact key ha hb p q hab h
  · rw [Fin.succAbove_right_injective h]
  · exact (key hb ha q p hab h.symm).symm

/-- `cat.simplicial.nerve`, for an ordered set: every inner horn in its nerve has a filler. -/
theorem nerve_hasInnerFillers : HasInnerFillers (nerve P) := by
  intro n k y hk hy
  obtain ⟨h0, h1⟩ := hk
  cases n with
  | zero => simp only [Fin.lt_def, Fin.val_last, Fin.val_zero] at h0 h1; omega
  | succ n =>
    -- the corner `v` of the filler, read in the face `0` or in the last face
    let val : Fin (n + 3) → P := fun v =>
      Fin.cases ((y (Fin.last _) h1.ne').obj 0) (fun p => (y 0 h0.ne).obj p) v
    have hval : ∀ (i : Fin (n + 3)) (hi : i ≠ k) (p : Fin (n + 2)),
        val (i.succAbove p) = (y i hi).obj p := by
      intro i hi p
      induction hv : i.succAbove p using Fin.cases with
      | zero =>
        refine agree hy _ hi 0 p ?_
        rw [hv, Fin.succAbove_last]
        rfl
      | succ q =>
        refine agree hy _ hi q p ?_
        rw [hv, Fin.succAbove_zero]
    have hmono : Monotone val := by
      refine Fin.monotone_iff_le_succ.2 fun j => ?_
      induction j using Fin.cases with
      | zero =>
        have h := leOfHom ((y (Fin.last _) h1.ne').map (homOfLE (Fin.zero_le (1 : Fin (n + 2)))))
        rw [← hval, ← hval, Fin.succAbove_last] at h
        exact h
      | succ q =>
        have h := leOfHom ((y 0 h0.ne).map (homOfLE (Fin.castSucc_lt_succ (i := q)).le))
        rw [← hval, ← hval, Fin.succAbove_zero] at h
        exact h
    exact ⟨hmono.functor, fun i hi => nerve.ext_of_isThin (funext fun p => hval i hi p)⟩

end Inner

/-- The only arrow `f : 0 → 1` that is not an identity. -/
def f : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le _)

/-- There is no arrow `1 → 0`. -/
theorem no_arrow_back : IsEmpty ((1 : Fin 2) ⟶ 0) :=
  ⟨fun g => absurd (leOfHom g) (by decide)⟩

/-- The horn `Λ_0[2]` with `x₀₂ = 1₀` (the face `1`) and `x₀₁ = f` (the face `2`). -/
def outer : Faces (nerve (Fin 2)) 1 0 := fun i _ =>
  if i = 1 then ComposableArrows.mk₁ (𝟙 (0 : Fin 2)) else ComposableArrows.mk₁ f

/-- The two edges begin at the same corner, so they are a horn. -/
theorem outer_isHorn : IsHorn outer := by
  intro i j hi hj hij
  obtain rfl : i = 1 := by
    fin_cases i
    · exact absurd rfl hi
    · rfl
  obtain rfl : j = 1 := by
    fin_cases j
    · exact absurd hij (by decide)
    · rfl
  refine nerve.ext_of_isThin (funext fun p => ?_)
  obtain rfl : p = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- A filler would have an edge `x₁₂ : 1 → 0`. -/
theorem outer_no_filler : ¬ ∃ x, IsFiller outer x := by
  rintro ⟨x, hx⟩
  have h1 : ComposableArrows.obj' (n := 2) x 1 = (1 : Fin 2) :=
    congrArg (fun z : ComposableArrows (Fin 2) 1 => z.obj 1) (hx 2 (by decide))
  have h2 : ComposableArrows.obj' (n := 2) x 2 = (0 : Fin 2) :=
    congrArg (fun z : ComposableArrows (Fin 2) 1 => z.obj 1) (hx 1 (by decide))
  have x12 : ComposableArrows.obj' (n := 2) x 1 ⟶ ComposableArrows.obj' (n := 2) x 2 :=
    ComposableArrows.map' x 1 2
  rw [h1, h2] at x12
  exact no_arrow_back.false x12

/-- `cat.simplicial.false-horn.witness`: in the nerve of the ordered set `0 < 1` every inner horn has
a filler, but the horn `Λ_0[2]` with `x₀₁ = f` and `x₀₂ = 1₀` has none. So the claim that a
simplicial set with fillers for all inner horns is a Kan complex is false. -/
theorem falseHorn :
    HasInnerFillers (nerve (Fin 2)) ∧
      (IsHorn outer ∧ ¬ ∃ x, IsFiller outer x) ∧
      ¬ ∀ X : SSet.{0}, HasInnerFillers X → IsKan X :=
  ⟨nerve_hasInnerFillers, ⟨outer_isHorn, outer_no_filler⟩, fun h =>
    outer_no_filler (h _ nerve_hasInnerFillers 1 0 outer outer_isHorn)⟩

/-- What is true: Kan complexes are quasicategories, that is their inner horns have fillers. -/
theorem kan_hasInnerFillers {X : SSet.{u}} (h : IsKan X) : HasInnerFillers X :=
  fun n k y _ hy => h n k y hy

end Arche.Lessons.SimplicialSets.FalseHorn

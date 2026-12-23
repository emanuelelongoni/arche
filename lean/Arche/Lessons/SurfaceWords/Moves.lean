import Arche.Lessons.SurfaceWords.Calculus

/-! top.surfaces.moves.proof: cutting and gluing. `V ∼ W` says that `|V|` and `|W|` are homeomorphic.

The steps are first proved with the old names of the letters (`stepB`, …, `stepE`), for signed letters,
together with the statement about the corners that top.surfaces.normal-form.proof needs. The names on the
right hand side are changed at the end. -/

open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.CutGlue
open Arche.Lessons.SurfaceWords.Rotations Arche.Lessons.SurfaceWords.Calculus
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
open FreeGroup (invRev)
namespace Arche.Lessons.SurfaceWords.Moves

variable {α : Type*}

/-- Step 2 with a new letter `c`. Cut `aXaY` into `aXc` and `aYc⁻¹`, reflect the second part, glue
along `a`, reflect. -/
lemma cutB (a c : α × Bool) (X Y : Word α) (aX : a.1 ∉ names X) (aY : a.1 ∉ names Y)
    (cX : c.1 ∉ names X) (cY : c.1 ∉ names Y) (ac : a.1 ≠ c.1) :
    Sim (a :: X ++ a :: Y) ([bar c, bar c] ++ invRev X ++ Y) := by
  have h : Sim (a :: X ++ a :: Y) ((X ++ [c]) ++ (c :: invRev Y)) := by
    refine cut_glue c a (by simp) (by simp) (by simp) (by simp) (by letters) (by letters) (by letters)
      (by letters) (rotate [a] (X ++ [c])) ((invert _).trans (isoOfEq (by words)))
  refine h.trans ((Sim.inv _).trans ((Sim.of_eq ?_).trans (Sim.rot Y ([bar c, bar c] ++ invRev X))))
  words

/-- Step 3 with a new letter `c`. Cut `aUVa⁻¹Y` into `aUc` and `Va⁻¹Yc⁻¹`, rotate both parts and glue
along `a`. -/
lemma cutC (a c : α × Bool) (U V Y : Word α) (aU : a.1 ∉ names U) (aV : a.1 ∉ names V)
    (aY : a.1 ∉ names Y) (cU : c.1 ∉ names U) (cV : c.1 ∉ names V) (cY : c.1 ∉ names Y)
    (ac : a.1 ≠ c.1) :
    Sim (a :: (U ++ V) ++ bar a :: Y) (bar c :: (V ++ U) ++ c :: Y) := by
  have h : Sim ((a :: U) ++ (V ++ bar a :: Y)) ((U ++ [c]) ++ (Y ++ [bar c] ++ V)) := by
    refine cut_glue c a (by simp) (by simp) (by simp) (by simp) (by letters) (by letters) (by letters)
      (by letters) (rotate [a] (U ++ [c])) ?_
    exact (isoOfEq (by words)).trans ((rotate (V ++ [bar a]) (Y ++ [bar c])).trans (isoOfEq (by words)))
  refine (Sim.of_eq (by words)).trans (h.trans ((Sim.of_eq ?_).trans
    ((Sim.rot (U ++ [c] ++ Y) (bar c :: V)).trans (Sim.of_eq ?_))))
  · words
  · words

/-- Step 2: `aXaY ∼ aaX⁻¹Y`. -/
lemma stepB (a : α × Bool) (X Y : Word α) (aX : a.1 ∉ names X) (aY : a.1 ∉ names Y) :
    Sim (a :: X ++ a :: Y) ([a, a] ++ invRev X ++ Y) := by
  have h := cutB (some a.1, a.2) (none, !a.2) (lift X) (lift Y) (by letters) (by letters) (by letters)
    (by letters) (by simp)
  refine (sim_lift _).trans ((Sim.of_eq ?_).trans (h.trans ((sim_down _ a.1 ?_).trans (Sim.of_eq ?_))))
  · simp only [lift_append, lift_cons]
  · letters
  · rw [← lift_invRev]
    simp only [List.map_append, down_lift, List.map_cons, List.map_nil, bar, down_none, Bool.not_not]

/-- Step 3: `aUVa⁻¹Y ∼ aVUa⁻¹Y`. -/
lemma stepC (a : α × Bool) (U V Y : Word α) (aU : a.1 ∉ names U) (aV : a.1 ∉ names V)
    (aY : a.1 ∉ names Y) :
    Sim (a :: (U ++ V) ++ bar a :: Y) (a :: (V ++ U) ++ bar a :: Y) := by
  have h := cutC (some a.1, a.2) (none, !a.2) (lift U) (lift V) (lift Y) (by letters) (by letters)
    (by letters) (by letters) (by letters) (by letters) (by simp)
  refine (sim_lift _).trans ((Sim.of_eq ?_).trans (h.trans ((sim_down _ a.1 ?_).trans (Sim.of_eq ?_))))
  · simp only [lift_append, lift_cons]
  · letters
  · simp only [List.map_append, down_lift, List.map_cons, bar, down_none, Bool.not_not]

/-- Step 3, second half: the word `aXa⁻¹Y` is a rotation of `a⁻¹YaX`, so `Y` can be rotated too. -/
lemma stepC' (a : α × Bool) (X U V : Word α) (aX : a.1 ∉ names X) (aU : a.1 ∉ names U)
    (aV : a.1 ∉ names V) :
    Sim (a :: X ++ bar a :: (U ++ V)) (a :: X ++ bar a :: (V ++ U)) := by
  refine (Sim.rot (a :: X) (bar a :: (U ++ V))).trans ?_
  have h := stepC (bar a) U V X aU aV aX
  rw [bar_bar] at h
  exact h.trans (Sim.rot (bar a :: (V ++ U)) (a :: X))

/-- Step 3 for arbitrary rotations. -/
lemma stepC_rotated (a : α × Bool) {X X' Y Y' : Word α} (hX : X.IsRotated X') (hY : Y.IsRotated Y')
    (aX : a.1 ∉ names X) (aY : a.1 ∉ names Y) :
    Sim (a :: X ++ bar a :: Y) (a :: X' ++ bar a :: Y') := by
  have cutAt {X X' : Word α} (h : X.IsRotated X') : ∃ U V, X = U ++ V ∧ X' = V ++ U := by
    obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp h
    exact ⟨X.take n, X.drop n, (List.take_append_drop n X).symm, List.rotate_eq_drop_append_take hn⟩
  obtain ⟨U, V, rfl, rfl⟩ := cutAt hX
  obtain ⟨S, T, rfl, rfl⟩ := cutAt hY
  exact (stepC a U V (S ++ T) (by letters) (by letters) aY).trans
    (stepC' a (V ++ U) S T (by letters) (by letters) (by letters))

/-- Step 4: `aXbYa⁻¹Zb⁻¹T ∼ aba⁻¹b⁻¹TZYX`. -/
lemma stepD (a b : α × Bool) (X Y Z T : Word α) (ab : a.1 ≠ b.1)
    (aX : a.1 ∉ names X) (aY : a.1 ∉ names Y) (aZ : a.1 ∉ names Z) (aT : a.1 ∉ names T)
    (bX : b.1 ∉ names X) (bY : b.1 ∉ names Y) (bZ : b.1 ∉ names Z) (bT : b.1 ∉ names T) :
    Sim (a :: X ++ b :: Y ++ bar a :: Z ++ bar b :: T) ([a, b, bar a, bar b] ++ T ++ Z ++ Y ++ X) := by
  -- rotate the inner word `XbY` of `a`
  have h1 := stepC a X (b :: Y) (Z ++ bar b :: T) (by letters) (by letters) (by letters)
  -- rotate the inner word `YXa⁻¹Z` of `b`
  have h2 := stepC b (Y ++ X) (bar a :: Z) (T ++ [a]) (by letters) (by letters) (by letters)
  -- rotate the outer word `ZYXb⁻¹T` of `a`
  have h3 := stepC' a [b] (Z ++ Y ++ X) (bar b :: T) (by letters) (by letters) (by letters)
  refine (Sim.of_eq (by words)).trans (h1.trans ?_)
  refine ((Sim.of_eq (by words)).trans (Sim.rot [a] (b :: Y ++ X ++ bar a :: Z ++ bar b :: T))).trans ?_
  refine (Sim.of_eq (by words)).trans (h2.trans ?_)
  refine ((Sim.of_eq (by words)).trans (Sim.rot (b :: bar a :: Z ++ Y ++ X ++ bar b :: T) [a])).trans ?_
  exact (Sim.of_eq (by words)).trans (h3.trans (Sim.of_eq (by words)))

/-- Step 5: `ccaba⁻¹b⁻¹X ∼ b⁻¹b⁻¹aaccX⁻¹`, by four applications of Step 2, the first one backwards. -/
lemma stepE (a b c : α × Bool) (X : Word α) (ab : a.1 ≠ b.1) (ac : a.1 ≠ c.1) (bc : b.1 ≠ c.1)
    (aX : a.1 ∉ names X) (bX : b.1 ∉ names X) (cX : c.1 ∉ names X) :
    Sim ([c, c, a, b, bar a, bar b] ++ X) ([bar b, bar b, a, a, c, c] ++ invRev X) := by
  -- `cb⁻¹a⁻¹ca⁻¹b⁻¹X ∼ cc(ab)(a⁻¹b⁻¹X)`
  have h1 := stepB c [bar b, bar a] (bar a :: bar b :: X) (by letters) (by letters)
  -- `b⁻¹(a⁻¹ca⁻¹)b⁻¹(Xc) ∼ b⁻¹b⁻¹(ac⁻¹a)(Xc)`
  have h2 := stepB (bar b) [bar a, c, bar a] (X ++ [c]) (by letters) (by letters)
  -- `a(c⁻¹)a(Xcb⁻¹b⁻¹) ∼ aacXcb⁻¹b⁻¹`
  have h3 := stepB a [bar c] (X ++ [c, bar b, bar b]) (by letters) (by letters)
  -- `c(X)c(b⁻¹b⁻¹aa) ∼ ccX⁻¹b⁻¹b⁻¹aa`
  have h4 := stepB c X [bar b, bar b, a, a] (by letters) (by letters)
  refine (Sim.of_eq (by words)).trans (h1.symm.trans ?_)
  refine ((Sim.of_eq (by words)).trans (Sim.rot [c] (bar b :: bar a :: c :: bar a :: bar b :: X))).trans ?_
  refine (Sim.of_eq (by words)).trans (h2.trans ?_)
  refine ((Sim.of_eq (by words)).trans (Sim.rot [bar b, bar b] (a :: bar c :: a :: X ++ [c]))).trans ?_
  refine (Sim.of_eq (by words)).trans (h3.trans ?_)
  refine ((Sim.of_eq (by words)).trans (Sim.rot [a, a] (c :: X ++ [c, bar b, bar b]))).trans ?_
  refine (Sim.of_eq (by words)).trans (h4.trans ?_)
  refine ((Sim.of_eq (by words)).trans (Sim.rot ([c, c] ++ invRev X) [bar b, bar b, a, a])).trans ?_
  exact Sim.of_eq (by words)

end Arche.Lessons.SurfaceWords.Moves

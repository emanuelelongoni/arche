import Arche.Developments.Treatises.Bells3

namespace Arche.Lessons.Astra.TreatisesNew.Peal

open Arche.Developments.Treatises.Bells2 Arche.Developments.Treatises.Bells3 Call

private theorem commonRows (L T : List Call) (g : Row) :
    rung (L ++ single :: T) g = rung (L ++ [bob]) g ++ rung T (finish (L ++ [single]) g) := by
  have app (A B : List Call) (r : Row) :
      rung (A ++ B) r = rung A r ++ rung B (finish A r) := by
    rw [rung, List.flatMap_append, dropLast_scanl_append]
    rfl
  have same (r : Row) : rung [single] r = rung [bob] r := by
    have endChange (l : List Row) (x : Row) :
        ((l ++ [x]).scanl (· * ·) r).dropLast = (l.scanl (· * ·) r).dropLast ++ [l.foldl (· * ·) r] := by
      rw [dropLast_scanl_append]
      rfl
    change (((lead bob).take 13 ++ [change123]).scanl (· * ·) r).dropLast =
      (((lead bob).take 13 ++ [change1]).scanl (· * ·) r).dropLast
    rw [endChange, endChange]
  rw [show L ++ single :: T = (L ++ [single]) ++ T by simp, app, app L [single], same, app L [bob]]

private theorem complement (A B C : List Row)
    (h : (A ++ B).Nodup) (all : ∀ x, x ∈ A ++ B) (k : (A ++ C).Nodup)
    (la : A.length = 4998) (lc : C.length = 42) :
    ∀ x, x ∈ (A ++ B).drop 4998 ↔ x ∈ C := by
  have univ : (A ++ C).toFinset = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, List.toFinset_card_of_nodup k, List.length_append,
      la, lc, Fintype.card_perm]
    rfl
  rw [← la, List.drop_left]
  intro x
  constructor
  · intro hx
    have mem : x ∈ A ++ C := List.mem_toFinset.mp (univ ▸ Finset.mem_univ x)
    exact (List.mem_append.mp mem).resolve_left (fun ha => List.disjoint_of_nodup_append h ha hx)
  · intro hx
    exact (List.mem_append.mp (all x)).resolve_left (fun ha => List.disjoint_of_nodup_append k ha hx)

theorem lastRows : ∀ x, x ∈ (rung peal 1).drop 4998 ↔
    x ∈ rung [bob, bob, bob] (finish way 1) := by
  obtain ⟨_, _, _, _, k, la, lc⟩ := two_circles
  obtain ⟨_, h, all, _⟩ := holt
  have split : peal = peal.take 356 ++ single :: [bob, bob, single] := by decide +kernel
  have e : rung peal 1 = rung largeCircle 1 ++
      rung [bob, bob, single] (finish (peal.take 356 ++ [single]) 1) :=
    (congrArg (fun l => rung l 1) split).trans (commonRows _ _ _)
  rw [e] at h all ⊢
  exact complement _ _ _ h all k la lc

end Arche.Lessons.Astra.TreatisesNew.Peal

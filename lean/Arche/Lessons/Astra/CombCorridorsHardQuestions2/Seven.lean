import Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions2.Seven

open Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Patch
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Rooms
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Cut
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors
     Arche.Lessons.Astra.CombCorridorsHardQuestions1.Slice

/-! The three crossings in the small piece. Exclude the two endpoints
before enumerating the orders of the five remaining vertices. -/

abbrev W := Fin 6 ⊕ Unit
abbrev seven := wrap point
local instance : DecidableRel seven.net.Adj := plugDec shell point shellDec pointDec

private def middle (p q : Port) : List W :=
  let ab : List W := [.inl 3, .inl 2, .inl 5, k _, .inl 4]
  let ac : List W := [.inl 1, .inl 4, .inl 5, k _, .inl 3]
  let bc : List W := [.inl 0, .inl 3, k _, .inl 4, .inl 5]
  if p = 0 then (if q = 1 then ab else ac)
  else if p = 1 then (if q = 0 then ab.reverse else bc)
  else (if q = 0 then ac.reverse else bc.reverse)

private def word (p q : Port) (M : List W) := seven.pin p :: (M ++ [seven.pin q])

private theorem valid : ∀ p q : Port, p ≠ q →
    let L := word p q (middle p q)
    L.Nodup ∧ (∀ x, x ∈ L) ∧ L.IsChain seven.net.Adj := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem only : ∀ p q : Port, p ≠ q →
    ∀ M ∈ (middle p q).permutations', (word p q M).IsChain seven.net.Adj → M = middle p q := by
  decide +kernel

theorem crossing (p q : Port) (hpq : p ≠ q) :
    ∃! L, Crossing seven p q L := by
  obtain ⟨nd, all, path⟩ := valid p q hpq
  refine ⟨word p q (middle p q), ⟨⟨⟨nd, all, path⟩, rfl⟩, ?_⟩, ?_⟩
  · exact List.getLast?_concat (l := seven.pin p :: middle p q)
  rintro L ⟨⟨tour, start⟩, stop⟩
  obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.mp start
  have ne : T ≠ [] := by
    rintro rfl
    have := tour.all (k _)
    simp [k, seven, wrap] at this
  rw [List.getLast?_cons_of_ne_nil ne] at stop
  obtain ⟨M, rfl⟩ := List.getLast?_eq_some_iff.mp stop
  have perm := (List.perm_ext_iff_of_nodup tour.simple nd).mpr
    (fun x => iff_of_true (tour.all x) (all x))
  have hM : M.Perm (middle p q) :=
    (List.perm_append_right_iff [seven.pin q]).mp perm.cons_inv
  exact congrArg (word p q) (only p q hpq M (List.mem_permutations'.mpr hM) tour.path)

variable {I : Type} {K : Block I} {p q : Port}

/-- The outer side has the same neighbours as in the seven-vertex picture,
with the single possible edge into the piece projected to the vertex k. -/
private lemma outer_degree (K : Block I) (x : Fin 6) :
    ((wrap K).net.neighborSet (.inl x)).ncard =
      (seven.net.neighborSet (.inl x)).ncard := by
  apply Set.ncard_congr (fun y _ => proj y)
  · rintro (z|i) h
    · exact h
    · obtain ⟨p,hp,_⟩ := h
      exact ⟨p,hp,rfl⟩
  · intro a b ha hb eq
    exact Degrees.unique_adj (H := shell) (K := K) (x := x) ha hb eq
  · rintro (z|i) h
    · exact ⟨.inl z,h,rfl⟩
    · obtain ⟨p,hp,_⟩ := h
      exact ⟨.inr (K.pin p),⟨p,hp,rfl⟩,rfl⟩

private lemma seven_degree (x : Fin 6) :
    (seven.net.neighborSet (.inl x)).ncard = if x.val < 3 then 2 else 3 := by
  have eq : seven.net.neighborSet (.inl x) =
      ↑(Finset.univ.filter (fun y => seven.net.Adj (.inl x) y)) := by ext; simp
  rw [eq, Set.ncard_coe_finset]
  clear eq
  revert x
  decide +kernel

open scoped Classical in
theorem shape [Finite I] (e : Exact K) :
    Function.Injective (wrap K).pin ∧
    ∀ x, ((wrap K).net.neighborSet x).ncard =
      if x ∈ Set.range (wrap K).pin then 2 else 3 := by
  refine ⟨fun _ _ h => front_inj (Sum.inl.inj h), ?_⟩
  rintro (x|i)
  · have hx : Sum.inl x ∈ Set.range (wrap K).pin ↔ x.val < 3 := by
      constructor
      · rintro ⟨p,h⟩
        rw [← show front p = x from Sum.inl.inj h]
        exact p.isLt
      · exact fun h => ⟨⟨x.val,h⟩,rfl⟩
    rw [outer_degree, seven_degree]
    simp only [hx]
  · have hi : Sum.inr i ∉ Set.range (wrap K).pin := by simp [wrap]
    rw [ite_eq_right hi]
    exact Degrees.deg_in e shell i

/-- Both ends are outside, so every crossing visits the inner block in one run. -/
private lemma split_crossing {L : List (Fin 6 ⊕ I)} (h : Crossing (wrap K) p q L) :
    ∃ (A C : List (Fin 6)) (B : List I) (i j : Port),
      A.head? = some (front p) ∧ C.getLast? = some (front q) ∧
      Frame shell A C i j ∧ Crossing K i j B ∧ L = patch A B C := by
  obtain ⟨⟨t, start⟩, stop⟩ := h
  obtain ⟨A, B, C, rfl, na, _, nc⟩ := one_visit (H := shell) (K := K)
    (x := front p) (y := front q) t start stop
  obtain ⟨i, j, f, b⟩ := parse (H := shell) (K := K) (A := A) (B := B) (C := C) t na nc
  obtain ⟨x, hx⟩ := some_head na
  obtain ⟨y, hy⟩ := some_last nc
  obtain ⟨s, z⟩ := extreme (B := B) hx hy
  have ex : x = front p := Sum.inl.inj (Option.some.inj (s.symm.trans start))
  have ey : y = front q := Sum.inl.inj (Option.some.inj (z.symm.trans stop))
  exact ⟨A, C, B, i, j, ex ▸ hx, ey ▸ hy, f, b, rfl⟩

private lemma join_crossing {A C : List (Fin 6)} {B : List I} {i j : Port}
    (a : A.head? = some (front p)) (c : C.getLast? = some (front q))
    (f : Frame shell A C i j) (b : Crossing K i j B) :
    Crossing (wrap K) p q (patch A B C) :=
  ⟨⟨fill f b, (extreme a c).1⟩, (extreme a c).2⟩

/-- Step 2. Contract to the seven-vertex crossing and fill its unique frame. -/
theorem exact_wrap [Finite I] (e : Exact K) : Exact (wrap K) := by
  refine ⟨.inr ⟨(shape e).1, fun x => ((shape e).2 x).trans ?_⟩, ?_⟩
  · by_cases h : x ∈ Set.range (wrap K).pin <;> simp [h]
  intro p q hpq
  obtain ⟨L, hL, onlyL⟩ := crossing p q hpq
  obtain ⟨A, C, B, i, j, a, c, f, b, rfl⟩ := split_crossing hL
  obtain rfl := unit_only B (last_ne b.2) b.1.1.simple
  have cross := e.valid i j f.diff
  refine ⟨_, join_crossing a c f cross, fun T hT => ?_⟩
  obtain ⟨M, N, U, x, y, m, n, g, w, rfl⟩ := split_crossing hT
  have eq := onlyL _ (join_crossing m n g (point_cross x y))
  have hr : Replaces shell K (small M N) (patch M U N) := ⟨_,_,_,_,_,g,w,rfl,rfl⟩
  rw [show small M N = small A C from eq] at hr
  exact match_one e hr ⟨_,_,_,_,_,f,cross,rfl,rfl⟩

end Arche.Lessons.Astra.CombCorridorsHardQuestions2.Seven

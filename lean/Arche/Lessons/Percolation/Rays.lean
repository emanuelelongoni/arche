import Mathlib
import Arche.Lessons.Ramsey.Konig
import Arche.Lessons.Percolation.Strands

/-! Auxiliary for `NoInfinite`: an infinite connected part contains an infinite path without repeated
vertices, and such a path has even degrees except for its first vertex. -/

noncomputable section
open Set
open scoped Classical
namespace Arche.Lessons.Percolation.Rays
open Arche.Lessons.Percolation.Grid Arche.Lessons.Percolation.Strands

/-- In an infinite connected part with finite degrees an infinite path without repeated vertices
starts at each vertex: by König's lemma there is one along which the distance grows. -/
lemma exists_ray {V : Type*} {H : SimpleGraph V} {v : V} (fin : ∀ u, {w | H.Adj u w}.Finite)
    (inf : {w | H.Reachable v w}.Infinite) :
    ∃ f : ℕ → V, f 0 = v ∧ Function.Injective f ∧ ∀ k, H.Adj (f k) (f (k + 1)) := by
  let C := {w // H.Reachable v w}
  have : Infinite C := inf.to_subtype
  let E : C → C → Prop := fun x y => H.Adj x.1 y.1 ∧ H.dist v y.1 = H.dist v x.1 + 1
  let root : C := ⟨v, .refl v⟩
  have reach : ∀ n, ∀ w : C, H.dist v w.1 = n → Relation.ReflTransGen E root w := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have : w = root := Subtype.ext ((w.2.dist_eq_zero_iff).mp hw).symm
      rw [this]
    | succ n ih =>
      rintro ⟨w, hw⟩ hn
      obtain ⟨p, hp⟩ := hw.symm.exists_walk_length_eq_dist
      rw [SimpleGraph.dist_comm, hn] at hp
      cases p with
      | nil => simp at hp
      | @cons _ x _ a q =>
        have hq : q.length = n := by simpa using hp
        have rx : H.Reachable v x := ⟨q.reverse⟩
        have d1 : H.dist v x ≤ n := by
          have := SimpleGraph.dist_le q.reverse
          rwa [SimpleGraph.Walk.length_reverse, hq] at this
        have d2 : H.dist v w ≤ H.dist v x + 1 := by
          obtain ⟨r, hr⟩ := rx.exists_walk_length_eq_dist
          have := SimpleGraph.dist_le (r.concat a.symm)
          rwa [SimpleGraph.Walk.length_concat, hr] at this
        have hn : H.dist v w = n + 1 := hn
        have e : H.dist v x = n := by omega
        exact (ih ⟨x, rx⟩ e).tail ⟨a.symm, by rw [hn, e]⟩
  obtain ⟨p, p0, hp⟩ := Ramsey.Konig.path E root (fun w => reach _ w rfl)
    fun u => ((fin u.1).preimage Subtype.val_injective.injOn).subset fun w hw => hw.1
  have d : ∀ k, H.dist v (p k).1 = k := by
    intro k
    induction k with
    | zero => rw [p0]; exact SimpleGraph.dist_self
    | succ k ih => rw [(hp k).2, ih]
  refine ⟨fun k => (p k).1, congrArg Subtype.val p0, fun i j h => ?_, fun k => (hp k).1⟩
  have h : (p i).1 = (p j).1 := h
  rw [← d i, ← d j, h]

/-- `1` for the edges of the path `f`, and `0` for the others. -/
def rayUses (f : ℕ → Pt) (m : Name) : ZMod 2 := if ∃ k, (edge m).1 = s(f k, f (k + 1)) then 1 else 0

lemma degree_congr {q r : Name → ZMod 2} {c : Pt} (h : ∀ m, c ∈ (edge m).1 → q m = r m) :
    degree q c = degree r c := by
  have h : ∀ m ∈ Grid.star c, q m = r m := fun m hm => h m (mem_star.mp hm)
  simp only [degree]
  rw [h _ (by simp [Grid.star]), h _ (by simp [Grid.star]),
    h _ (by simp [Grid.star]), h _ (by simp [Grid.star])]

/-- An infinite path without repeated vertices has even degrees except for its first vertex. -/
lemma degree_ray {f : ℕ → Pt} (inj : Function.Injective f) (adj : ∀ k, dual.Adj (f k) (f (k + 1)))
    (c : Pt) : degree (rayUses f) c = at_ (f 0) c := by
  -- the first `N` edges
  let q : ℕ → Name → ZMod 2 := fun N => ∑ k ∈ Finset.range N, single s(f k, f (k + 1))
  have hq : ∀ N, degree (q N) c = at_ (f 0) c + at_ (f N) c := by
    intro N
    induction N with
    | zero => rw [CharTwo.add_self_eq_zero]; simp [q, degree]
    | succ N ih =>
      have : q (N + 1) = q N + single s(f N, f (N + 1)) := Finset.sum_range_succ _ _
      rw [this, degree_add, ih, degree_single (adj N), add_assoc, ← add_assoc (at_ (f N) c),
        CharTwo.add_self_eq_zero, zero_add]
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ≥ N, f k ≠ c := by
    by_cases h : ∃ j, f j = c
    · obtain ⟨j, hj⟩ := h
      exact ⟨j + 1, fun k hk e => by have := inj (e.trans hj.symm); omega⟩
    · exact ⟨0, fun k _ e => h ⟨k, e⟩⟩
  have e : degree (rayUses f) c = degree (q N) c := by
    refine degree_congr fun m hm => ?_
    have qm : q N m = ∑ k ∈ Finset.range N, if (edge m).1 = s(f k, f (k + 1)) then 1 else 0 := by
      simp only [q, Finset.sum_apply]; rfl
    rw [qm]
    by_cases h : ∃ k, (edge m).1 = s(f k, f (k + 1))
    · rw [rayUses, ite_eq_left h]
      obtain ⟨k, hk⟩ := h
      have kN : k < N := by
        by_contra l
        rw [hk] at hm
        rcases Sym2.mem_iff.mp hm with x | x
        exacts [hN k (by omega) x.symm, hN (k + 1) (by omega) x.symm]
      rw [Finset.sum_eq_single k]
      · rw [ite_eq_left hk]
      · intro j _ ne
        refine ite_eq_right fun hj => ne ?_
        rcases Sym2.eq_iff.mp (hj.symm.trans hk) with ⟨x, -⟩ | ⟨x, y⟩
        · exact inj x
        · have := inj x; have := inj y; omega
      · exact fun n => absurd (Finset.mem_range.mpr kN) n
    · rw [rayUses, ite_eq_right h]
      exact (Finset.sum_eq_zero fun k _ => ite_eq_right fun x => h ⟨k, x⟩).symm
  have z : at_ (f N) c = 0 := ite_eq_right fun x => hN N le_rfl x.symm
  rw [e, hq, z, add_zero]

end Arche.Lessons.Percolation.Rays

import Mathlib

namespace Arche.Lessons.Astra.LevelsAboveTreatises.BestThreads
open Finset
variable {V : Type*} [Fintype V]
/-- Absent edges have arbitrary labels. Parallel threads can also be
represented by keeping the least length on each pair of knots. -/
structure Net (V : Type*) where
  adj : V → V → Prop
  len : V → V → ℝ
  pos : ∀ x y, adj x y → 0 < len x y
  rev : ∀ x y, adj x y → adj y x
  sym : ∀ x y, len x y = len y x

variable (G : Net V) (s : V)
inductive Way : V → ℝ → Prop
  | start : Way s 0
  | step {x y : V} {d : ℝ} : Way x d → G.adj x y → Way y (d + G.len x y)

def Heights (h : V → ℝ) := ∀ x y, G.adj x y → |h y - h x| ≤ G.len x y

omit [Fintype V] in
lemma bound (h : V → ℝ) (hh : Heights G h) (t : V) (d : ℝ) (p : Way G s t d) :
    h t - h s ≤ d := by
  induction p with
  | start => simp
  | @step x y a p e ih => linarith [(abs_le.mp (hh x y e)).2]

omit [Fintype V] in
lemma nonneg {t : V} {d : ℝ} (p : Way G s t d) : 0 ≤ d := by
  induction p with
  | start => exact le_rfl
  | @step x y a p e ih => exact add_nonneg ih (G.pos x y e).le

/-- Only finitely many distinct costs can occur below a fixed budget.
This justifies speaking of the shortest way, even with arbitrary real lengths. -/
lemma attain (t : V) (connected : ∃ d, Way G s t d) :
    ∃ d, IsLeast {x | Way G s t x} d := by
  classical
  let L : Finset ℝ := insert 1 ((univ.filter fun p : V × V => G.adj p.1 p.2).image
    fun p => G.len p.1 p.2)
  have nonempty : L.Nonempty := ⟨1,mem_insert_self ..⟩
  let m := L.min' nonempty
  have pos : 0 < m := by
    have mem : m ∈ L := min'_mem L nonempty
    rcases mem_insert.mp mem with e|h
    · exact e.symm ▸ zero_lt_one
    obtain ⟨p,hp,e⟩ := mem_image.mp h
    rw [← e]
    exact G.pos _ _ (mem_filter.mp hp).2
  have low (x y : V) (e : G.adj x y) : m ≤ G.len x y :=
    min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩))
  let C (n : ℕ) (u : V) := {d | Way G s u d ∧ d ≤ n * m}
  have fin (n : ℕ) (u : V) : (C n u).Finite := by
    induction n generalizing u with
    | zero =>
      apply (Set.finite_singleton (0:ℝ)).subset
      rintro d ⟨hd,h⟩
      exact le_antisymm (by simpa using h) (nonneg G s hd)
    | succ n ih =>
      have f : (⋃ v, (fun a => a + G.len v u) '' C n v).Finite :=
        Set.finite_iUnion fun v => (ih v).image _
      apply (f.insert 0).subset
      rintro d ⟨hd,h⟩
      cases hd with
      | start => exact Set.mem_insert _ _
      | @step x y a p e =>
        apply Set.mem_insert_of_mem
        refine Set.mem_iUnion.mpr ⟨x,a,⟨p,?_⟩,rfl⟩
        push_cast at h
        linarith [low _ _ e]
  obtain ⟨a,p⟩ := connected
  obtain ⟨n,hn⟩ := exists_nat_gt (a/m)
  have ha := ((div_lt_iff₀ pos).mp hn).le
  obtain ⟨b,hb,hmin⟩ := Set.exists_min_image (C n t) id (fin n t) ⟨a,p,ha⟩
  refine ⟨b,hb.1,?_⟩
  intro c hc
  by_cases h : c ≤ n*m
  · exact hmin c ⟨hc,h⟩
  exact hb.2.trans (le_of_not_ge h)

theorem certificate (connected : ∀ t, ∃ d, Way G s t d) :
    ∃ depth : V → ℝ, (∀ t, IsLeast {d | Way G s t d} (depth t)) ∧ depth s = 0 ∧
      Heights G depth ∧
      ∀ t, IsGreatest ((fun h => h t - h s) '' {h | Heights G h}) (depth t) := by
  choose h min using fun t => attain G s t (connected t)
  have zero : h s = 0 := le_antisymm ((min s).2 Way.start) (nonneg G s (min s).1)
  have hh : Heights G h := by
    intro x y e
    have a := (min y).2 (Way.step (min x).1 e)
    have b := (min x).2 (Way.step (min y).1 (G.rev _ _ e))
    rw [G.sym y x] at b
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨h,min,zero,hh,fun t => ⟨⟨h,hh,by simp [zero]⟩,?_⟩⟩
  rintro _ ⟨p,hp,rfl⟩
  exact bound G s p hp t _ (min t).1

end Arche.Lessons.Astra.LevelsAboveTreatises.BestThreads

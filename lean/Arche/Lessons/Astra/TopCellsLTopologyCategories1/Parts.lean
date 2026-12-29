import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Fans
import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Cuts

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Parts

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Cones Fans Compress

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

variable (T : Chart (n+1)) (j : Fin (n+3)) (f : Fin (n+3) → Disk x (n+2))

def part (s : Finset (Fin (n+3))) :=
  fan j (fun i => if i ∈ s then f i else emptyDisk x _)

lemma piece {s : Finset (Fin (n+3))} {i} (m : i ≠ j) (z) :
    (part j f s).1 (tile j i z) = if i ∈ s then (f i).1 z else x := by
  rw [part,fan_tile _ _ m]
  split <;> rfl

lemma none (s : Finset (Fin (n+3))) (w : ∀ i ∈ s, f i = emptyDisk x _) :
    part j f s = emptyDisk x _ := by
  apply fan_null
  intro i _
  split
  · exact w _ ‹_›
  · rfl

lemma sparse (s : Finset (Fin (n+3))) (w : ∀ i, i ≠ j → i ∉ s → f i = emptyDisk x _) :
    part j f s = fan j f := by
  apply fan_same
  intro i m
  split
  · rfl
  · exact (w _ m ‹_›).symm

lemma part_deform (g : Fin (n+3) → Disk x (n+2))
    (h : ∀ i, (f i).1.HomotopicRel (g i).1 (rim (n+2))) (s : Finset (Fin (n+3))) :
    piClass T (part j f s) = piClass T (part j g s) := by
  apply (class_iff T _ _).mpr
  apply fan_deform
  intro i
  split
  · exact h _
  · exact ContinuousMap.HomotopicRel.refl _

def spot (i : Fin (n+3)) : Fin (n+1) → I := T.e.symm (tile j i (centre T))

lemma spot_inj {s : Finset (Fin (n+3))} (skip : j ∉ s) :
    Set.InjOn (spot T j) (s : Set (Fin (n+3))) := by
  intro i mi l ml e
  have a : i ≠ j := by rintro rfl; exact skip mi
  have b : l ≠ j := by rintro rfl; exact skip ml
  have eq := congrArg (up j) (T.e.symm.injective e)
  rw [up_tile _ a,up_tile _ b] at eq
  by_contra v
  obtain ⟨k,w⟩ := Fin.exists_succAbove_eq v
  apply Compress.interior T
  refine ⟨k,?_⟩
  rw [← at_left l (centre T) k,w,← eq,at_miss]

/-- Arrange that a cut separates the actual supports, by shrinking
each map in its own copy of the simplex. -/
theorem arrange (m : Fin (n+1)) (a : I) :
    ∃ g : Fin (n+3) → Disk x (n+2),
      (∀ i, (f i).1.HomotopicRel (g i).1 (rim (n+2))) ∧
      ∀ i y, (g i).1 y ≠ x →
        (spot T j i m < a → T.e.symm (tile j i y) m < a) ∧
        (a < spot T j i m → a < T.e.symm (tile j i y) m) := by
  let U (i : Fin (n+3)) : Set (Δ (n+2)) :=
    {y | (spot T j i m < a → T.e.symm (tile j i y) m < a) ∧
         (a < spot T j i m → a < T.e.symm (tile j i y) m)}
  have op (i) : IsOpen (U i) := by
    have c := (continuous_apply m).comp (T.e.symm.continuous.comp (tile j i).continuous)
    rcases lt_trichotomy (spot T j i m) a with l | l | l
    · simpa [U,l,not_lt.mpr l.le,Function.comp_def] using isOpen_lt c (continuous_const (y := a))
    · simp [U,l]
    · simpa [U,l,not_lt.mpr l.le,Function.comp_def] using isOpen_lt (continuous_const (y := a)) c
  choose g h v using fun i => shrink T (f i) (U i) (op i)
    (show centre T ∈ U i from ⟨id,id⟩)
  exact ⟨g,h,v⟩

/-- A nontrivial collection of pieces splits into two smaller ones.
The identity is in the actual group, before taking the abelianization. -/
theorem split_all (s : Finset (Fin (n+3))) (w : j ∉ s) (h : 1 < s.card) :
    ∃ U L : Finset (Fin (n+3)), U.Nonempty ∧ L.Nonempty ∧ Disjoint U L ∧ U ∪ L = s ∧
      ∀ f : Fin (n+3) → Disk x (n+2),
      piClass T (part j f s) = piClass T (part j f U) * piClass T (part j f L) := by
  obtain ⟨m,a,sep,⟨b,hb,lo⟩,⟨c,hc,hi⟩⟩ := Cuts.plane (spot T j) s h (spot_inj T j w)
  let U := s.filter (fun i => a < spot T j i m)
  let L := s.filter (fun i => spot T j i m < a)
  have ul : U ∪ L = s := by
    ext i
    simp only [U,L,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun p => p.elim And.left And.left,fun k =>
      (lt_or_gt_of_ne (sep i k)).elim (fun l => .inr ⟨k,l⟩) (fun l => .inl ⟨k,l⟩)⟩
  have dj : Disjoint U L := Finset.disjoint_left.mpr fun _ u l =>
    (Finset.mem_filter.mp u).2.not_gt (Finset.mem_filter.mp l).2
  refine ⟨U,L,⟨c,Finset.mem_filter.mpr ⟨hc,hi⟩⟩,⟨b,Finset.mem_filter.mpr ⟨hb,lo⟩⟩,
    dj,ul,fun f => ?_⟩
  obtain ⟨g,e,v⟩ := arrange T j f m a
  rw [part_deform T j f g e s,part_deform T j f g e U,part_deform T j f g e L]
  apply Cuts.slabs _ _ _ m a
  · intro t ht
    obtain ⟨i,u,y,r⟩ := tcover j (T.e t)
    have p : T.e.symm (tile j i y) m ≤ a := by rw [r,T.e.symm_apply_apply]; exact ht
    change (part j g s).1 (T.e t) = (part j g L).1 (T.e t) ∧ (part j g U).1 (T.e t) = x
    rw [← r,piece _ _ u,piece _ _ u,piece _ _ u]
    by_cases q : (g i).1 y = x
    · simp [q]
    by_cases z : i ∈ s
    · have lt := lt_of_le_of_ne (not_lt.mp (fun o => p.not_gt ((v i y q).2 o))) (sep _ z)
      simp [L,U,z,lt,not_lt.mpr lt.le]
    · simp [L,U,z]
  · intro t ht
    obtain ⟨i,u,y,r⟩ := tcover j (T.e t)
    have p : a ≤ T.e.symm (tile j i y) m := by rw [r,T.e.symm_apply_apply]; exact ht
    change (part j g s).1 (T.e t) = (part j g U).1 (T.e t) ∧ (part j g L).1 (T.e t) = x
    rw [← r,piece _ _ u,piece _ _ u,piece _ _ u]
    by_cases q : (g i).1 y = x
    · simp [q]
    by_cases z : i ∈ s
    · have lt := lt_of_le_of_ne (not_lt.mp (fun o => p.not_gt ((v i y q).1 o))) (sep _ z).symm
      simp [L,U,z,lt,not_lt.mpr lt.le]
    · simp [L,U,z]

theorem split (s : Finset (Fin (n+3))) (w : j ∉ s) (h : 1 < s.card) :
    ∃ U L : Finset (Fin (n+3)), U.Nonempty ∧ L.Nonempty ∧ Disjoint U L ∧ U ∪ L = s ∧
      piClass T (part j f s) = piClass T (part j f U) * piClass T (part j f L) := by
  obtain ⟨U,L,a,b,c,d,e⟩ := split_all (x := x) T j s w h
  exact ⟨U,L,a,b,c,d,e f⟩

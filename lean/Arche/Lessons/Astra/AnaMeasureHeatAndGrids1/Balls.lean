import Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Shared
import Arche.Lessons.Contractions.ArzelaAscoli

/-! Nested Borel partitions, retaining a prescribed first ball at every level. -/

namespace Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Balls

open Set Metric Shared
open scoped Classical
noncomputable section

variable {X : Type*}

/-- Intersect all old and new pieces, keeping only nonempty intersections. -/
private def cut (S T : Finset (Set X)) : Finset (Set X) :=
  ((S ×ˢ T).image fun p => p.1 ∩ p.2).filter Set.Nonempty

private theorem mem_cut {S T : Finset (Set X)} {C : Set X} :
    C ∈ cut S T ↔ C.Nonempty ∧ ∃ A ∈ S, ∃ B ∈ T, A ∩ B = C := by
  rw [cut, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨A, B⟩, h, rfl⟩, hne⟩
    exact ⟨hne, A, (Finset.mem_product.mp h).1, B, (Finset.mem_product.mp h).2, rfl⟩
  · rintro ⟨hne, A, hA, B, hB, rfl⟩
    exact ⟨⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, rfl⟩, hne⟩

private theorem split_cut [MeasurableSpace X] {S T : Finset (Set X)}
    (hs : Split S univ id) (ht : Split T univ id) : Split (cut S T) univ id := by
  refine ⟨?_, fun _ _ => subset_univ _, ?_, ?_⟩
  · intro C hC
    obtain ⟨_, A, hA, B, hB, rfl⟩ := mem_cut.mp hC
    exact (hs.meas A hA).inter (ht.meas B hB)
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := hs.cover x hx
    obtain ⟨B, hB, hxB⟩ := ht.cover x hx
    refine ⟨A ∩ B, mem_cut.mpr ⟨⟨x, hxA, hxB⟩, A, hA, B, hB, rfl⟩, hxA, hxB⟩
  · intro C hC D hD x hx hy
    obtain ⟨_, A, hA, B, hB, rfl⟩ := mem_cut.mp hC
    obtain ⟨_, E, hE, F, hF, rfl⟩ := mem_cut.mp hD
    rw [hs.unique A hA E hE x hx.1 hy.1, ht.unique B hB F hF x hx.2 hy.2]

private theorem split_univ [MeasurableSpace X] :
    Split ({univ} : Finset (Set X)) univ id := by
  refine ⟨?_, fun _ _ => subset_univ _, fun x hx => ⟨univ, by simp, hx⟩, ?_⟩
  · intro A hA
    rw [Finset.mem_singleton.mp hA]
    exact MeasurableSet.univ
  · intro A hA B hB _ _ _
    exact (Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hB).symm

/-- Prepend c to the finite net. The piece at index i is the i-th ball
minus the union of all earlier balls, so the first ball is unchanged.
Empty pieces here will be discarded by cut. -/
private theorem pieces [MetricSpace X] [MeasurableSpace X] [CompactSpace X]
    [BorelSpace X] (c : X) (d : ℝ) (hd : 0 < d) :
    ∃ S : Finset (Set X), Split S univ id ∧ ball c (d / 2) ∈ S ∧
      ∀ A ∈ S, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d := by
  obtain ⟨E, hE⟩ := Arche.Lessons.Contractions.ArzelaAscoli.nets
    (K := X) (d / 2) (by positivity)
  let a : Fin (E.card + 1) → X := Fin.cons c (fun i => (E.equivFin.symm i).val)
  let B (i) := ball (a i) (d / 2)
  have covers (x : X) : x ∈ ⋃ i, B i := by
    obtain ⟨p, hp, hx⟩ := hE x
    refine mem_iUnion.mpr ⟨(E.equivFin ⟨p, hp⟩).succ, ?_⟩
    simpa [B, a, mem_ball] using hx
  have meas (i) : MeasurableSet (B i) := isOpen_ball.measurableSet
  refine ⟨Finset.univ.image (disjointed B), ?_, ?_, ?_⟩
  · refine ⟨?_, fun _ _ => subset_univ _, ?_, ?_⟩
    · intro A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact disjointedRec (f := B) (p := MeasurableSet)
        (fun _ j ht => ht.diff (meas j)) (meas i)
    · intro x _
      have hx := covers x
      rw [← iUnion_disjointed] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨disjointed B i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩
    · intro A hA D hD x hx hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hD
      by_cases h : i = j
      · rw [h]
      · exact (Set.disjoint_left.mp (disjoint_disjointed B h) hx hy).elim
  · refine Finset.mem_image.mpr ⟨⊥, Finset.mem_univ _, ?_⟩
    rw [disjointed_bot]
    rfl
  · intro A hA x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    have h₁ := mem_ball.mp (disjointed_subset B i hx)
    have h₂ := mem_ball.mp (disjointed_subset B i hy)
    exact (dist_triangle_right x y (a i)).trans (by linarith)

/-- Step 1, with the option to prescribe nested first balls. Level n uses
radius 1/(2(n+1)). The recursion starts one level earlier with the whole space. -/
theorem first {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompactSpace X]
    [Nonempty X] [BorelSpace X] (c : ℕ → X)
    (nest : ∀ n : ℕ, Metric.ball (c (n+1)) (mesh (n+1) / 2) ⊆ Metric.ball (c n) (mesh n / 2)) :
    ∃ P : Grid X, ∀ n, Metric.ball (c n) (mesh n / 2) ∈ P.cells n := by
  have pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
  choose S hs hball hdiam using fun n => pieces (c n) (mesh n) (pos n)
  let level : ℕ → Finset (Set X) :=
    Nat.rec ({univ} : Finset (Set X)) (fun n old => cut old (S n))
  have mem_level (n : ℕ) {A : Set X} : A ∈ level (n+1) ↔
      A.Nonempty ∧ ∃ B ∈ level n, ∃ C ∈ S n, B ∩ C = A := mem_cut
  have split (n) : Split (level n) univ id := by
    induction n with
    | zero => exact split_univ
    | succ n ih => exact split_cut ih (hs n)
  have live (n) (A) (hA : A ∈ level (n+1)) : A.Nonempty := (mem_level n |>.mp hA).1
  have small (n) (A) (hA : A ∈ level (n+1)) (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
      dist x y ≤ mesh n := by
    obtain ⟨_, _, _, B, hB, rfl⟩ := (mem_level n).mp hA
    exact hdiam n B hB x hx.2 y hy.2
  have refines (n) (A) (hA : A ∈ level (n+1+1)) : ∃ B ∈ level (n+1), A ⊆ B := by
    obtain ⟨_, B, hB, _, _, rfl⟩ := (mem_level (n+1)).mp hA
    exact ⟨B, hB, inter_subset_left⟩
  refine ⟨⟨fun n => level (n+1), fun n => split (n+1), live, small, refines⟩, ?_⟩
  intro n
  change ball (c n) (mesh n / 2) ∈ level (n+1)
  have center (j) : (ball (c j) (mesh j / 2)).Nonempty :=
    ⟨c j, mem_ball_self (half_pos (pos j))⟩
  induction n with
  | zero =>
    exact (mem_level 0).mpr
      ⟨center 0, univ, Finset.mem_singleton_self _, _, hball 0, univ_inter _⟩
  | succ n ih =>
    exact (mem_level (n+1)).mpr
      ⟨center _, _, ih, _, hball _, inter_eq_self_of_subset_right (nest n)⟩

end

end Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Balls

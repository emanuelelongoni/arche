import Arche.Lessons.Next.N12Walks.ClosedStreets
import Arche.Lessons.FiniteChance.Polya

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills1.WalkEnergy

noncomputable section

open Arche.Lessons.Next.N12Walks
open GraphWalk
open Arche.Lessons.FiniteChance

def SmallEnergy {V : Type*} (G : SimpleGraph V) [LF G] (a : V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : V → ℝ, f a = 1 ∧ f.support.Finite ∧ Escape.energy G f < ε

theorem certain_iff_small_energy {V : Type*} [Infinite V] {G : SimpleGraph V} [LF G]
    (conn : G.Connected) {a : V} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → V} (walk : IsWalk G a P X) :
    P.real (returns X a) = 1 ↔ SmallEnergy G a := by
  let d : ℝ := deg G a * (1 - P.real (returns X a))
  have hd : IsGLB {E | ∃ f : V → ℝ, f a = 1 ∧ f.support.Finite ∧
      Escape.energy G f = E} d := FewerStreets.infimum conn walk
  constructor
  · intro h ε hε
    have d0 : d = 0 := by simp [d, h]
    by_contra! contra
    have lb : ε ∈ lowerBounds {E | ∃ f : V → ℝ, f a = 1 ∧ f.support.Finite ∧
        Escape.energy G f = E} := by
      rintro E ⟨f, ha, hf, rfl⟩
      exact contra f ha hf
    have := hd.2 lb
    linarith
  · intro h
    have := walk.prob
    have p : P.real (returns X a) ≤ 1 := measureReal_le_one
    by_contra hne
    have hpos : 0 < d := mul_pos (by exact_mod_cast deg_pos conn a)
      (sub_pos.mpr (lt_of_le_of_ne p hne))
    obtain ⟨f, h1, hf, hlt⟩ := h d hpos
    exact (not_lt_of_ge (hd.1 ⟨f, h1, hf, rfl⟩)) hlt

theorem square_grid (a : ℤ × ℤ) : SmallEnergy ClosedStreets.grid a := by
  obtain ⟨conn, _, count⟩ := ClosedStreets.grid_count a
  obtain ⟨_, _, walk⟩ := exists_walk ClosedStreets.grid (deg_pos conn) a
  apply (certain_iff_small_energy conn walk).mp
  apply ClosedStreets.certain conn walk
  exact ClosedStreets.linear_diverges (m := 8) (fun n hn => by rw [count n hn]; omega)
    (Layers.c_pos conn a)

private theorem reverse_step (d : Polya.Dir) :
    Polya.step (d.1, !d.2) = -Polya.step d := by
  funext i
  rcases d with ⟨j, b⟩
  cases b <;> by_cases hi : i = j <;> simp [Polya.step, hi]

def cubicGrid : SimpleGraph Polya.Site where
  Adj x y := ∃ i : Polya.Dir, Polya.space x i = y
  symm := ⟨by
    rintro x _ ⟨i, rfl⟩
    refine ⟨(i.1, !i.2), ?_⟩
    simp [Polya.space, reverse_step]⟩
  loopless := ⟨by
    rintro x ⟨i, h⟩
    have he := congrFun h i.1
    rcases i with ⟨j, b⟩
    cases b <;> simp [Polya.space, Polya.step] at he⟩

instance : LF cubicGrid := by
  constructor
  intro x
  change (Set.range (Polya.space x)).Finite
  exact Set.finite_range _

private def adjacent_shift (a : Polya.Site) : cubicGrid →g cubicGrid where
  toFun x := a + x
  map_rel' := by
    rintro x _ ⟨d, rfl⟩
    exact ⟨d, by simp [Polya.space, add_sub_assoc]⟩

private theorem cubic_connected : cubicGrid.Connected := by
  let reached : AddSubgroup Polya.Site :=
    { carrier := {x | cubicGrid.Reachable 0 x}
      zero_mem' := SimpleGraph.Reachable.refl 0
      add_mem' := by
        intro x y hx hy
        have hxy := (show cubicGrid.Reachable 0 y from hy).map (adjacent_shift x)
        exact (show cubicGrid.Reachable 0 x from hx).trans (by simpa [adjacent_shift] using hxy)
      neg_mem' := by
        intro x hx
        have hh := (show cubicGrid.Reachable 0 x from hx).map (adjacent_shift (-x))
        exact (show cubicGrid.Reachable (-x) 0 from by simpa [adjacent_shift] using hh).symm }
  have basis_mem (i : Fin 3) : Polya.step (i, true) ∈ reached := by
    apply SimpleGraph.Adj.reachable
    exact ⟨(i, false), by
      have hh := reverse_step (i, true)
      simpa [Polya.space] using congrArg Neg.neg hh⟩
  have all_reached (x : Polya.Site) : cubicGrid.Reachable 0 x := by
    have eq : (∑ i : Fin 3, x i • Polya.step (i, true)) = x := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Polya.step, ite_true]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    rw [← eq]
    exact reached.sum_mem (fun i _ => reached.zsmul_mem (basis_mem i) (x i))
  exact ⟨fun x y => (all_reached x).symm.trans (all_reached y)⟩

private theorem step_injective : Function.Injective Polya.step := by
  rintro ⟨i, b⟩ ⟨j, c⟩ eq
  have hi := congrFun eq i
  have ij : i = j := by
    by_contra hn
    cases b <;> simp [Polya.step, hn] at hi
  subst j
  cases b <;> cases c <;> simp_all [Polya.step]

private theorem neighbor_average (x : Polya.Site) (f : Polya.Site → ℝ) :
    (∑ y ∈ nb cubicGrid x, f y) / deg cubicGrid x = Polya.avg (fun d => f (Polya.space x d)) := by
  classical
  have inj : Function.Injective (Polya.space x) := fun _ _ h =>
    step_injective (sub_right_inj.mp h)
  have he : nb cubicGrid x = Finset.univ.image (Polya.space x) := by
    ext y
    simp [cubicGrid]
  rw [deg, he, Finset.card_image_of_injective _ inj, Polya.avg, Finset.sum_image inj.injOn]
  rfl

private theorem earlier_hit (n : ℕ) (x : Polya.Site) :
    Polya.avg (fun d => if Polya.space x d = 0 then 1
      else ∑ j ∈ Finset.range n, Polya.hit Polya.space j (Polya.space x d)) =
    ∑ j ∈ Finset.range (n + 1), Polya.hit Polya.space j x := by
  rw [Finset.sum_range_succ']
  simp only [Polya.hit, Polya.u, Polya.avg, ← Finset.sum_div, ← add_div]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  split <;> simp_all

private theorem shifted_w (a x : Polya.Site) (n : ℕ) :
    w cubicGrid {a} ∅ n x = if x = a then 1 else
        ∑ j ∈ Finset.range n, Polya.hit Polya.space j (x - a) := by
  induction n generalizing x with
  | zero => simp [w]
  | succ n ih =>
    rw [w]
    simp only [mem_empty_iff_false, ite_false, mem_singleton_iff]
    split_ifs with h
    · rfl
    · rw [neighbor_average, ← earlier_hit]
      congr 1
      funext d
      have eq : Polya.space (x - a) d = Polya.space x d - a := by
        simp [Polya.space, sub_right_comm]
      rw [eq, ih]
      simp only [sub_eq_zero]

theorem cubic_grid (a : Polya.Site) : ¬ SmallEnergy cubicGrid a := by
  obtain ⟨_, P, walk⟩ := exists_walk cubicGrid (deg_pos cubic_connected) a
  intro h
  have h1 := (certain_iff_small_energy cubic_connected walk).mpr h
  rw [walk.returns_eq (deg_pos cubic_connected), neighbor_average] at h1
  have left : Tendsto (fun n : ℕ => Polya.avg (fun d => w cubicGrid {a} ∅ n (Polya.space a d)))
      atTop (𝓝 (Polya.avg (fun d => W cubicGrid {a} ∅ (Polya.space a d)))) := by
    unfold Polya.avg
    exact (tendsto_finsetSum _ (fun d _ => w_lim (Polya.space a d))).div_const _
  have seq (n : ℕ) : Polya.avg (fun d => w cubicGrid {a} ∅ n (Polya.space a d)) =
      ∑ j ∈ Finset.range (n + 1), Polya.hit Polya.space j 0 := by
    rw [← earlier_hit]
    congr 1
    funext d
    have eq : Polya.space a d - a = Polya.space 0 d := by
      simp [Polya.space]
    rw [shifted_w, ← eq]
    simp only [sub_eq_zero]
  have right : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), Polya.hit Polya.space j 0)
      atTop (𝓝 (Polya.F Polya.space)) :=
    (Polya.finiteHit Polya.space).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h2 := tendsto_nhds_unique (left.congr seq) right
  rw [h1] at h2
  exact Polya.transientSpace.not_ge h2.le

theorem certificate :
    (∀ {V : Type u} [Infinite V] {G : SimpleGraph V} [LF G] (_conn : G.Connected)
      {a : V} {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → V},
      IsWalk G a P X → (P.real (returns X a) = 1 ↔ SmallEnergy G a)) ∧
    (∀ a : ℤ × ℤ, SmallEnergy ClosedStreets.grid a) ∧
    (∀ a : Polya.Site, ¬ SmallEnergy cubicGrid a) := by
  refine ⟨?_, square_grid, cubic_grid⟩
  intro V _ G _ conn a Ω _ P X walk
  exact certain_iff_small_energy conn walk

end

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills1.WalkEnergy

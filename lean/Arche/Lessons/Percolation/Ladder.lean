import Mathlib
import Arche.Lessons.Percolation.Shared
import Arche.Lessons.Percolation.Grid

/-! Percolation on the strip `ℤ × {1, …, m}` of the square grid: the critical value is `1`. -/

noncomputable section
open MeasureTheory unitInterval Set Filter Topology
open scoped Classical
namespace Arche.Lessons.Percolation.Ladder
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Grid

/-- The vertices `(x, y)` with `1 ≤ y ≤ m`. -/
def rows (m : ℕ) : Set Pt := {v | 1 ≤ v.2 ∧ v.2 ≤ m}

/-- The strip `ℤ × {1, …, m}` of the square grid. -/
def strip (m : ℕ) : SimpleGraph (rows m) := grid.induce (rows m)

variable {m : ℕ} {p : I}

/-- The vertex `(k, j + 1)`. -/
def vertex (k : ℤ) (j : Fin m) : rows m := ⟨(k, j + 1), by
  have := j.2
  constructor <;> simp only <;> omega⟩

lemma adj_vertex (k : ℤ) (j : Fin m) : (strip m).Adj (vertex k j) (vertex (k + 1) j) :=
  adj_ends (false, k, (j : ℤ) + 1)

/-- The `m` edges between the columns `k` and `k + 1`. -/
def between (k : ℤ) (j : Fin m) : (strip m).edgeSet := ⟨s(vertex k j, vertex (k + 1) j), adj_vertex k j⟩

lemma between_injective {k l : ℤ} {i j : Fin m} (h : between k i = between l j) : k = l ∧ i = j := by
  have val : ∀ {k l : ℤ} {i j : Fin m}, vertex k i = vertex l j → k = l ∧ (i : ℤ) + 1 = j + 1 :=
    fun h => Prod.mk.inj (congrArg Subtype.val h)
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨a, -⟩ | ⟨a, b⟩
  · exact ⟨(val a).1, Fin.ext (by have := (val a).2; omega)⟩
  · have := (val a).1
    have := (val b).1
    omega

/-- These edges as a set. -/
def column (m : ℕ) (k : ℤ) : Finset (strip m).edgeSet := Finset.univ.image (between k)

lemma card_column (k : ℤ) : (column m k).card = m := by
  rw [column, Finset.card_image_of_injective _ fun i j h => (between_injective h).2,
    Finset.card_univ, Fintype.card_fin]

lemma column_disjoint {k l : ℤ} (h : k ≠ l) :
    Disjoint (column m k : Set (strip m).edgeSet) (column m l) := by
  refine Set.disjoint_left.mpr fun e a b => h ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp a
  obtain ⟨j, -, e⟩ := Finset.mem_image.mp b
  exact (between_injective e).1.symm

/-- All edges between the columns `k` and `k + 1` are closed. -/
def Cut (k : ℤ) : Set ((strip m).edgeSet → Bool) := {ω | ∀ e ∈ column m k, ω e = false}

lemma measurable_cut (k : ℤ) : MeasurableSet (Cut (m := m) k) := by
  have : Cut (m := m) k = Set.pi (column m k : Set (strip m).edgeSet) fun _ => {false} := rfl
  rw [this]; exact .pi (Finset.countable_toSet _) fun _ _ => .of_discrete

lemma dependsOn_cut (k : ℤ) : DependsOn (· ∈ (Cut (m := m) k)ᶜ) (column m k : Set (strip m).edgeSet) :=
  fun x y h => congrArg Not (propext (forall₂_congr fun e he => by rw [h e he]))

/-! ### Step 1 -/

/-- The probability that all `m` edges are closed is `(1 - p) ^ m`. -/
lemma prob_cut (k : ℤ) : (law (strip m).edgeSet p).real (Cut k) = (1 - p : ℝ) ^ m := by
  rw [measureReal_def, Cut, law_closed, card_column, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]

/-- None of the events with `K ≤ k < K + L` occurs. -/
lemma prob_no_cut (K : ℤ) (L : ℕ) :
    (law (strip m).edgeSet p).real (⋂ k ∈ Finset.Ico K (K + L), (Cut k)ᶜ) =
      (1 - (1 - p : ℝ) ^ m) ^ L := by
  rw [measureReal_def, law_biInter _ (fun k _ => (measurable_cut k).compl)
    (S := fun k => (column m k : Set (strip m).edgeSet)) (fun k _ => dependsOn_cut k)
    (fun k _ l _ h => column_disjoint h), ENNReal.toReal_prod]
  simp only [← measureReal_def, probReal_compl_eq_one_sub (measurable_cut _), prob_cut,
    Finset.prod_const, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

/-- A set that contains intervals of any length contains a cut. -/
lemma exists_cut (hp : p < 1) {T : Set ℤ} (hT : ∀ L : ℕ, ∃ K : ℤ, ∀ k, K ≤ k → k < K + L → k ∈ T) :
    ∀ᵐ ω ∂law (strip m).edgeSet p, ∃ k ∈ T, ω ∈ Cut k := by
  have h1 : (0 : ℝ) < 1 - p := sub_pos.mpr hp
  have pos : (0 : ℝ) < (1 - p) ^ m := pow_pos h1 m
  have le : (1 - p : ℝ) ^ m ≤ 1 := pow_le_one₀ h1.le (by linarith [p.2.1])
  have lim : Tendsto (fun L : ℕ => (1 - (1 - p : ℝ) ^ m) ^ L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have z : (law (strip m).edgeSet p).real {ω | ¬ ∃ k ∈ T, ω ∈ Cut k} = 0 := by
    refine le_antisymm (ge_of_tendsto' lim fun L => ?_) measureReal_nonneg
    obtain ⟨K, hK⟩ := hT L
    rw [← prob_no_cut K L]
    refine measureReal_mono fun ω h => mem_iInter₂.mpr fun k hk c => h ⟨k, hK k ?_ ?_, c⟩
    exacts [(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp z

/-- Step 1. Almost surely there are infinitely many cuts in both directions. -/
theorem cuts (hp : p < 1) : ∀ᵐ ω ∂law (strip m).edgeSet p,
    ∀ K : ℤ, (∃ k ≥ K, ω ∈ Cut k) ∧ ∃ k ≤ K, ω ∈ Cut k := by
  refine ae_all_iff.mpr fun K => ?_
  filter_upwards [exists_cut (m := m) (T := Ici K) hp fun L => ⟨K, fun k h _ => h⟩,
    exists_cut (m := m) (T := Iic K) hp fun L => ⟨K - L, fun k _ h => by
      simp only [mem_Iic]; omega⟩] with ω h h'
  exact ⟨h, h'⟩

/-! ### Step 2 -/

/-- An open path does not pass a cut. -/
lemma not_across {ω : (strip m).edgeSet → Bool} {k : ℤ} (h : ω ∈ Cut k) {u v : rows m}
    (r : (openGraph ω).Reachable u v) : u.1.1 ≤ k ↔ v.1.1 ≤ k := by
  replace r := (SimpleGraph.reachable_iff_reflTransGen _ _).mp r
  induction r with
  | refl => exact Iff.rfl
  | @tail x y _ hxy ih =>
    refine ih.trans ?_
    -- it is enough to exclude an open edge from the column `k` to the column `k + 1`
    have main : ∀ x y : rows m, (openGraph ω).Adj x y → x.1.1 ≤ k → y.1.1 ≤ k := by
      rintro ⟨⟨x1, x2⟩, h1, h2⟩ ⟨⟨y1, y2⟩, h3, h4⟩ ⟨a, o⟩ l
      by_contra n
      have a' : |x1 - y1| + |x2 - y2| = 1 := a
      simp only [not_le] at l n h1 h2
      have e1 := neg_abs_le (x1 - y1)
      have e2 := abs_nonneg (x2 - y2)
      have e3 : x2 - y2 = 0 := abs_eq_zero.mp (by omega)
      obtain rfl : x2 = y2 := by omega
      obtain rfl : x1 = k := by omega
      obtain rfl : y1 = x1 + 1 := by omega
      have c := h (between x1 ⟨(x2 - 1).toNat, by omega⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have e : between x1 ⟨(x2 - 1).toNat, by omega⟩ =
          ⟨s(⟨(x1, x2), h1, h2⟩, ⟨(x1 + 1, x2), h3, h4⟩), a⟩ := by
        have t : (((x2 - 1).toNat : ℕ) : ℤ) + 1 = x2 := by omega
        refine Subtype.ext ?_
        simp only [between, vertex, t]
      rw [e, o] at c
      exact Bool.false_ne_true c.symm
    exact ⟨main x y hxy, main y x hxy.symm⟩

/-- Between two cuts there are finitely many vertices. -/
lemma none {ω : (strip m).edgeSet → Bool} (h : ∀ K : ℤ, (∃ k ≥ K, ω ∈ Cut k) ∧ ∃ k ≤ K, ω ∈ Cut k) :
    ¬ Percolates ω := by
  rintro ⟨v, hv⟩
  obtain ⟨k, hk, c⟩ := (h v.1.1).1
  obtain ⟨l, hl, c'⟩ := (h (v.1.1 - 1)).2
  have fin : ((Icc l k) ×ˢ (Icc 1 (m : ℤ))).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine hv ((fin.preimage Subtype.val_injective.injOn).subset fun w hw => ?_)
  have a := (not_across c hw).mp hk
  have b := mt (not_across c' hw).mpr (by omega)
  exact ⟨⟨by omega, a⟩, w.2⟩

/-- For `p = 1` a row is contained in one cluster. -/
lemma one (hm : 1 ≤ m) : ∀ᵐ ω ∂law (strip m).edgeSet 1, Percolates ω := by
  have all : ∀ᵐ ω ∂law (strip m).edgeSet 1, ∀ e, ω e = true := by
    refine ae_all_iff.mpr fun e => ?_
    have := law_open (p := 1) ({e} : Finset (strip m).edgeSet)
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one, Icc.coe_one,
      ENNReal.ofReal_one] at this
    exact (prob_compl_eq_zero_iff ((by fun_prop : Measurable fun ω : (strip m).edgeSet → Bool => ω e)
      (measurableSet_singleton true))).mpr this
  filter_upwards [all] with ω h
  let j : Fin m := ⟨0, hm⟩
  have r : ∀ x : ℤ, vertex x j ∈ cluster ω (vertex 0 j) := fun x => by
    have := int_const (f := fun k => vertex k j ∈ cluster ω (vertex 0 j)) (fun k => propext
      (have a : (openGraph ω).Adj (vertex k j) (vertex (k + 1) j) := ⟨adj_vertex k j, h _⟩
      ⟨fun b => SimpleGraph.Reachable.trans b a.reachable.symm,
        fun b => SimpleGraph.Reachable.trans b a.reachable⟩)) x 0
    exact this ▸ mem_cluster_self ω _
  refine ⟨vertex 0 j, (infinite_range_of_injective (f := fun x : ℤ => vertex x j) ?_).mono ?_⟩
  · intro x y e
    exact congrArg (fun v : rows m => v.1.1) e
  · rintro _ ⟨x, rfl⟩; exact r x

/-- x.prob.percolation.ladder.solution. -/
theorem ladder (hm : 1 ≤ m) : pc (strip m) = 1 ∧
    (∀ p < 1, ∀ᵐ ω ∂law (strip m).edgeSet p, ¬ Percolates ω) ∧
    ∀ᵐ ω ∂law (strip m).edgeSet 1, Percolates ω := by
  have low : ∀ p < 1, ∀ᵐ ω ∂law (strip m).edgeSet p, ¬ Percolates ω := fun p hp =>
    (cuts hp).mono fun ω h => none h
  refine ⟨le_antisymm le_one' (le_of_forall_lt fun p hp => ?_), low, one hm⟩
  obtain ⟨q, hq, h1⟩ := exists_between hp
  exact hq.trans_le (le_sSup (by simpa [ae_iff] using low q h1))

end Arche.Lessons.Percolation.Ladder

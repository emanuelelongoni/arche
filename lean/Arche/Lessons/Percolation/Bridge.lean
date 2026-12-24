import Mathlib
import Arche.Lessons.Percolation.Russo
import Arche.Lessons.Percolation.Rectangle

/-! The smallest rectangle: the crossing probability as a polynomial, and the average number of the
pivotal edges. -/

noncomputable section
open MeasureTheory unitInterval Set
open scoped Classical
namespace Arche.Lessons.Percolation.Bridge
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Grid
open Arche.Lessons.Percolation.Symmetry Arche.Lessons.Percolation.Rectangle
open Arche.Lessons.Percolation.Russo

/-- The lower horizontal edges `a`, `b`, the upper ones `c`, `d`, and the vertical edge `m` in the
middle. -/
def a : grid.edgeSet := edge (false, 0, 0)
@[inherit_doc a] def b : grid.edgeSet := edge (false, 1, 0)
@[inherit_doc a] def c : grid.edgeSet := edge (false, 0, 1)
@[inherit_doc a] def d : grid.edgeSet := edge (false, 1, 1)
@[inherit_doc a] def m : grid.edgeSet := edge (true, 1, 0)

variable {p : I}

/-- The event that `e` is open. -/
def Op (e : grid.edgeSet) : Set (grid.edgeSet → Bool) := {ω | ω e = true}

/-! ### Step 1: the states of the bridge -/

/-- An edge on the left and one on the right. -/
def Both : Set (grid.edgeSet → Bool) := (Op a ∪ Op c) ∩ (Op b ∪ Op d)

/-- One of the two horizontal lines. -/
def Line : Set (grid.edgeSet → Bool) := (Op a ∩ Op b) ∪ (Op c ∩ Op d)

/-- If the middle edge is open, one needs an open edge on the left and one on the right; otherwise
one of the two horizontal lines must be open. The vertical edges on the left and on the right side do
not matter. -/
lemma crosses_eq : {ω | Crosses 1 ω} = (Op m ∩ Both) ∪ ((Op m)ᶜ ∩ Line) := by
  ext ω
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    by_contra n
    -- the vertices that can be reached from the left side
    let P : Pt → Prop := fun x => x.1 = 0 ∨
      (x = (1, 0) ∧ (ω a = true ∨ ω c = true ∧ ω m = true)) ∨
      (x = (1, 1) ∧ (ω c = true ∨ ω a = true ∧ ω m = true))
    have e : P u = P v := by
      refine h.invariant fun n o h1 h2 => ?_
      obtain ⟨t, x, y⟩ := n
      have h0 : 0 ≤ (ends (t, x, y)).1.1 ∧ 0 ≤ (ends (t, x, y)).1.2 := ⟨h1.1, h1.2.2.1⟩
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, Op, Both, Line, a, b, c, d,
        m] at n
      cases t <;> obtain ⟨hx, hy⟩ : 0 ≤ x ∧ 0 ≤ y := h0
      · have hx' : x + 1 ≤ 2 := h2.2.1
        have hy' : y ≤ 1 := h2.2.2.2
        obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
        all_goals obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
        all_goals
          simp only [P, ends, a, c, m, o]
          revert n o
          simp
        all_goals
          generalize ω (edge (true, 1, 0)) = m
          generalize ω (edge (false, 0, 0)) = a
          generalize ω (edge (false, 0, 1)) = c
          generalize ω (edge (false, 1, 0)) = b
          generalize ω (edge (false, 1, 1)) = d
          revert a b c d m; decide
      · have hx' : x ≤ 2 := h2.2.1
        have hy' : y + 1 ≤ 1 := h2.2.2.2
        obtain rfl : y = 0 := by omega
        obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
        all_goals
          simp only [P, ends, a, c, m, o]
          revert n o
          simp
        exact fun _ _ _ => or_comm
    have : P v := e ▸ .inl hu
    rcases this with g | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp_all
  · have mem : ∀ {x y : ℤ}, 0 ≤ x → x ≤ 2 → 0 ≤ y → y ≤ 1 → (x, y) ∈ rect 1 := fun h1 h2 h3 h4 =>
      ⟨h1, by simpa using h2, h3, by simpa using h4⟩
    have start : ∀ {y : ℤ}, 0 ≤ y → y ≤ 1 → PathIn (openGraph ω) (rect 1) (0, y) (0, y) :=
      fun h1 h2 => .refl (mem le_rfl (by norm_num) h1 h2)
    have A : ω a = true → (openGraph ω).Adj (0, 0) (1, 0) := adj_ends_open
    have B : ω b = true → (openGraph ω).Adj (1, 0) (2, 0) := adj_ends_open
    have C : ω c = true → (openGraph ω).Adj (0, 1) (1, 1) := adj_ends_open
    have D : ω d = true → (openGraph ω).Adj (1, 1) (2, 1) := adj_ends_open
    have M : ω m = true → (openGraph ω).Adj (1, 0) (1, 1) := adj_ends_open
    have ab : ω a = true → ω b = true → Crosses 1 ω := fun x y =>
      ⟨_, _, rfl, by norm_num, ((start le_rfl (by norm_num)).tail (A x) (mem (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))).tail (B y) (mem (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))⟩
    have cd : ω c = true → ω d = true → Crosses 1 ω := fun x y =>
      ⟨_, _, rfl, by norm_num, ((start (by norm_num) le_rfl).tail (C x) (mem (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))).tail (D y) (mem (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))⟩
    have ad : ω a = true → ω m = true → ω d = true → Crosses 1 ω := fun x z y =>
      ⟨_, _, rfl, by norm_num, (((start le_rfl (by norm_num)).tail (A x) (mem (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))).tail (M z) (mem (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))).tail (D y) (mem (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))⟩
    have cb : ω c = true → ω m = true → ω b = true → Crosses 1 ω := fun x z y =>
      ⟨_, _, rfl, by norm_num, (((start (by norm_num) le_rfl).tail (C x) (mem (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))).tail (M z).symm (mem (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))).tail (B y) (mem (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))⟩
    rintro (⟨hm, h1 | h1, h2 | h2⟩ | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    exacts [ab h1 h2, ad h1 hm h2, cb h1 hm h2, cd h1 h2, ab h1 h2, cd h1 h2]

lemma measurable_op (e : grid.edgeSet) : MeasurableSet (Op e) :=
  (by fun_prop : Measurable fun ω : grid.edgeSet → Bool => ω e) (measurableSet_singleton true)

/-- All edges of `s` are open with the probability `p ^ |s|`. -/
lemma all_open (s : Finset grid.edgeSet) :
    (law grid.edgeSet p).real {ω | ∀ e ∈ s, ω e = true} = (p : ℝ) ^ s.card := by
  rw [measureReal_def, law_open, ENNReal.toReal_pow, ENNReal.toReal_ofReal p.2.1]

/-- Two events that depend on disjoint sets of edges. -/
lemma independent {A B : Set (grid.edgeSet → Bool)} {S T : Set grid.edgeSet} (mA : MeasurableSet A)
    (mB : MeasurableSet B) (hA : DependsOn (· ∈ A) S) (hB : DependsOn (· ∈ B) T)
    (h : Disjoint S T) : (law grid.edgeSet p).real (A ∩ B) =
      (law grid.edgeSet p).real A * (law grid.edgeSet p).real B := by
  simp only [measureReal_def, law_inter mA mB hA hB h, ENNReal.toReal_mul]

lemma distinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ m ∧ b ≠ c ∧ b ≠ d ∧ b ≠ m ∧ c ≠ d ∧ c ≠ m ∧ d ≠ m := by
  simp [a, b, c, d, m]

lemma prob_op (e : grid.edgeSet) : (law grid.edgeSet p).real (Op e) = p := by
  have := all_open (p := p) {e}
  simpa [Op] using this

lemma prob_two {e f : grid.edgeSet} (h : e ≠ f) :
    (law grid.edgeSet p).real (Op e ∩ Op f) = (p : ℝ) ^ 2 := by
  have := all_open (p := p) {e, f}
  rw [Finset.card_pair h] at this
  rw [← this]; congr 1; ext ω; simp [Op]

/-- One of two edges is open with the probability `2p - p²`. -/
lemma prob_or {e f : grid.edgeSet} (h : e ≠ f) :
    (law grid.edgeSet p).real (Op e ∪ Op f) = 2 * p - (p : ℝ) ^ 2 := by
  have := measureReal_union_add_inter (μ := law grid.edgeSet p) (s := Op e) (measurable_op f)
  rw [prob_two h, prob_op, prob_op] at this
  linarith

lemma measurable_both : MeasurableSet Both :=
  ((measurable_op _).union (measurable_op _)).inter ((measurable_op _).union (measurable_op _))

lemma measurable_line : MeasurableSet Line :=
  ((measurable_op _).inter (measurable_op _)).union ((measurable_op _).inter (measurable_op _))

lemma prob_both : (law grid.edgeSet p).real Both = (2 * p - (p : ℝ) ^ 2) ^ 2 := by
  obtain ⟨ab, ac, ad, -, bc, bd, -, cd, -⟩ := distinct
  rw [Both, independent (S := {a, c}) (T := {b, d}) ((measurable_op _).union (measurable_op _))
    ((measurable_op _).union (measurable_op _)) (fun x y h => by simp [Op, h a, h c])
    (fun x y h => by simp [Op, h b, h d]) (by simp [ab.symm, ad.symm, bc, cd.symm]),
    prob_or ac, prob_or bd]; ring

lemma prob_line : (law grid.edgeSet p).real Line = 2 * (p : ℝ) ^ 2 - (p : ℝ) ^ 4 := by
  obtain ⟨ab, ac, ad, -, bc, bd, -, cd, -⟩ := distinct
  have := measureReal_union_add_inter (μ := law grid.edgeSet p) (s := Op a ∩ Op b)
    ((measurable_op c).inter (measurable_op d))
  have four := all_open (p := p) {a, b, c, d}
  rw [Finset.card_insert_of_notMem (by simp [ab, ac, ad]),
    Finset.card_insert_of_notMem (by simp [bc, bd]), Finset.card_pair cd,
    show 2 + 1 + 1 = 4 from rfl] at four
  have e : (Op a ∩ Op b) ∩ (Op c ∩ Op d) = {ω | ∀ e ∈ ({a, b, c, d} : Finset grid.edgeSet),
      ω e = true} := by ext ω; simp [Op, and_assoc]
  rw [e, four, prob_two ab, prob_two cd] at this
  rw [Line]; linarith

/-- The edges on which the crossing depends. -/
def five : Finset grid.edgeSet := {a, b, c, d, m}

lemma dependsOn_crosses : DependsOn (· ∈ {ω | Crosses 1 ω}) (five : Set grid.edgeSet) := by
  intro x y h
  have h : ∀ e ∈ five, x e = y e := h
  rw [crosses_eq]
  simp [Both, Line, Op, h a (by simp [five]), h b (by simp [five]), h c (by simp [five]),
    h d (by simp [five]), h m (by simp [five])]

/-- Step 1. The formula for `f(p)`. -/
lemma formula (p : I) : (law grid.edgeSet p).real {ω | Crosses 1 ω} =
    2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) ^ 3 - 5 * (p : ℝ) ^ 4 + 2 * (p : ℝ) ^ 5 := by
  obtain ⟨-, -, -, am, -, -, bm, -, cm, dm⟩ := distinct
  have dis : Disjoint ({m} : Set grid.edgeSet) {a, b, c, d} := by
    simp [am.symm, bm.symm, cm.symm, dm.symm]
  rw [crosses_eq, measureReal_union (disjoint_compl_right.mono inter_subset_left inter_subset_left)
      ((measurable_op m).compl.inter measurable_line),
    independent (S := {m}) (T := {a, b, c, d}) (measurable_op m) measurable_both
      (fun x y h => by simp [Op, h m]) (fun x y h => by simp [Both, Op, h a, h b, h c, h d]) dis,
    independent (S := {m}) (T := {a, b, c, d}) (measurable_op m).compl measurable_line
      (fun x y h => by simp [Op, h m]) (fun x y h => by simp [Line, Op, h a, h b, h c, h d]) dis,
    probReal_compl_eq_one_sub (measurable_op m), prob_op, prob_both, prob_line]
  ring

/-! ### Step 2: the pivotal edges -/

lemma isUpperSet_crosses : IsUpperSet {ω | Crosses 1 ω} := by
  rintro x y h ⟨u, v, hu, hv, w, -, hw⟩
  exact ⟨u, v, hu, hv, pathIn_of_walk (w.mapLe (openGraph_mono h)) (by simpa using hw)⟩

/-- By Russo's formula the sum of the probabilities is `f'(1/2)`. -/
lemma sum_pivotal :
    ∑ e ∈ five, (law grid.edgeSet half).real {ω | Pivotal {ω | Crosses 1 ω} e ω} = 13 / 8 := by
  have h := russo_interior isUpperSet_crosses five dependsOn_crosses half
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  have D : HasDerivAt (fun t : ℝ => 2 * t ^ 2 + 2 * t ^ 3 - 5 * t ^ 4 + 2 * t ^ 5)
      (4 * (1 / 2) + 6 * (1 / 2) ^ 2 - 20 * (1 / 2) ^ 3 + 10 * (1 / 2) ^ 4) (1 / 2 : ℝ) := by
    have := ((((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul 2).add
      ((hasDerivAt_pow 3 (1 / 2 : ℝ)).const_mul 2)).sub
      ((hasDerivAt_pow 4 (1 / 2 : ℝ)).const_mul 5)).add ((hasDerivAt_pow 5 (1 / 2 : ℝ)).const_mul 2)
    convert this using 1
    norm_num
  have e : (fun t : ℝ => (law grid.edgeSet (projIcc 0 1 zero_le_one t)).real {ω | Crosses 1 ω})
      =ᶠ[nhds (1 / 2 : ℝ)] fun t => 2 * t ^ 2 + 2 * t ^ 3 - 5 * t ^ 4 + 2 * t ^ 5 := by
    filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    rw [formula, projIcc_of_mem _ ht]
  rw [h.unique (D.congr_of_eventuallyEq e)]
  norm_num

/-- Only the five edges can be pivotal. -/
lemma pivotal_mem {e : grid.edgeSet} {ω : grid.edgeSet → Bool}
    (h : Pivotal {ω | Crosses 1 ω} e ω) : e ∈ five := by
  by_contra n
  refine h.2 ((dependsOn_crosses fun f hf => ?_).to_iff.mp h.1)
  have : f ≠ e := fun c => n (c ▸ hf)
  simp [this]

/-- The number of the pivotal edges. -/
def pivotals (ω : grid.edgeSet → Bool) : ℕ := {e | Pivotal {ω | Crosses 1 ω} e ω}.ncard

/-- Step 2. -/
lemma average : ∫ ω, (pivotals ω : ℝ) ∂law grid.edgeSet half = 13 / 8 := by
  have mP : ∀ e, MeasurableSet {ω | Pivotal {ω | Crosses 1 ω} e ω} := fun e => by
    have mC : MeasurableSet {ω | Crosses 1 ω} := by
      rw [crosses_eq]
      exact ((measurable_op m).inter measurable_both).union
        ((measurable_op m).compl.inter measurable_line)
    have u : ∀ t : Bool, Measurable fun ω : grid.edgeSet → Bool => Function.update ω e t := fun t =>
      by fun_prop
    have := (u true mC).inter (u false mC).compl
    convert this using 1
    ext ω
    simp only [Pivotal, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff]
    congr!
  have e : ∀ ω, (pivotals ω : ℝ) =
      ∑ e ∈ five, {ω | Pivotal {ω | Crosses 1 ω} e ω}.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    have : {e | Pivotal {ω | Crosses 1 ω} e ω} =
        five.filter fun e => Pivotal {ω | Crosses 1 ω} e ω := by
      ext e; simp only [Finset.coe_filter, mem_ofPred_eq]
      exact ⟨fun h => ⟨pivotal_mem h, h⟩, fun h => h.2⟩
    rw [pivotals, this, ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [indicator]
  simp only [e]
  rw [integral_finsetSum _ fun e _ => (integrable_const _).indicator (mP e), ← sum_pivotal]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_indicator_const _ (mP e), smul_eq_mul, mul_one]

/-- x.prob.percolation.bridge.solution. -/
theorem bridge :
    (∀ p : I, (law grid.edgeSet p).real {ω | Crosses 1 ω} =
      2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) ^ 3 - 5 * (p : ℝ) ^ 4 + 2 * (p : ℝ) ^ 5) ∧
    (law grid.edgeSet half).real {ω | Crosses 1 ω} = 1 / 2 ∧
    ∫ ω, ({e | Pivotal {ω | Crosses 1 ω} e ω}.ncard : ℝ) ∂law grid.edgeSet half = 13 / 8 := by
  refine ⟨formula, ?_, average⟩
  rw [formula]
  norm_num [half]

end Arche.Lessons.Percolation.Bridge

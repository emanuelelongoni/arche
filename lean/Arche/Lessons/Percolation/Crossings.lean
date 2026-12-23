import Mathlib
import Arche.Lessons.Percolation.Grid

/-! Part (a) of the contours in the square grid: a set of dual edges with even degrees separates the
points of the grid into two classes. -/

noncomputable section
open Set
open scoped Classical
namespace Arche.Lessons.Percolation.Crossings
open Arche.Lessons.Percolation.Grid

/-- `h` changes along an edge of the grid if and only if the dual edge that crosses it is in `F`. -/
def Changes (h : Pt → ZMod 2) (F : Set (Sym2 Pt)) : Prop :=
  ∀ (e : grid.edgeSet) (u v : Pt), e.1 = s(u, v) → (h u ≠ h v ↔ (cross e).1 ∈ F)

/-- `h` is `0` outside of a finite set. -/
def FiniteSupport (h : Pt → ZMod 2) : Prop := {v | h v ≠ 0}.Finite

/-- `F` surrounds `v`: the function `h` that belongs to `F` has the value `1` at `v`. -/
def Surrounds (F : Set (Sym2 Pt)) (v : Pt) : Prop := ∃ h, Changes h F ∧ FiniteSupport h ∧ h v = 1

lemma ne_iff {a b : ZMod 2} : a ≠ b ↔ b = a + 1 := by revert a b; decide

lemma changes_iff {h : Pt → ZMod 2} {F : Set (Sym2 Pt)} :
    Changes h F ↔ ∀ n, h (ends n).2 = h (ends n).1 + χ F (crossName n) := by
  have one : ∀ n, h (ends n).2 = h (ends n).1 + χ F (crossName n) ↔
      (h (ends n).1 ≠ h (ends n).2 ↔ (cross (edge n)).1 ∈ F) := fun n => by
    rw [cross_edge, χ]
    by_cases a : (edge (crossName n)).1 ∈ F
    · simp only [a, ite_true, iff_true, ne_iff]
    · simp only [a, ite_false, add_zero, iff_false, ne_eq, not_not]; exact eq_comm
  constructor
  · exact fun c n => (one n).mpr (c (edge n) _ _ (edge_val n))
  · intro c e u v he
    obtain ⟨n, rfl⟩ := edge.surjective e
    rcases Sym2.eq_iff.mp ((edge_val n).symm.trans he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (one n).mp (c n)
    · rw [ne_comm]; exact (one n).mp (c n)

/-! ### Step 1: the function exists -/

/-- The sum of `f` from `0` to `k`, modulo `2`. -/
def sum (f : ℤ → ZMod 2) (k : ℤ) : ZMod 2 := ∑ i ∈ Finset.Ico 0 k, f i + ∑ i ∈ Finset.Ico k 0, f i

lemma sum_zero (f : ℤ → ZMod 2) : sum f 0 = 0 := by simp [sum]

lemma sum_succ (f : ℤ → ZMod 2) (k : ℤ) : sum f (k + 1) = sum f k + f k := by
  unfold sum
  rcases le_or_gt 0 k with h | h
  · have e : Finset.Ico 0 (k + 1) = insert k (Finset.Ico 0 k) := by ext; simp; omega
    have e1 : Finset.Ico (k + 1) 0 = ∅ := Finset.Ico_eq_empty (by omega)
    have e2 : Finset.Ico k 0 = ∅ := Finset.Ico_eq_empty (by omega)
    rw [e, Finset.sum_insert (by simp), e1, e2]
    simp [add_comm]
  · have e : Finset.Ico k 0 = insert k (Finset.Ico (k + 1) 0) := by ext; simp; omega
    have e1 : Finset.Ico 0 (k + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    have e2 : Finset.Ico 0 k = ∅ := Finset.Ico_eq_empty (by omega)
    rw [e, Finset.sum_insert (by simp), e1, e2, Finset.sum_empty]
    generalize f k = a
    generalize ∑ i ∈ Finset.Ico (k + 1) 0, f i = b
    revert a b; decide

/-- Step 1. Count the crossings along the path that goes from `(0, 0)` to `(x, 0)` and then to
`(x, y)`. Row by row, the evenness around the unit squares shows that the count also changes as it
should along horizontal edges. -/
theorem exists_changes {F : Set (Sym2 Pt)} (hF : F ⊆ dual.edgeSet)
    (hE : ∀ c : Pt, Even ({f ∈ F | c ∈ f}).ncard) : ∃ h, Changes h F := by
  let H : ℤ → ℤ → ZMod 2 := fun x y => χ F (crossName (false, x, y))
  let W : ℤ → ℤ → ZMod 2 := fun x y => χ F (crossName (true, x, y))
  have square : ∀ x y, H x y + W (x + 1) y = W x y + H x (y + 1) := (even_iff hF).mp hE
  let h : Pt → ZMod 2 := fun v => sum (fun k => H k 0) v.1 + sum (fun k => W v.1 k) v.2
  have up : ∀ x y, h (x, y + 1) = h (x, y) + W x y := fun x y => by
    simp only [h, sum_succ, add_assoc]
  have right : ∀ x y, h (x + 1, y) = h (x, y) + H x y := by
    intro x y
    let D : ℤ → ZMod 2 := fun y => h (x + 1, y) + h (x, y) + H x y
    have row : ∀ y, D (y + 1) = D y := fun y => by
      have s := square x y
      simp only [D, up]
      revert s
      generalize h (x + 1, y) = a; generalize h (x, y) = b; generalize H x y = c
      generalize W (x + 1) y = d; generalize W x y = e; generalize H x (y + 1) = f
      revert a b c d e f; decide
    have zero : D 0 = 0 := by
      simp only [D, h, sum_zero, sum_succ, add_zero]
      generalize sum (fun k => H k 0) x = a; generalize H x 0 = b
      revert a b; decide
    have := (int_const row y 0).trans zero
    simp only [D] at this
    revert this
    generalize h (x + 1, y) = a; generalize h (x, y) = b; generalize H x y = c
    revert a b c; decide
  refine ⟨h, changes_iff.mpr ?_⟩
  rintro ⟨_ | _, x, y⟩
  exacts [right x y, up x y]

/-- So each closed walk crosses `F` an even number of times. -/
theorem closed_walk {F : Set (Sym2 Pt)} (hF : F ⊆ dual.edgeSet)
    (hE : ∀ c : Pt, Even ({f ∈ F | c ∈ f}).ncard) {u : Pt} (w : grid.Walk u u) :
    Even (w.edges.countP fun e => ∃ he : e ∈ grid.edgeSet, (cross ⟨e, he⟩).1 ∈ F) := by
  obtain ⟨h, hh⟩ := exists_changes hF hE
  have gen : ∀ {u v : Pt} (w : grid.Walk u v), ((w.edges.countP
      fun e => ∃ he : e ∈ grid.edgeSet, (cross ⟨e, he⟩).1 ∈ F : ℕ) : ZMod 2) = h u + h v := by
    intro u v w
    induction w with
    | nil => simpa using (CharTwo.add_self_eq_zero _).symm
    | @cons u x v a w ih =>
      have c := hh ⟨s(u, x), a⟩ u x rfl
      have e : (∃ he : s(u, x) ∈ grid.edgeSet, (cross ⟨s(u, x), he⟩).1 ∈ F) ↔ h u ≠ h x :=
        ⟨fun ⟨_, b⟩ => c.mpr b, fun b => ⟨a, c.mp b⟩⟩
      rw [SimpleGraph.Walk.edges_cons, List.countP_cons, Nat.cast_add, ih]
      by_cases b : h u = h x
      · simp only [e, ne_eq, b, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false,
          Nat.cast_zero, add_zero]
      · simp only [e, ne_eq, b, not_false_eq_true, decide_true, ite_true, Nat.cast_one]
        have := ne_iff.mp b
        rw [this]
        generalize h u = p; generalize h v = q
        revert p q; decide
  refine (ZMod.natCast_eq_zero_iff_even).mp ((gen w).trans (CharTwo.add_self_eq_zero _))

/-- Conversely, only sets with even degrees have such a function. -/
lemma even_of_changes {F : Set (Sym2 Pt)} (hF : F ⊆ dual.edgeSet) {h : Pt → ZMod 2}
    (hh : Changes h F) (c : Pt) : Even ({f ∈ F | c ∈ f}).ncard := by
  refine (even_iff hF).mpr (fun x y => ?_) c
  have hh := changes_iff.mp hh
  have a := hh (false, x, y)
  have b := hh (true, x + 1, y)
  have c := hh (true, x, y)
  have d := hh (false, x, y + 1)
  simp only [ends] at a b c d
  revert a b c d
  generalize χ F (crossName (false, x, y)) = a
  generalize χ F (crossName (true, x + 1, y)) = b
  generalize χ F (crossName (true, x, y)) = c
  generalize χ F (crossName (false, x, y + 1)) = d
  generalize h (x + 1, y) = p; generalize h (x, y) = q; generalize h (x + 1, y + 1) = r
  generalize h (x, y + 1) = t
  revert a b c d p q r t; decide

/-! ### Step 2: finite sets -/

/-- The points outside of a square can be connected by horizontal and vertical edges outside of
it. -/
lemma far {h : Pt → ZMod 2} {F : Set (Sym2 Pt)} (hh : Changes h F) {M : ℤ} (hM : 0 ≤ M)
    (hF : ∀ n : Name, M < |n.2.1| ∨ M < |n.2.2| → (edge (crossName n)).1 ∉ F) (v : Pt)
    (hv : M < |v.1| ∨ M < |v.2|) : h v = h (M + 1, M + 1) := by
  have hh := changes_iff.mp hh
  have zero : ∀ n : Name, M < |n.2.1| ∨ M < |n.2.2| → h (ends n).2 = h (ends n).1 := fun n a => by
    rw [hh n, χ, ite_eq_right (hF n a), add_zero]
  have big : M < |M + 1| := by rw [abs_of_nonneg (by omega)]; omega
  have row : ∀ x z y, M < |y| → h (x, y) = h (z, y) := fun x z y hy =>
    int_const (f := fun x => h (x, y)) (fun k => zero (false, k, y) (.inr hy)) x z
  have column : ∀ x y w, M < |x| → h (x, y) = h (x, w) := fun x y w hx =>
    int_const (f := fun y => h (x, y)) (fun k => zero (true, x, k) (.inl hx)) y w
  obtain ⟨x, y⟩ := v
  rcases hv with hx | hy
  · exact (column x y (M + 1) hx).trans (row x (M + 1) (M + 1) big)
  · exact (row x (M + 1) y hy).trans (column (M + 1) y (M + 1) big)

lemma finite_square (M : ℤ) : {v : Pt | |v.1| ≤ M ∧ |v.2| ≤ M}.Finite := by
  refine ((Set.finite_Icc (-M) M).prod (Set.finite_Icc (-M) M)).subset fun v hv => ?_
  exact ⟨abs_le.mp hv.1, abs_le.mp hv.2⟩

lemma exists_square {N : Set Name} (hN : N.Finite) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ n ∈ N, |n.2.1| ≤ M ∧ |n.2.2| ≤ M := by
  obtain ⟨M, hM⟩ := (hN.image fun n => max |n.2.1| |n.2.2|).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun n hn => ?_⟩
  have := (hM ⟨n, hn, rfl⟩).trans (le_max_left M 0)
  exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩

lemma Changes.add_const {h : Pt → ZMod 2} {F : Set (Sym2 Pt)} (hh : Changes h F) (a : ZMod 2) :
    Changes (fun v => h v + a) F := fun e u v he => by
  rw [← hh e u v he]; exact not_congr (add_left_inj a)

/-- Step 2: for a finite `F` one can choose `h` to be `0` outside of a finite set. -/
theorem exists_finite {F : Set (Sym2 Pt)} (hF : F ⊆ dual.edgeSet) (fin : F.Finite)
    (hE : ∀ c : Pt, Even ({f ∈ F | c ∈ f}).ncard) : ∃ h, Changes h F ∧ FiniteSupport h := by
  obtain ⟨h, hh⟩ := exists_changes hF hE
  have i : Function.Injective fun n => (edge (crossName n)).1 :=
    Subtype.val_injective.comp (edge.injective.comp crossName.injective)
  obtain ⟨M, hM, b⟩ := exists_square (fin.preimage i.injOn)
  refine ⟨_, hh.add_const (h (M + 1, M + 1)), (finite_square M).subset fun v hv => ?_⟩
  by_contra c
  refine hv ?_
  change h v + h (M + 1, M + 1) = 0
  rw [far hh hM (fun n hn m => ?_) v (by
    by_contra d; push Not at d; exact c d)]
  · exact CharTwo.add_self_eq_zero _
  · have := b n m
    omega

/-- Step 2: two such functions agree far away and change at the same edges. -/
theorem unique {F : Set (Sym2 Pt)} {h h' : Pt → ZMod 2} (hh : Changes h F) (hh' : Changes h' F)
    (f : FiniteSupport h) (f' : FiniteSupport h') : h = h' := by
  obtain ⟨p, hp⟩ := (f.union f').exists_notMem
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hp
  have step : ∀ {u v : Pt}, grid.Walk u v → h u = h' u → h v = h' v := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons u x v a w ih =>
      intro e
      refine ih ?_
      have c := (hh ⟨s(u, x), a⟩ u x rfl).trans (hh' ⟨s(u, x), a⟩ u x rfl).symm
      revert c; rw [e]
      generalize h' u = a; generalize h x = b; generalize h' x = d
      revert a b d; decide
  funext v
  obtain ⟨w⟩ := connected p v
  exact step w (hp.1.trans hp.2.symm)

/-- Part (a). -/
theorem part_a (F : Set (Sym2 Pt)) (hF : F ⊆ dual.edgeSet)
    (hE : ∀ c : Pt, Even ({f ∈ F | c ∈ f}).ncard) :
    (∃ h, Changes h F) ∧ (F.Finite → ∃! h, Changes h F ∧ FiniteSupport h) := by
  refine ⟨exists_changes hF hE, fun fin => ?_⟩
  obtain ⟨h, hh, f⟩ := exists_finite hF fin hE
  exact ⟨h, ⟨hh, f⟩, fun h' ⟨a, b⟩ => unique a hh b f⟩

end Arche.Lessons.Percolation.Crossings

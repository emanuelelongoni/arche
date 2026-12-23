import Mathlib
import Arche.Lessons.Percolation.ContourCount
import Arche.Lessons.Percolation.Cut
import Arche.Lessons.Percolation.Lattice
import Arche.Lessons.Percolation.Rays

/-! Step 3 of `NoInfinite`, for one configuration: two infinite closed dual paths, which start in the
upper and in the lower part of the border of the square `S*`, are joined inside of `S*` and separate
the outer ends of an exit to the left and an exit to the right. -/

noncomputable section
open Set
open scoped Classical
namespace Arche.Lessons.Percolation.Separation
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Grid
open Arche.Lessons.Percolation.Crossings Arche.Lessons.Percolation.Strands
open Arche.Lessons.Percolation.Rectangle Arche.Lessons.Percolation.Cut
open Arche.Lessons.Percolation.ContourCount Arche.Lessons.Percolation.Rays

variable {n : ℕ}

/-- The square `S*` of the dual vertices with `|x|, |y| ≤ n + 1/2`; as in `Grid` the pair `(a, b)`
stands for the dual vertex `(a + 1/2, b + 1/2)`. -/
def dualSquare (n : ℕ) : Set Pt := {c | -(n : ℤ) - 1 ≤ c.1 ∧ c.1 ≤ n ∧ -(n : ℤ) - 1 ≤ c.2 ∧ c.2 ≤ n}

/-- The dual edges between points of `S*` cross exactly the edges with an end in `S`: the edges
between points of `S` and the exits. -/
lemma touch_iff (hn : 1 ≤ n) (m : Name) : edge m ∈ touch (square n) ↔
    (ends (crossName m)).1 ∈ dualSquare n ∧ (ends (crossName m)).2 ∈ dualSquare n := by
  have h : edge m ∈ touch (square n) ↔ (ends m).1 ∈ square n ∨ (ends m).2 ∈ square n := by
    change (∃ v ∈ s((ends m).1, (ends m).2), v ∈ square n) ↔ _
    simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
  rw [h]
  obtain ⟨_ | _, x, y⟩ := m <;>
    simp only [ends, crossName, Equiv.coe_fn_mk, square, dualSquare, mem_ofPred_eq, abs_le] <;>
    omega

/-! ### The way inside of `S*` -/

/-- The horizontal way between `(a, y)` and `(0, y)`. -/
def across (a y : ℤ) (m : Name) : ZMod 2 :=
  if m.1 = false ∧ m.2.2 = y ∧ (a ≤ m.2.1 ∧ m.2.1 < 0 ∨ 0 ≤ m.2.1 ∧ m.2.1 < a) then 1 else 0

/-- The vertical way from `(0, n)` down to `(0, -n-1)`. -/
def down (n : ℕ) (m : Name) : ZMod 2 :=
  if m.1 = true ∧ m.2.1 = 0 ∧ -(n : ℤ) - 1 ≤ m.2.2 ∧ m.2.2 < n then 1 else 0

lemma degree_across (a y : ℤ) (c : Pt) : degree (across a y) c = at_ (a, y) c + at_ (0, y) c := by
  obtain ⟨c1, c2⟩ := c
  simp only [degree, across, at_, Prod.mk.injEq, true_and, reduceCtorEq, false_and, ite_false,
    add_zero]
  by_cases h : c2 = y
  · simp only [h, true_and, and_true]
    split_ifs <;> first | omega | decide
  · simp [h]

lemma degree_down (n : ℕ) (c : Pt) :
    degree (down n) c = at_ (0, (n : ℤ)) c + at_ (0, -(n : ℤ) - 1) c := by
  obtain ⟨c1, c2⟩ := c
  simp only [degree, down, at_, Prod.mk.injEq, true_and, reduceCtorEq, false_and, ite_false,
    zero_add]
  by_cases h : c1 = 0
  · simp only [h, true_and]
    split_ifs <;> first | omega | decide
  · simp [h]

/-- Along the upper part of the border from `(a, n)` to `(0, n)`, then straight down, and then along
the lower part to `(b, -n-1)`. -/
def way (n : ℕ) (a b : ℤ) : Name → ZMod 2 := across a n + down n + across b (-n - 1)

lemma degree_way (a b : ℤ) (c : Pt) :
    degree (way n a b) c = at_ (a, (n : ℤ)) c + at_ (b, -(n : ℤ) - 1) c := by
  rw [way, degree_add, degree_add, degree_across, degree_across, degree_down]
  generalize at_ (a, (n : ℤ)) c = p; generalize at_ (0, (n : ℤ)) c = q
  generalize at_ (0, -(n : ℤ) - 1) c = r; generalize at_ (b, -(n : ℤ) - 1) c = s
  revert p q r s; decide

/-! ### The separation -/

/-- An infinite path of dual edges from the point `f 0`, without repeated vertices, that crosses only
closed edges and uses no dual edge between points of `S*`. -/
structure DualArm (n : ℕ) (η : grid.edgeSet → Bool) (f : ℕ → Pt) : Prop where
  inj : Function.Injective f
  adj : ∀ k, (openGraph (dualState η)).Adj (f k) (f (k + 1))
  out : ∀ k, ¬ (f k ∈ dualSquare n ∧ f (k + 1) ∈ dualSquare n)

lemma DualArm.zero_of_open {η : grid.edgeSet → Bool} {f : ℕ → Pt} (h : DualArm n η f) {m : Name}
    (o : η (edge m) = true) : rayUses f (crossName m) = 0 := by
  refine ite_eq_right fun ⟨k, hk⟩ => ?_
  obtain ⟨g, c⟩ := h.adj k
  have e : (⟨s(f k, f (k + 1)), g⟩ : dual.edgeSet) = cross (edge m) := by
    rw [cross_edge]; exact Subtype.ext hk.symm
  rw [e, dualState_cross, o] at c
  exact Bool.false_ne_true c

lemma DualArm.zero_of_inside {η : grid.edgeSet → Bool} {f : ℕ → Pt} (h : DualArm n η f) {m : Name}
    (h1 : (ends m).1 ∈ dualSquare n) (h2 : (ends m).2 ∈ dualSquare n) : rayUses f m = 0 := by
  refine ite_eq_right fun ⟨k, hk⟩ => h.out k ?_
  rcases Sym2.eq_iff.mp ((edge_val m).symm.trans hk) with ⟨x, y⟩ | ⟨x, y⟩
  · exact ⟨x ▸ h1, y ▸ h2⟩
  · exact ⟨y ▸ h2, x ▸ h1⟩

/-- Step 3. The exit `l` leads from `(-n, i)` to the left and the exit `r` from `(n, j)` to the right.
If all other exits and all edges between points of `S` are closed, and closed dual paths start in the
upper and in the lower part of the border of `S*`, then the outer ends of `l` and `r` belong to
different clusters. -/
theorem separate (hn : 1 ≤ n) {η : grid.edgeSet → Bool} {i j : ℤ} (hi : |i| ≤ n) (hj : |j| ≤ n)
    (closed : ∀ m, edge m ∈ touch (square n) → m ≠ (false, -(n : ℤ) - 1, i) → m ≠ (false, (n : ℤ), j) →
      η (edge m) = false) {f g : ℕ → Pt} (F : DualArm n η f) (G : DualArm n η g)
    (f0 : f 0 ∈ dualSquare n ∧ (f 0).2 = n ∧ (f 0).1 ≠ n)
    (g0 : g 0 ∈ dualSquare n ∧ (g 0).2 = -(n : ℤ) - 1 ∧ (g 0).1 ≠ -(n : ℤ) - 1) :
    ¬ (openGraph η).Reachable (-(n : ℤ) - 1, i) ((n : ℤ) + 1, j) := by
  rw [abs_le] at hi hj
  obtain ⟨⟨a1, a2, -, -⟩, a3, a4⟩ := f0
  obtain ⟨⟨b1, b2, -, -⟩, b3, b4⟩ := g0
  set a := (f 0).1
  set b := (g 0).1
  -- the parity of the number of times that the walk uses a dual edge
  let q : Name → ZMod 2 := rayUses f + rayUses g + way n a b
  have deg : ∀ c, degree q c = 0 := fun c => by
    rw [degree_add, degree_add, degree_ray F.inj (fun k => openGraph_le _ (F.adj k)),
      degree_ray G.inj (fun k => openGraph_le _ (G.adj k)), degree_way,
      show f 0 = (a, (n : ℤ)) from Prod.ext rfl a3, show g 0 = (b, -(n : ℤ) - 1) from Prod.ext rfl b3]
    generalize at_ (a, (n : ℤ)) c = p; generalize at_ (b, -(n : ℤ) - 1) c = r
    revert p r; decide
  -- the set `Q` of the dual edges that are used an odd number of times, and its function `h`
  let Q : Set (Sym2 Pt) := {e | ∃ m, e = (edge m).1 ∧ q m = 1}
  have hQ : Q ⊆ dual.edgeSet := by rintro _ ⟨m, rfl, -⟩; exact (edge m).2
  have χQ : ∀ m, χ Q m = q m := fun m => by
    have : (edge m).1 ∈ Q ↔ q m = 1 := by
      constructor
      · rintro ⟨m', e, h⟩
        rwa [edge.injective (Subtype.ext e)]
      · exact fun h => ⟨m, rfl, h⟩
    unfold χ
    simp only [this]
    generalize q m = x; revert x; decide
  obtain ⟨h, hh⟩ := exists_changes hQ fun c => by
    refine (ZMod.natCast_eq_zero_iff_even).mp ((degree_cast hQ c).trans ?_)
    simp only [χQ]; exact deg c
  have step : ∀ m, h (ends m).2 = h (ends m).1 + q (crossName m) := fun m => by
    rw [changes_iff.mp hh m, χQ]
  -- an edge at `S` is crossed only by the way inside of `S*`
  have inside : ∀ m, edge m ∈ touch (square n) → q (crossName m) = way n a b (crossName m) := by
    intro m hm
    obtain ⟨h1, h2⟩ := (touch_iff hn m).mp hm
    simp only [q, Pi.add_apply, F.zero_of_inside h1 h2, G.zero_of_inside h1 h2, zero_add]
  -- the way crosses only edges at `S`, and neither `l` nor `r`
  have crossed : ∀ m, way n a b (crossName m) ≠ 0 → edge m ∈ touch (square n) ∧
      m ≠ (false, -(n : ℤ) - 1, i) ∧ m ≠ (false, (n : ℤ), j) := by
    rintro ⟨_ | _, x, y⟩ hm <;>
      simp only [way, across, down, crossName, Equiv.coe_fn_mk, Pi.add_apply, reduceCtorEq, false_and,
        true_and, ite_false, zero_add, add_zero] at hm
    · obtain ⟨h1, h2, h3⟩ := (ite_ne_right_iff.mp hm).1
      refine ⟨(touch_iff hn _).mpr ?_, ?_, ?_⟩
      · simp only [ends, crossName, Equiv.coe_fn_mk, dualSquare, mem_ofPred_eq]; omega
      · simp only [ne_eq, Prod.mk.injEq, true_and]; omega
      · simp only [ne_eq, Prod.mk.injEq, true_and]; omega
    · refine ⟨(touch_iff hn _).mpr ?_, by simp, by simp⟩
      simp only [ends, crossName, Equiv.coe_fn_mk, dualSquare, mem_ofPred_eq]
      by_contra c
      refine hm ?_
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  -- `h` does not change along an open edge
  have opened : ∀ m, η (edge m) = true → h (ends m).2 = h (ends m).1 := by
    intro m o
    have w : way n a b (crossName m) = 0 := by
      by_contra c
      obtain ⟨h1, h2, h3⟩ := crossed m c
      rw [closed m h1 h2 h3] at o
      exact Bool.false_ne_true o
    rw [step]
    simp only [q, Pi.add_apply, F.zero_of_open o, G.zero_of_open o, w, add_zero]
  have const : ∀ {u v}, (openGraph η).Reachable u v → h u = h v := by
    intro u v r
    replace r := (SimpleGraph.reachable_iff_reflTransGen _ _).mp r
    induction r with
    | refl => rfl
    | @tail x y _ hxy ih =>
      rw [ih]
      obtain ⟨m, o, e | e⟩ := adj_name hxy
      · have := opened m o; rw [e] at this; exact this.symm
      · have := opened m o; rw [e] at this; exact this
  have mem : ∀ {t : Bool} {x y : ℤ}, (ends (t, x, y)).1 ∈ square n ∨ (ends (t, x, y)).2 ∈ square n →
      edge (t, x, y) ∈ touch (square n) := by
    intro t x y h
    rcases h with h | h
    exacts [⟨_, Sym2.mem_mk_left _ _, h⟩, ⟨_, Sym2.mem_mk_right _ _, h⟩]
  -- it is constant on the left and on the right side of `S`
  have side : ∀ x : ℤ, (x = -n ∨ x = n) → ∀ y : ℤ, |y - 0| ≤ n → h (x, y) = h (x, 0) := by
    intro x hx
    have key : ∀ k : ℤ, |k - 0| ≤ n → |k + 1 - 0| ≤ n → h (x, k + 1) = h (x, k) := by
      intro k h1 h2
      rw [sub_zero, abs_le] at h1 h2
      refine (step (true, x, k)).trans ?_
      rw [inside _ (mem (.inl (by simp only [ends, square, mem_ofPred_eq, abs_le]; omega)))]
      simp only [way, across, down, crossName, Equiv.coe_fn_mk, Pi.add_apply, reduceCtorEq, false_and,
        true_and, ite_false, add_zero]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
      rfl
    exact Lattice.interval (f := fun y => h (x, y) = h (x, 0)) rfl fun k h1 h2 => by rw [key k h1 h2]
  -- and it does not change along the exits `l` and `r`
  have hl : h (-(n : ℤ), i) = h (-(n : ℤ) - 1, i) := by
    have := step (false, -(n : ℤ) - 1, i)
    rw [inside _ (mem (.inr (by simp only [ends, square, mem_ofPred_eq, abs_le]; omega)))] at this
    have z : way n a b (crossName (false, -(n : ℤ) - 1, i)) = 0 := by
      by_contra c; exact (crossed _ c).2.1 rfl
    rw [z, add_zero] at this
    simpa [ends] using this
  have hr : h ((n : ℤ) + 1, j) = h ((n : ℤ), j) := by
    have := step (false, (n : ℤ), j)
    rw [inside _ (mem (.inl (by simp only [ends, square, mem_ofPred_eq, abs_le]; omega)))] at this
    have z : way n a b (crossName (false, (n : ℤ), j)) = 0 := by
      by_contra c; exact (crossed _ c).2.2 rfl
    rw [z, add_zero] at this
    simpa [ends] using this
  -- along the row `y = 0` it changes once
  have row : ∀ k : ℕ, k ≤ 2 * n → h (-(n : ℤ) + k, 0) =
      h (-(n : ℤ), 0) + if (n : ℤ) < k then 1 else 0 := by
    intro k
    induction k with
    | zero => intro _; rw [ite_eq_right (by omega)]; simp
    | succ k ih =>
      intro hk
      have := step (false, -(n : ℤ) + k, 0)
      rw [inside _ (mem (.inl (by simp only [ends, square, mem_ofPred_eq, abs_le]; omega)))] at this
      simp only [ends, way, across, down, crossName, Equiv.coe_fn_mk, Pi.add_apply, reduceCtorEq,
        false_and, true_and, ite_false, zero_add, add_zero] at this
      rw [Nat.cast_succ, ← add_assoc, this, ih (by omega), add_assoc]
      congr 1
      split_ifs <;> first | omega | rfl
  intro r
  have e := const r
  have l0 := side (-(n : ℤ)) (.inl rfl) i (by rw [sub_zero, abs_le]; exact hi)
  have r0 := side (n : ℤ) (.inr rfl) j (by rw [sub_zero, abs_le]; exact hj)
  have m := row (2 * n) le_rfl
  rw [ite_eq_left (by push_cast; omega)] at m
  have : -(n : ℤ) + (2 * n : ℕ) = n := by push_cast; ring
  rw [this, ← r0, ← hr, ← e, ← hl, l0] at m
  revert m
  generalize h (-(n : ℤ), 0) = x; revert x; decide

end Arche.Lessons.Percolation.Separation

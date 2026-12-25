import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhoIsResponsible
universe u

/-!
Certificates for the drills of
`library/drills/dev.grp.order.algebraic-closure-operator.who-is-responsible.yaml`.
-/

/-! ### Which are algebraic? -/

/-- The three rules of a closure operator on `X`: `A ⊆ c(A)`; `A ⊆ B` gives `c(A) ⊆ c(B)`; and
`c(c(A)) = c(A)`. -/
def IsClosureOperator {X : Type*} (c : Set X → Set X) : Prop :=
  (∀ A, A ⊆ c A) ∧ (∀ A B, A ⊆ B → c A ⊆ c B) ∧ ∀ A, c (c A) = c A

/-- Each element of `c(A)` lies already in `c(F)` for some finite subset `F` of `A`. -/
def IsAlgebraic {X : Type*} (c : Set X → Set X) : Prop :=
  ∀ A, ∀ x ∈ c A, ∃ F ⊆ A, F.Finite ∧ x ∈ c F

/-- Option 0: all sums `x₁ + ⋯ + xₙ` of elements of `A`, in which an element may occur more than once.
The empty sum is `0`. -/
def sums (A : Set ℤ) : Set ℤ := {z | ∃ l : List ℤ, (∀ x ∈ l, x ∈ A) ∧ l.sum = z}

/-- Option 1: all numbers that are at most as large as some element of `A`. -/
def below (A : Set ℕ) : Set ℕ := {x | ∃ a ∈ A, x ≤ a}

/-- Option 2: all numbers that lie between two elements of `A`, these included. -/
def between (A : Set ℝ) : Set ℝ := {x | ∃ a ∈ A, ∃ b ∈ A, a ≤ x ∧ x ≤ b}

/-- Option 3: all numbers that are at most as large as every upper bound of `A`. -/
def belowBounds (A : Set ℝ) : Set ℝ := {x | ∀ u ∈ upperBounds A, x ≤ u}

/-- Option 4: `A` if `A` is finite, and `A ∪ {0}` otherwise. -/
def withZero (A : Set ℕ) : Set ℕ := {x | x ∈ A ∨ (A.Infinite ∧ x = 0)}

/-- The set of the numbers `1/2, 2/3, 3/4, …`. -/
def climbing : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ x = n / (n + 1)}

theorem sums_closure : IsClosureOperator sums := by
  refine ⟨fun A x hx => ⟨[x], by simpa using hx, by simp⟩,
    fun A B h x ⟨l, hl, e⟩ => ⟨l, fun y hy => h (hl y hy), e⟩, fun A => ?_⟩
  refine Set.Subset.antisymm ?_ fun x hx => ⟨[x], by simpa using hx, by simp⟩
  rintro _ ⟨l, hl, rfl⟩
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons y l ih =>
    obtain ⟨k, hk, ek⟩ := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    obtain ⟨m, hm, em⟩ := hl y List.mem_cons_self
    refine ⟨m ++ k, fun z hz => (List.mem_append.1 hz).elim (hm z) (hk z), ?_⟩
    rw [List.sum_append, ek, em, List.sum_cons]

theorem sums_algebraic : IsAlgebraic sums := fun _ _ ⟨l, hl, e⟩ =>
  ⟨{x | x ∈ l}, hl, l.finite_toSet, l, fun _ h => h, e⟩

theorem below_closure : IsClosureOperator below :=
  ⟨fun _ x hx => ⟨x, hx, le_rfl⟩, fun _ _ h _ ⟨a, ha, l⟩ => ⟨a, h ha, l⟩, fun _ =>
    Set.Subset.antisymm (fun _ ⟨_, ⟨a, ha, l⟩, k⟩ => ⟨a, ha, k.trans l⟩)
      fun x hx => ⟨x, hx, le_rfl⟩⟩

theorem between_closure : IsClosureOperator between :=
  ⟨fun _ x hx => ⟨x, hx, x, hx, le_rfl, le_rfl⟩,
    fun _ _ h _ ⟨a, ha, b, hb, l⟩ => ⟨a, h ha, b, h hb, l⟩, fun _ =>
    Set.Subset.antisymm
      (fun _ ⟨_, ⟨a, ha, _, _, l, _⟩, _, ⟨_, _, b, hb, _, l'⟩, k, k'⟩ =>
        ⟨a, ha, b, hb, l.trans k, k'.trans l'⟩)
      fun x hx => ⟨x, hx, x, hx, le_rfl, le_rfl⟩⟩

theorem belowBounds_closure : IsClosureOperator belowBounds :=
  ⟨fun _ _ hx _ hu => hu hx, fun _ _ h _ hx u hu => hx u fun _ hy => hu (h hy), fun _ =>
    Set.Subset.antisymm (fun _ hx u hu => hx u fun _ hy => hy u hu) fun _ hx _ hu => hu hx⟩

theorem withZero_finite {A : Set ℕ} (h : A.Finite) : withZero A = A :=
  Set.ext fun _ => ⟨fun hx => hx.resolve_right fun k => k.1 h, .inl⟩

theorem withZero_infinite {A : Set ℕ} (h : A.Infinite) : withZero A = A ∪ {0} :=
  Set.ext fun _ => or_congr_right ⟨fun k => k.2, fun k => ⟨h, k⟩⟩

theorem withZero_closure : IsClosureOperator withZero := by
  refine ⟨fun _ _ => .inl, fun A B h x hx => hx.imp (@h x) fun k => ⟨k.1.mono h, k.2⟩, fun A => ?_⟩
  by_cases h : A.Finite
  · rw [withZero_finite h, withZero_finite h]
  · rw [withZero_infinite h, withZero_infinite (Set.Infinite.mono Set.subset_union_left h),
      Set.union_assoc, Set.union_self]

/-- Each upper bound of `1/2, 2/3, 3/4, …` is at least `1`. -/
theorem one_le_bound {u : ℝ} (hu : u ∈ upperBounds climbing) : 1 ≤ u := by
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 h))
  have hm : (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1)) ≤ u := hu ⟨n + 1, by omega, rfl⟩
  have h1 : (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1)) = 1 - 1 / ((n : ℝ) + 1 + 1) := by
    push_cast
    field_simp
    ring
  have h2 : 1 / ((n : ℝ) + 1 + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem climbing_lt {x : ℝ} (hx : x ∈ climbing) : x < 1 := by
  obtain ⟨n, -, rfl⟩ := hx
  rw [div_lt_one (by positivity)]
  linarith

/-- For a finite subset the largest element is an upper bound smaller than `1`. -/
theorem one_notMem_finite {F : Set ℝ} (hF : F ⊆ climbing) (fF : F.Finite) : 1 ∉ belowBounds F := by
  intro h
  rcases F.eq_empty_or_nonempty with rfl | ne
  · linarith [h 0 (by simp)]
  · obtain ⟨m, hm, hmax⟩ := fF.exists_maximal ne
    exact absurd (h m fun y hy => (le_total y m).elim id fun k => hmax hy k)
      (not_le.2 (climbing_lt (hF hm)))

/-- Drill `dev.grp.order.algebraic-closure-operator.who-is-responsible/which-are-algebraic`. All five
are closure operators. Options 0, 1 and 2 are algebraic and options 3 and 4 are not.
In option 1 one element is enough and in option 2 two. In option 3 the number `1` belongs to the closure
of `1/2, 2/3, 3/4, …`, each upper bound being at least `1`, and to the closure of no finite subset; a
non-empty finite subset has a largest element, which is an upper bound smaller than `1`. In option 4 the
number `0` belongs to the closure of `{1, 2, 3, …}` and of no finite subset. -/
theorem which_are_algebraic :
    (IsClosureOperator sums ∧ IsClosureOperator below ∧ IsClosureOperator between ∧
      IsClosureOperator belowBounds ∧ IsClosureOperator withZero) ∧
    (IsAlgebraic sums ∧ IsAlgebraic below ∧ IsAlgebraic between ∧ ¬ IsAlgebraic belowBounds ∧
      ¬ IsAlgebraic withZero) ∧
    ((∀ A, A.Finite → withZero A = A) ∧ ∀ A, A.Infinite → withZero A = A ∪ {0}) ∧
    (∀ A, ∀ x ∈ below A, ∃ a ∈ A, x ∈ below {a}) ∧
    (∀ A, ∀ x ∈ between A, ∃ a ∈ A, ∃ b ∈ A, x ∈ between {a, b}) ∧
    ((∀ u ∈ upperBounds climbing, 1 ≤ u) ∧ 1 ∈ belowBounds climbing ∧
      (∀ F ⊆ climbing, F.Finite → 1 ∉ belowBounds F) ∧
      ∀ F ⊆ climbing, F.Finite → F.Nonempty → ∃ m ∈ F, m ∈ upperBounds F ∧ m < 1) ∧
    (0 ∈ withZero {n | 1 ≤ n} ∧ ∀ F ⊆ {n : ℕ | 1 ≤ n}, F.Finite → 0 ∉ withZero F) := by
  have one : ∀ A, ∀ x ∈ below A, ∃ a ∈ A, x ∈ below {a} :=
    fun A x ⟨a, ha, l⟩ => ⟨a, ha, a, rfl, l⟩
  have two : ∀ A, ∀ x ∈ between A, ∃ a ∈ A, ∃ b ∈ A, x ∈ between {a, b} :=
    fun A x ⟨a, ha, b, hb, l⟩ => ⟨a, ha, b, hb, a, .inl rfl, b, .inr rfl, l⟩
  have h3 : 1 ∈ belowBounds climbing := fun _ => one_le_bound
  have h4 : 0 ∈ withZero {n | 1 ≤ n} := .inr ⟨Set.Ici_infinite 1, rfl⟩
  have h4' : ∀ F ⊆ {n : ℕ | 1 ≤ n}, F.Finite → 0 ∉ withZero F := fun F hF fF h => by
    rw [withZero_finite fF] at h
    exact absurd (hF h) (by simp)
  refine ⟨⟨sums_closure, below_closure, between_closure, belowBounds_closure, withZero_closure⟩,
    ⟨sums_algebraic, fun A x hx => ?_, fun A x hx => ?_, fun h => ?_, fun h => ?_⟩,
    ⟨fun _ => withZero_finite, fun _ => withZero_infinite⟩, one, two,
    ⟨fun _ => one_le_bound, h3, fun F hF fF => one_notMem_finite hF fF, fun F hF fF ne => ?_⟩,
    h4, h4'⟩
  · obtain ⟨a, ha, h⟩ := one A x hx
    exact ⟨{a}, Set.singleton_subset_iff.2 ha, Set.finite_singleton a, h⟩
  · obtain ⟨a, ha, b, hb, h⟩ := two A x hx
    exact ⟨{a, b}, Set.pair_subset ha hb, Set.toFinite _, h⟩
  · obtain ⟨F, hF, fF, h1⟩ := h _ _ h3
    exact one_notMem_finite hF fF h1
  · obtain ⟨F, hF, fF, h1⟩ := h _ _ h4
    exact h4' F hF fF h1
  · obtain ⟨m, hm, hmax⟩ := fF.exists_maximal ne
    exact ⟨m, hm, fun y hy => (le_total y m).elim id fun k => hmax hy k, climbing_lt (hF hm)⟩

/-! ### How many points are enough? -/

section Caratheodory
variable (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- `k` points are always enough: if `x` lies in the smallest convex set that contains `A`, then it
lies in the smallest convex set around at most `k` points of `A`. -/
def Enough (k : ℕ) : Prop :=
  ∀ (A : Set E) (x : E), x ∈ convexHull ℝ A →
    ∃ t : Finset E, (t : Set E) ⊆ A ∧ t.card ≤ k ∧ x ∈ convexHull ℝ (t : Set E)

variable {E}

/-- Carathéodory: in dimension `d` there are `d + 1` points that are enough. -/
theorem enough_of_finrank [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d) :
    Enough E (d + 1) := by
  intro A x hx
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨t, htA, hind, hxt⟩ := hx
  refine ⟨t, htA, ?_, hxt⟩
  have := hind.card_le_finrank_succ
  have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → E)))
  rw [Fintype.card_coe] at this
  omega

/-- The middle of the corners lies in the smallest convex set around them. -/
theorem centroid_mem {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ E) :
    Finset.univ.centroid ℝ b ∈ convexHull ℝ (Set.range b) := by
  rw [Finset.centroid_def]
  refine affineCombination_mem_convexHull (fun i _ => ?_)
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)
  rw [Finset.centroidWeights_apply]
  positivity

/-- The middle of `d + 1` points in general position needs all of them. -/
theorem centroid_needs_all {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ E) (t : Finset E)
    (ht : (t : Set E) ⊆ Set.range b)
    (h : Finset.univ.centroid ℝ b ∈ convexHull ℝ (t : Set E)) : (t : Set E) = Set.range b := by
  refine Set.Subset.antisymm ht ?_
  rintro _ ⟨i, rfl⟩
  by_contra hi
  -- the other corners lie in the hyperplane where the coordinate of the corner `i` is `0`
  have hsub : (t : Set E) ⊆ b.coord i ⁻¹' {0} := by
    intro y hy
    obtain ⟨j, rfl⟩ := ht hy
    have hij : i ≠ j := fun e => hi (e ▸ hy)
    simp [b.coord_apply_ne hij]
  have h0 := convexHull_min hsub ((convex_singleton (0 : ℝ)).affine_preimage (b.coord i)) h
  rw [Set.mem_preimage, b.coord_apply_centroid (Finset.mem_univ i)] at h0
  simp at h0
  exact absurd h0 (by positivity)

/-- In dimension `d` the smallest number that is always enough is `d + 1`. -/
theorem least_enough [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d) :
    IsLeast {k | Enough E k} (d + 1) := by
  refine ⟨enough_of_finrank hd, fun k hk => ?_⟩
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (ι := Fin (d + 1)) (k := ℝ)
    (P := E) (by simp [hd])
  obtain ⟨t, htA, hcard, hxt⟩ := hk (Set.range b) (Finset.univ.centroid ℝ b)
    (centroid_mem b)
  have e := centroid_needs_all b t htA hxt
  have : (t : Set E).ncard = d + 1 := by
    rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ b.ind.injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Set.ncard_coe_finset] at this
  omega

end Caratheodory

/-- Drill `dev.grp.order.algebraic-closure-operator.who-is-responsible/how-many-are-enough`. The
smallest number of points that is always enough is `2` on a line, `3` in the plane and `4` in space, and
`d + 1` in every real vector space of dimension `d`. Also: on a line `x` lies between two points of `A`;
and the middle of `d + 1` points in general position in dimension `d` (a segment, a triangle, a
tetrahedron) lies in the smallest convex set around all these corners, but not in that around only some
of them. -/
theorem how_many_are_enough :
    (IsLeast {k | Enough (EuclideanSpace ℝ (Fin 1)) k} 2 ∧
      IsLeast {k | Enough (EuclideanSpace ℝ (Fin 2)) k} 3 ∧
      IsLeast {k | Enough (EuclideanSpace ℝ (Fin 3)) k} 4) ∧
    (∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (d : ℕ),
      Module.finrank ℝ E = d → IsLeast {k | Enough E k} (d + 1)) ∧
    (∀ (A : Set ℝ) (x : ℝ), x ∈ convexHull ℝ A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≤ x ∧ x ≤ b) ∧
    ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] (d : ℕ) (b : AffineBasis (Fin (d + 1)) ℝ E),
      Finset.univ.centroid ℝ b ∈ convexHull ℝ (Set.range b) ∧
      ∀ t : Finset E, (t : Set E) ⊆ Set.range b →
        Finset.univ.centroid ℝ b ∈ convexHull ℝ (t : Set E) → (t : Set E) = Set.range b := by
  refine ⟨⟨least_enough (by simp), least_enough (by simp), least_enough (by simp)⟩,
    fun E _ _ _ d hd => least_enough hd, fun A x => ⟨?_, ?_⟩, fun E _ _ d b =>
    ⟨centroid_mem b, centroid_needs_all b⟩⟩
  · intro hx
    refine convexHull_min (s := A) (t := between A) (between_closure.1 A) ?_ hx
    rw [convex_iff_ordConnected]
    refine ⟨fun y hy z hz w hw => ?_⟩
    obtain ⟨a, ha, -, -, l, -⟩ := hy
    obtain ⟨-, -, b, hb, -, l'⟩ := hz
    exact ⟨a, ha, b, hb, l.trans hw.1, hw.2.trans l'⟩
  · rintro ⟨a, ha, b, hb, l, l'⟩
    exact (convex_convexHull ℝ A).ordConnected.out (subset_convexHull ℝ A ha)
      (subset_convexHull ℝ A hb) ⟨l, l'⟩

/-! ### Count the closed sets -/

/-- The subset `C` is closed under the operation `s` with two places. -/
def ClosedUnder (s : Fin 4 → Fin 4 → Fin 4) (C : Finset (Fin 4)) : Prop := ∀ x ∈ C, ∀ y ∈ C, s x y ∈ C

instance (s : Fin 4 → Fin 4 → Fin 4) (C : Finset (Fin 4)) : Decidable (ClosedUnder s C) :=
  inferInstanceAs (Decidable (∀ x ∈ C, ∀ y ∈ C, s x y ∈ C))

/-- Drill `dev.grp.order.algebraic-closure-operator.who-is-responsible/count-the-closed-sets`. The
elements `1, 2, 3, 4` are written `0, 1, 2, 3`. If `s(1, 2) = 3` and `s(x, y) = x` at all other pairs,
then `14` of the `16` subsets are closed; a subset is not closed exactly if it contains `1` and `2` and
not `3`, and these are `{1, 2}` and `{1, 2, 4}`. If also `s(3, 4) = 1`, then `12` are closed, and `{3, 4}`
and `{2, 3, 4}` are lost as well. -/
theorem count_the_closed_sets :
    Fintype.card (Finset (Fin 4)) = 16 ∧
    (∀ s : Fin 4 → Fin 4 → Fin 4, s 0 1 = 2 → (∀ x y, (x, y) ≠ (0, 1) → s x y = x) →
      (Finset.univ.filter (ClosedUnder s)).card = 14 ∧
      (∀ C, ¬ ClosedUnder s C ↔ 0 ∈ C ∧ 1 ∈ C ∧ 2 ∉ C) ∧
      ∀ C, ¬ ClosedUnder s C ↔ C = {0, 1} ∨ C = {0, 1, 3}) ∧
    ∀ s : Fin 4 → Fin 4 → Fin 4, s 0 1 = 2 → s 2 3 = 0 →
      (∀ x y, (x, y) ≠ (0, 1) → (x, y) ≠ (2, 3) → s x y = x) →
      (Finset.univ.filter (ClosedUnder s)).card = 12 ∧
      (∀ C, ¬ ClosedUnder s C ↔ (0 ∈ C ∧ 1 ∈ C ∧ 2 ∉ C) ∨ (2 ∈ C ∧ 3 ∈ C ∧ 0 ∉ C)) ∧
      ∀ C, ¬ ClosedUnder s C ↔ C = {0, 1} ∨ C = {0, 1, 3} ∨ C = {2, 3} ∨ C = {1, 2, 3} := by
  refine ⟨by decide, fun s h1 h => ?_, fun s h1 h2 h => ?_⟩
  · obtain rfl : s = fun x y => if (x, y) = (0, 1) then 2 else x := by
      funext x y
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact h1
      · exact h x y e
    exact ⟨by decide, by decide, by decide⟩
  · obtain rfl : s = fun x y => if (x, y) = (0, 1) then 2 else if (x, y) = (2, 3) then 0 else x := by
      funext x y
      split_ifs with e e'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact h1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        exact h2
      · exact h x y e e'
    exact ⟨by decide, by decide, by decide⟩

/-! ### Something out of nothing -/

/-- The subset `C` of `{1, 2, 3}` is closed under all operations of a family. The operation `i` has
`n i` places. -/
def ClosedUnderAll {I : Type*} {n : I → ℕ} (op : ∀ i, (Fin (n i) → Fin 3) → Fin 3)
    (C : Set (Fin 3)) : Prop :=
  ∀ i a, (∀ j, a j ∈ C) → op i a ∈ C

/-- Drill `dev.grp.order.algebraic-closure-operator.who-is-responsible/something-out-of-nothing`. The
elements `1, 2, 3` are written `0, 1, 2`. The answer is no: for no family of operations, each with at
least one place, are the closed sets exactly those that contain `1`. For the empty set is closed under all
such operations, and it does not contain `1`. With the one operation without places whose value is `1`
the closed sets are exactly those that contain `1`. -/
theorem something_out_of_nothing :
    (∀ (I : Type u) (n : I → ℕ) (op : ∀ i, (Fin (n i) → Fin 3) → Fin 3), (∀ i, 1 ≤ n i) →
      ¬ ∀ C, ClosedUnderAll op C ↔ 0 ∈ C) ∧
    (∀ (I : Type u) (n : I → ℕ) (op : ∀ i, (Fin (n i) → Fin 3) → Fin 3), (∀ i, 1 ≤ n i) →
      ClosedUnderAll op ∅) ∧
    (0 : Fin 3) ∉ (∅ : Set (Fin 3)) ∧
    ∀ C, ClosedUnderAll (I := Unit) (n := fun _ => 0) (fun _ _ => 0) C ↔ 0 ∈ C :=
  ⟨fun _ _ _ h k => (k ∅).1 fun i _ ha => (ha ⟨0, h i⟩).elim,
    fun _ _ _ h i _ ha => (ha ⟨0, h i⟩).elim, id,
    fun _ => ⟨fun h => h () Fin.elim0 fun j => j.elim0, fun h _ _ _ => h⟩⟩

/-! ### Two moduli -/

/-- The number `a` can be changed into `b` by adding or subtracting `m`, and by adding or subtracting
`n`, as often as one likes. -/
def Reach (m n : ℤ) : ℤ → ℤ → Prop :=
  Relation.ReflTransGen fun x y => y = x + m ∨ y = x - m ∨ y = x + n ∨ y = x - n

theorem reach_mul {m n c : ℤ} (hc : ∀ x, Reach m n x (x + c)) (hc' : ∀ x, Reach m n x (x - c))
    (x k : ℤ) : Reach m n x (x + k * c) := by
  induction k using Int.induction_on with
  | zero =>
    rw [zero_mul, add_zero]
    exact .refl
  | succ k ih =>
    have := ih.trans (hc _)
    rwa [show x + (k : ℤ) * c + c = x + ((k : ℤ) + 1) * c by ring] at this
  | pred k ih =>
    have := ih.trans (hc' _)
    rwa [show x + -(k : ℤ) * c - c = x + (-(k : ℤ) - 1) * c by ring] at this

/-- Two numbers can be changed into each other exactly if they have the same remainder modulo the
greatest common divisor. -/
theorem reach_iff (m n a b : ℤ) : Reach m n a b ↔ a % (Int.gcd m n : ℤ) = b % (Int.gcd m n : ℤ) := by
  have hm : (Int.gcd m n : ℤ) ∣ m := Int.gcd_dvd_left ..
  have hn : (Int.gcd m n : ℤ) ∣ n := Int.gcd_dvd_right ..
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ s ih =>
      refine ih.trans (Int.modEq_iff_dvd.2 ?_)
      rcases s with rfl | rfl | rfl | rfl
      · simpa using hm
      · simpa using (dvd_neg.2 hm)
      · simpa using hn
      · simpa using (dvd_neg.2 hn)
  · intro h
    obtain ⟨k, hk⟩ := Int.ModEq.dvd h
    have e : b = a + (k * Int.gcdA m n) * m + (k * Int.gcdB m n) * n := by
      have := Int.gcd_eq_gcd_ab m n
      linear_combination hk + k * this
    rw [e]
    exact (reach_mul (fun x => .single (.inl rfl)) (fun x => .single (.inr (.inl rfl))) a _).trans
      (reach_mul (fun x => .single (.inr (.inr (.inl rfl))))
        (fun x => .single (.inr (.inr (.inr rfl)))) _ _)

/-- Only one `d ≥ 1` gives the same remainders as the greatest common divisor. -/
theorem modulus_iff {m n : ℤ} {g : ℕ} (hg : Int.gcd m n = g) (d : ℕ) :
    (∀ a b : ℤ, Reach m n a b ↔ a % (d : ℤ) = b % (d : ℤ)) ↔ d = g := by
  subst hg
  constructor
  · intro h
    have h1 : (d : ℤ) ∣ (Int.gcd m n : ℤ) :=
      Int.dvd_of_emod_eq_zero (((h _ 0).1 ((reach_iff m n _ 0).2 (by simp))).trans (by simp))
    have h2 : (Int.gcd m n : ℤ) ∣ (d : ℤ) :=
      Int.dvd_of_emod_eq_zero (((reach_iff m n _ 0).1 ((h _ 0).2 (by simp))).trans (by simp))
    exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 h1) (Int.natCast_dvd_natCast.1 h2)
  · rintro rfl a b
    exact reach_iff m n a b

/-- Drill `dev.grp.order.algebraic-closure-operator.who-is-responsible/two-moduli`. The three numbers
`d` are `6`, `5` and `1`, and no other `d ≥ 1` is right. For any `m` and `n` two whole numbers can be
changed into each other exactly if they have the same remainder modulo the greatest common divisor. Each
step changes the number by a multiple of it. -/
theorem two_moduli :
    (∀ d : ℕ, 1 ≤ d →
      ((∀ a b : ℤ, Reach 12 18 a b ↔ a % (d : ℤ) = b % (d : ℤ)) ↔ d = 6) ∧
      ((∀ a b : ℤ, Reach 10 15 a b ↔ a % (d : ℤ) = b % (d : ℤ)) ↔ d = 5) ∧
      ((∀ a b : ℤ, Reach 8 9 a b ↔ a % (d : ℤ) = b % (d : ℤ)) ↔ d = 1)) ∧
    (∀ m n a b : ℤ, Reach m n a b ↔ a % (Int.gcd m n : ℤ) = b % (Int.gcd m n : ℤ)) ∧
    (∀ m n : ℤ, (Int.gcd m n : ℤ) ∣ m ∧ (Int.gcd m n : ℤ) ∣ n) ∧
    ((18 - 12 : ℤ) = 6 ∧ (15 - 10 : ℤ) = 5 ∧ (9 - 8 : ℤ) = 1) :=
  ⟨fun d _ => ⟨modulus_iff (by decide) d, modulus_iff (by decide) d, modulus_iff (by decide) d⟩,
    reach_iff, fun _ _ => ⟨Int.gcd_dvd_left .., Int.gcd_dvd_right ..⟩, by norm_num⟩

/-! ### How long is the chain? -/

/-- The equivalence relation with the classes `{1, 2}`, `{3, 4}`, `{5, 6}`, which are written `{0, 1}`,
`{2, 3}`, `{4, 5}`. -/
def one (x y : Fin 6) : Prop := x.val / 2 = y.val / 2

/-- The equivalence relation with the classes `{1}`, `{2, 3}`, `{4, 5}`, `{6}`, which are written `{0}`,
`{1, 2}`, `{3, 4}`, `{5}`. -/
def other (x y : Fin 6) : Prop := (x.val + 1) / 2 = (y.val + 1) / 2

instance (x y : Fin 6) : Decidable (one x y) := inferInstanceAs (Decidable (_ = _))
instance (x y : Fin 6) : Decidable (other x y) := inferInstanceAs (Decidable (_ = _))

/-- There is a chain with `k` steps from `a` to `b`. Each step goes to an element that is related to the
last one by one of the two relations. -/
def Chain (a b : Fin 6) (k : ℕ) : Prop :=
  ∃ c : ℕ → Fin 6, c 0 = a ∧ c k = b ∧ ∀ j < k, one (c j) (c (j + 1)) ∨ other (c j) (c (j + 1))

/-- After `k` steps one is at most `k` places further. -/
theorem chain_bound {a b : Fin 6} {k : ℕ} (h : Chain a b k) : b.val ≤ a.val + k := by
  obtain ⟨c, rfl, rfl, h⟩ := h
  have key : ∀ j ≤ k, (c j).val ≤ (c 0).val + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := h j (by omega)
      unfold one other at h2
      omega
  exact key k le_rfl

/-- Drill `dev.grp.order.algebraic-closure-operator.who-is-responsible/how-long-is-the-chain`. The
elements `1, …, 6` are written `0, …, 5`. Both relations are equivalence relations with the classes that
the drill names. The shortest chain from `1` to `6` has `5` steps and the shortest one from `2` to `5` has
`3`. Two different elements are related by one of the two exactly if they are neighbours, and from `1` one
can only go to `2`. Every equivalence relation that contains both relates all six elements. -/
theorem how_long_is_the_chain :
    (Equivalence one ∧ Equivalence other ∧
      (∀ x y, one x y ↔ ∃ K ∈ ({{0, 1}, {2, 3}, {4, 5}} : Finset (Finset (Fin 6))), x ∈ K ∧ y ∈ K) ∧
      ∀ x y, other x y ↔
        ∃ K ∈ ({{0}, {1, 2}, {3, 4}, {5}} : Finset (Finset (Fin 6))), x ∈ K ∧ y ∈ K) ∧
    IsLeast {k | Chain 0 5 k} 5 ∧ IsLeast {k | Chain 1 4 k} 3 ∧
    (∀ x y, x ≠ y → (one x y ∨ other x y ↔ x.val + 1 = y.val ∨ y.val + 1 = x.val)) ∧
    (∀ y, y ≠ 0 → (one 0 y ∨ other 0 y ↔ y = 1)) ∧
    ∀ R : Fin 6 → Fin 6 → Prop, Equivalence R → (∀ x y, one x y → R x y) →
      (∀ x y, other x y → R x y) → ∀ x y, R x y := by
  refine ⟨⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, by decide,
    by decide⟩, ⟨⟨![0, 1, 2, 3, 4, 5] ∘ Fin.ofNat 6, rfl, rfl, by decide⟩, fun k hk => ?_⟩,
    ⟨⟨![1, 2, 3, 4, 4, 4] ∘ Fin.ofNat 6, rfl, rfl, by decide⟩, fun k hk => ?_⟩, by decide, by decide,
    fun R hR h1 h2 => ?_⟩
  · simpa using chain_bound hk
  · have : (4 : ℕ) ≤ 1 + k := chain_bound hk
    omega
  · have all : ∀ y, R 0 y := by
      have a1 : R 0 1 := h1 _ _ (by decide)
      have a2 : R 0 2 := hR.trans a1 (h2 _ _ (by decide))
      have a3 : R 0 3 := hR.trans a2 (h1 _ _ (by decide))
      have a4 : R 0 4 := hR.trans a3 (h2 _ _ (by decide))
      have a5 : R 0 5 := hR.trans a4 (h1 _ _ (by decide))
      intro y
      fin_cases y
      exacts [hR.refl 0, a1, a2, a3, a4, a5]
    exact fun x y => hR.trans (hR.symm (all x)) (all y)

end Arche.Drills.Items.WhoIsResponsible

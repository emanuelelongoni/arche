import Arche.Developments.RubberBand.Claim2
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.RubberBand.Claim4

/-!
Certificate for the claim `m4` of `dev.grp.order.closure-operator.rubber-band`. The plane is `ℝ × ℝ`,
and "bounded" is boundedness in it. A relation on `S` is a subset `R` of `S × S`, and
`(x, y) ∈ R` says that `x` is related to `y`.
-/

/-- The convex subsets of the plane. -/
def convexSets : Set (Set (ℝ × ℝ)) := {C | Convex ℝ C}

/-- The bounded convex subsets of the plane, together with the whole plane. -/
def boundedConvexOrAll : Set (Set (ℝ × ℝ)) :=
  {C | (Convex ℝ C ∧ Bornology.IsBounded C) ∨ C = Set.univ}

/-- The subsets of the natural numbers that are finite or everything. -/
def finiteOrAll : Set (Set ℕ) := {A | A.Finite ∨ A = Set.univ}

/-- The transitive relations on `S`. -/
def transitive (S : Type*) : Set (Set (S × S)) :=
  {R | ∀ x y z, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R}

/-- The open subsets of the line: around each of their points they contain an open interval. -/
def openSets : Set (Set ℝ) := {U | ∀ x ∈ U, ∃ a b, a < x ∧ x < b ∧ Set.Ioo a b ⊆ U}

/-- The partial orders on `S`: reflexive, transitive, and no two different elements are related in both
directions. -/
def orders (S : Type*) : Set (Set (S × S)) :=
  {R | (∀ x, (x, x) ∈ R) ∧ (∀ x y z, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R) ∧
    ∀ x y, (x, y) ∈ R → (y, x) ∈ R → x = y}

/-- The whole set belongs to the family, and so do all intersections of members. -/
def InterClosed {X : Type*} (F : Set (Set X)) : Prop :=
  Set.univ ∈ F ∧ ∀ T : Set (Set X), T ⊆ F → ⋂₀ T ∈ F

/-- Around every subset there is a smallest member. -/
def HasSmallest {X : Type*} (F : Set (Set X)) : Prop := ∀ A, ∃ M, IsSmallestAround F A M

theorem InterClosed.hasSmallest {X : Type*} {F : Set (Set X)} (h : InterClosed F) :
    HasSmallest F :=
  fun A => ⟨_, Claim2.smallest_of_inter h.1 (fun T hT _ => h.2 T hT) A⟩

theorem convex_closed : InterClosed convexSets :=
  ⟨convex_univ, fun _ hT => convex_sInter fun _ hC => hT hC⟩

theorem boundedConvex_closed : InterClosed boundedConvexOrAll := by
  refine ⟨.inr rfl, fun T hT => ?_⟩
  by_cases h : ∃ C ∈ T, Bornology.IsBounded C
  · obtain ⟨C, hC, hb⟩ := h
    refine .inl ⟨convex_sInter fun D hD => ?_, hb.subset (Set.sInter_subset_of_mem hC)⟩
    rcases hT hD with h | rfl
    · exact h.1
    · exact convex_univ
  · push Not at h
    exact .inr (Set.sInter_eq_univ.2 fun C hC => (hT hC).resolve_left fun k => h C hC k.2)

theorem finite_closed : InterClosed finiteOrAll := by
  refine ⟨.inr rfl, fun T hT => ?_⟩
  by_cases h : ∃ A ∈ T, A.Finite
  · obtain ⟨A, hA, hf⟩ := h
    exact .inl (hf.subset (Set.sInter_subset_of_mem hA))
  · push Not at h
    exact .inr (Set.sInter_eq_univ.2 fun A hA => (hT hA).resolve_left (h A hA))

theorem transitive_closed (S : Type*) : InterClosed (transitive S) :=
  ⟨fun _ _ _ _ _ => trivial,
    fun _ hT x y z h k R hR => hT hR x y z (h R hR) (k R hR)⟩

/-- The interval from `-1/n` to `1/n`, for `n ≥ 1`. -/
noncomputable def interval (n : ℕ) : Set ℝ := Set.Ioo (-(1 / n)) (1 / n)

theorem Ioo_open (a b : ℝ) : Set.Ioo a b ∈ openSets := fun _ hx => ⟨a, b, hx.1, hx.2, subset_rfl⟩

/-- The intersection of these intervals is `{0}`. -/
theorem inter_intervals : ⋂₀ {I | ∃ n : ℕ, 1 ≤ n ∧ I = interval n} = {0} := by
  ext x
  constructor
  · intro h
    by_contra hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
    have := h _ ⟨n + 1, by omega, rfl⟩
    have h2 : |x| < 1 / ((n + 1 : ℕ) : ℝ) := abs_lt.2 this
    push_cast at h2
    exact lt_asymm h2 hn
  · rintro rfl _ ⟨n, hn, rfl⟩
    have : (0 : ℝ) < 1 / n := by positivity
    exact ⟨neg_lt_zero.2 this, this⟩

/-- `{0}` is not open. -/
theorem zero_not_open : ({0} : Set ℝ) ∉ openSets := by
  intro h
  obtain ⟨a, b, ha, hb, hs⟩ := h 0 rfl
  have : b / 2 ∈ ({0} : Set ℝ) := hs ⟨by linarith, by linarith⟩
  have : b / 2 = 0 := this
  linarith

/-- There is no smallest open set around `{0}`. -/
theorem no_smallest_open : ¬ ∃ M, IsSmallestAround openSets {0} M := by
  rintro ⟨M, hM, h0, h⟩
  have : M = {0} := by
    refine Set.Subset.antisymm ?_ h0
    rw [← inter_intervals]
    rintro x hx _ ⟨n, hn, rfl⟩
    refine h _ (Ioo_open _ _) ?_ hx
    rw [← inter_intervals]
    exact Set.sInter_subset_of_mem ⟨n, hn, rfl⟩
  exact zero_not_open (this ▸ hM)

/-- Claim m4. The convex subsets of the plane, the bounded convex subsets of the plane together with the
whole plane, the subsets of `ℕ` that are finite or `ℕ`, and the transitive relations on any set `S` contain
the whole set and all intersections of members, and so they have a smallest member around every subset.
The intersection of the open intervals from `-1/n` to `1/n`, `n ≥ 1`, is `{0}`; this is not open, and there is
no smallest open set around `{0}`. The open sets are those of the usual topology of the line.
If `S` has two different elements, then `S × S` is not a partial order, and there is no smallest partial
order around every subset. No partial order contains `(x, y)` and `(y, x)` with `x ≠ y`, and the
intersection of a nonempty family of partial orders on `S` is a partial order. -/
theorem certificate :
    (InterClosed convexSets ∧ HasSmallest convexSets) ∧
    (InterClosed boundedConvexOrAll ∧ HasSmallest boundedConvexOrAll) ∧
    (InterClosed finiteOrAll ∧ HasSmallest finiteOrAll) ∧
    (∀ S : Type*, InterClosed (transitive S) ∧ HasSmallest (transitive S)) ∧
    ((∀ n, interval n ∈ openSets) ∧ ⋂₀ {I | ∃ n : ℕ, 1 ≤ n ∧ I = interval n} = {0} ∧
      ({0} : Set ℝ) ∉ openSets ∧ (¬ ∃ M, IsSmallestAround openSets {0} M) ∧
      (∀ U, U ∈ openSets ↔ IsOpen U)) ∧
    (∀ S : Type*,
      (Nontrivial S → Set.univ ∉ orders S ∧ ¬ HasSmallest (orders S)) ∧
      (∀ x y : S, x ≠ y → ¬ ∃ R ∈ orders S, (x, y) ∈ R ∧ (y, x) ∈ R) ∧
      (∀ T : Set (Set (S × S)), T ⊆ orders S → T.Nonempty → ⋂₀ T ∈ orders S)) := by
  refine ⟨⟨convex_closed, convex_closed.hasSmallest⟩,
    ⟨boundedConvex_closed, boundedConvex_closed.hasSmallest⟩, ⟨finite_closed, finite_closed.hasSmallest⟩,
    fun S => ⟨transitive_closed S, (transitive_closed S).hasSmallest⟩,
    ⟨fun n => Ioo_open _ _, inter_intervals, zero_not_open, no_smallest_open, fun U => ?_⟩,
    fun S => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    refine forall₂_congr fun x _ => ?_
    rw [mem_nhds_iff_exists_Ioo_subset]
    exact exists₂_congr fun a b => by rw [Set.mem_Ioo, and_assoc]
  · have anti : ∀ x y : S, x ≠ y → ¬ ∃ R ∈ orders S, (x, y) ∈ R ∧ (y, x) ∈ R :=
      fun x y hne ⟨R, hR, h, k⟩ => hne (hR.2.2 x y h k)
    refine ⟨fun ⟨x, y, hne⟩ => ⟨fun h => anti x y hne ⟨_, h, trivial, trivial⟩, fun h => ?_⟩, anti,
      fun T hT ⟨R, hR⟩ => ⟨fun x Q hQ => (hT hQ).1 x,
        fun x y z h k Q hQ => (hT hQ).2.1 x y z (h Q hQ) (k Q hQ),
        fun x y h k => (hT hR).2.2 x y (h R hR) (k R hR)⟩⟩
    obtain ⟨M, hM, hA, -⟩ := h Set.univ
    exact anti x y hne ⟨M, hM, hA trivial, hA trivial⟩

end Arche.Developments.RubberBand.Claim4

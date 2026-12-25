import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic

set_option autoImplicit false

open Set

namespace Arche.Developments.CountableLists

/-!
Certificate for the claim `m1` of `dev.top.base.construct.countable-lists`, stated in the opening,
in "A list of points" and in its pause. The first part of the file defines what the other claims and
the drills of the same reading also use: bases, local bases, and the dust.
-/

section Definitions
variable {X : Type*} [TopologicalSpace X]

/-- A base: a family of open sets such that for every open `U` and every `x` in `U` some member `V`
satisfies `x ∈ V ⊆ U`. -/
def IsBase (B : Set (Set X)) : Prop :=
  (∀ V ∈ B, IsOpen V) ∧ ∀ U, IsOpen U → ∀ x ∈ U, ∃ V ∈ B, x ∈ V ∧ V ⊆ U

/-- A local base at `p`: a family of open sets that contain `p`, such that every open set that
contains `p` contains a member. -/
def IsLocalBase (p : X) (L : Set (Set X)) : Prop :=
  (∀ V ∈ L, IsOpen V ∧ p ∈ V) ∧ ∀ U, IsOpen U → p ∈ U → ∃ V ∈ L, V ⊆ U

/-- The definition of the text and the one of Mathlib agree. -/
theorem isBase_iff (B : Set (Set X)) : IsBase B ↔ TopologicalSpace.IsTopologicalBasis B :=
  ⟨fun h => TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds h.1
      fun x U hx hU => h.2 U hU x hx,
    fun h => ⟨fun _ hV => h.isOpen hV, fun _ hU _ hx => h.exists_subset_of_mem_open hx hU⟩⟩

/-- The members of a countable base that contain `p` are a countable local base at `p`. -/
theorem IsBase.localBase {B : Set (Set X)} (h : IsBase B) (p : X) :
    IsLocalBase p {V ∈ B | p ∈ V} :=
  ⟨fun V hV => ⟨h.1 V hV.1, hV.2⟩, fun U hU hp =>
    let ⟨V, hV, hpV, hVU⟩ := h.2 U hU p hp
    ⟨V, ⟨hV, hpV⟩, hVU⟩⟩

/-- An open set that contains `x` and lies in every open set that contains `x` belongs to every
base. -/
theorem IsBase.mem_of_smallest {B : Set (Set X)} (h : IsBase B) {x : X} {M : Set X}
    (hM : IsOpen M) (hx : x ∈ M) (small : ∀ U, IsOpen U → x ∈ U → M ⊆ U) : M ∈ B := by
  obtain ⟨V, hV, hxV, hVM⟩ := h.2 M hM x hx
  rwa [← hVM.antisymm (small V (h.1 V hV) hxV)]

end Definitions

/-- The dust: the points are the real numbers. -/
def Dust : Type := ℝ

open scoped Classical in
/-- Any two different grains of the dust have the distance 1. -/
noncomputable instance : MetricSpace Dust where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by simp [eq_comm]
  dist_triangle x y z := by
    split_ifs <;> simp_all
  eq_of_dist_eq_zero {x y} h := by
    by_contra k
    simp [k] at h

theorem dust_dist_ne {x y : Dust} (h : x ≠ y) : dist x y = 1 := ite_eq_right h

theorem dust_ball (x : Dust) : Metric.ball x 1 = {x} := by
  ext y
  constructor
  · intro h
    by_contra k
    exact absurd (Metric.mem_ball.1 h) (by rw [dust_dist_ne k]; exact lt_irrefl _)
  · rintro rfl
    exact Metric.mem_ball_self one_pos

theorem dust_singleton_open (x : Dust) : IsOpen ({x} : Set Dust) :=
  dust_ball x ▸ Metric.isOpen_ball

instance : DiscreteTopology Dust := discreteTopology_iff_isOpen_singleton.2 dust_singleton_open

theorem dust_not_countable : ¬ (univ : Set Dust).Countable := Cardinal.not_countable_real

theorem dust_dense {D : Set Dust} (hD : Dense D) : D = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨y, rfl, hy⟩ := dense_iff_inter_open.1 hD {x} (dust_singleton_open x) ⟨x, rfl⟩
  exact hy

/-- Every base of the dust contains every `{x}`. -/
theorem dust_base {B : Set (Set Dust)} (hB : IsBase B) (x : Dust) : {x} ∈ B :=
  hB.mem_of_smallest (dust_singleton_open x) rfl fun _ _ h => singleton_subset_iff.2 h

theorem dust_no_countable_base {B : Set (Set Dust)} (hB : IsBase B) : ¬ B.Countable := fun h =>
  dust_not_countable <| (h.preimage (f := fun x : Dust => ({x} : Set Dust))
    singleton_injective).mono fun x _ => dust_base hB x

namespace Claim1

/-- The space `S` with the points 0 and 1. -/
def Two : Type := Fin 2

instance : OfNat Two 0 := ⟨(0 : Fin 2)⟩
instance : OfNat Two 1 := ⟨(1 : Fin 2)⟩

theorem two_cases (x : Two) : x = 0 ∨ x = 1 := by
  revert x
  change ∀ x : Fin 2, x = 0 ∨ x = 1
  decide

theorem two_ne : (0 : Two) ≠ 1 := by
  change (0 : Fin 2) ≠ 1
  decide

/-- A set is one of the three exactly if it contains 1 when it contains 0. -/
theorem two_iff (U : Set Two) : (U = ∅ ∨ U = {1} ∨ U = univ) ↔ (0 ∈ U → 1 ∈ U) := by
  constructor
  · rintro (rfl | rfl | rfl) h
    · exact h.elim
    · rfl
    · trivial
  · intro h
    by_cases h1 : (1 : Two) ∈ U
    · by_cases h0 : (0 : Two) ∈ U
      · exact .inr (.inr (eq_univ_of_forall fun x => by rcases two_cases x with rfl | rfl <;> assumption))
      · refine .inr (.inl (ext fun x => ?_))
        rcases two_cases x with rfl | rfl
        · exact ⟨fun k => (h0 k).elim, fun k => (two_ne k).elim⟩
        · exact ⟨fun _ => rfl, fun _ => h1⟩
    · refine .inl (eq_empty_of_forall_notMem fun x hx => ?_)
      rcases two_cases x with rfl | rfl
      · exact h1 (h hx)
      · exact h1 hx

/-- The open sets of `S` are `∅`, `{1}` and `S`. -/
instance : TopologicalSpace Two where
  IsOpen U := U = ∅ ∨ U = {1} ∨ U = univ
  isOpen_univ := .inr (.inr rfl)
  isOpen_inter U V hU hV := by
    rw [two_iff] at *
    exact fun h => ⟨hU h.1, hV h.2⟩
  isOpen_sUnion F hF := by
    rw [two_iff]
    rintro ⟨U, hU, h⟩
    exact ⟨U, hU, (two_iff U).1 (hF U hU) h⟩

theorem open_ne {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : IsOpen {x | f x ≠ g x} := isOpen_ne_fun hf hg

/-- As in the text: a non-empty open set of differences would contain a point of `D`. -/
theorem agree {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, f x = g x) : f = g := by
  by_contra k
  obtain ⟨x, hx⟩ := Function.ne_iff.1 k
  obtain ⟨y, hy, hyD⟩ := dense_iff_inter_open.1 hD _ (open_ne hf hg) ⟨x, hx⟩
  exact hy (h y hyD)

/-- The claim `m1`. -/
theorem certificate :
    -- no sequence of real numbers contains every real number
    (∀ x : ℕ → ℝ, ∃ y, ∀ n, x n ≠ y) ∧
    -- the points where two continuous functions differ form an open set; if the functions agree on
    -- a dense set, they are equal
    (∀ (X : Type*) [TopologicalSpace X] (f g : X → ℝ), Continuous f → Continuous g →
      IsOpen {x | f x ≠ g x} ∧ ∀ D : Set X, Dense D → (∀ x ∈ D, f x = g x) → f = g) ∧
    -- a continuous function on the line is determined by its values at the rational numbers
    (∀ f g : ℝ → ℝ, Continuous f → Continuous g → (∀ q : ℚ, f q = g q) → f = g) ∧
    -- the dust: any two different points have the distance 1; every map to any space is continuous
    ((∀ x y : Dust, x ≠ y → dist x y = 1) ∧
      (∀ (Y : Type*) [TopologicalSpace Y] (f : Dust → Y), Continuous f) ∧
      -- no countable set of points determines the continuous functions
      (∀ C : Set Dust, C.Countable → ∃ f g : Dust → ℝ,
        Continuous f ∧ Continuous g ∧ (∀ x ∈ C, f x = g x) ∧ f ≠ g) ∧
      -- the only dense set is the whole
      ∀ D : Set Dust, Dense D ↔ D = univ) ∧
    -- the space `S` with the open sets `∅`, `{1}`, `S`
    ((∀ x : Two, x = 0 ∨ x = 1) ∧ (0 : Two) ≠ 1 ∧
      (∀ U : Set Two, IsOpen U ↔ U = ∅ ∨ U = {1} ∨ U = univ) ∧
      Dense ({1} : Set Two) ∧
      Continuous (fun x : Two => x) ∧ Continuous (fun _ : Two => (1 : Two)) ∧
      (∀ x ∈ ({1} : Set Two), (fun x : Two => x) x = (fun _ => 1) x) ∧
      (fun x : Two => x) ≠ (fun _ => 1) ∧
      {x : Two | x ≠ 1} = {0} ∧ ¬ IsOpen ({0} : Set Two)) := by
  refine ⟨fun x => ?_, fun X _ f g hf hg => ⟨open_ne hf hg, fun D hD h => agree hf hg hD h⟩,
    fun f g hf hg h => agree hf hg Rat.denseRange_cast (by rintro _ ⟨q, rfl⟩; exact h q),
    ⟨fun x y h => dust_dist_ne h, fun Y _ f => continuous_of_discreteTopology, fun C hC => ?_,
      fun D => ⟨dust_dense, fun h => h ▸ dense_univ⟩⟩,
    two_cases, two_ne, fun U => Iff.rfl, ?_, continuous_id, continuous_const, fun x hx => hx,
    fun h => two_ne (congrFun h 0), ?_, ?_⟩
  · by_contra k
    push Not at k
    exact Cardinal.not_countable_real ((countable_range x).mono fun y _ => k y)
  · obtain ⟨p, hp⟩ : ∃ p, p ∉ C := by
      by_contra k
      push Not at k
      exact dust_not_countable (hC.mono fun x _ => k x)
    classical
    refine ⟨fun _ => 0, fun x => if x = p then 1 else 0, continuous_const,
      continuous_of_discreteTopology, fun x hx => ?_, fun h => ?_⟩
    · have : x ≠ p := fun e => hp (e ▸ hx)
      simp [this]
    · simpa using congrFun h p
  · refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ⟨1, ?_, rfl⟩
    rcases two_cases x with rfl | rfl
    · exact (two_iff U).1 hU hx
    · exact hx
  · ext x
    rcases two_cases x with rfl | rfl
    · exact ⟨fun _ => rfl, fun _ => two_ne⟩
    · exact ⟨fun h => (h rfl).elim, fun h => (two_ne h.symm).elim⟩
  · intro h
    exact two_ne.symm ((two_iff _).1 h rfl)

end Claim1

end Arche.Developments.CountableLists

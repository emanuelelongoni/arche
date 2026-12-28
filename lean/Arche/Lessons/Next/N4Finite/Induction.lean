import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
Induction on a compact space: what passes to subsets and to unions of two sets, and holds near each
point of a compact set, holds for the whole set. An example of a covering of the unit interval, the
Lebesgue number proved by this induction, and a problem about it.
-/

namespace Arche.Lessons.Next.N4Finite.Induction
set_option linter.dupNamespace false
open Set Metric Filter

/-- An ideal of subsets of `X`: it contains the empty set, the subsets of its members, and the union
of any two members. -/
structure IsIdeal {X : Type*} (P : Set (Set X)) : Prop where
  empty : ∅ ∈ P
  subset : ∀ {A B : Set X}, B ∈ P → A ⊆ B → A ∈ P
  union : ∀ {A B : Set X}, A ∈ P → B ∈ P → A ∪ B ∈ P

/-! ### The induction principle -/

section Principle
variable {X : Type*} [TopologicalSpace X]

/-- Before Step 1: compactness of the space `K`, whose open sets are the traces `U ∩ K`, says that
every family of open sets of `X` whose union contains `K` has finitely many members whose union
contains `K`. -/
theorem cover_by_traces (K : Set X) :
    (∀ C : Set (Set K), (∀ U ∈ C, IsOpen U) → ⋃₀ C = univ →
        ∃ F ⊆ C, F.Finite ∧ ⋃₀ F = univ) ↔
      ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → K ⊆ ⋃₀ C → ∃ F ⊆ C, F.Finite ∧ K ⊆ ⋃₀ F := by
  constructor
  · intro h C hC hK
    obtain ⟨F, hFC, hF, hFu⟩ := h ((fun U => Subtype.val ⁻¹' U) '' C)
      (by rintro _ ⟨U, hU, rfl⟩; exact (hC U hU).preimage continuous_subtypeVal)
      (by
        refine eq_univ_of_forall fun x => ?_
        obtain ⟨U, hU, hx⟩ := hK x.2
        exact ⟨_, ⟨U, hU, rfl⟩, hx⟩)
    obtain ⟨G, hGC, hG, rfl⟩ := exists_subset_image_finite_and.1 ⟨F, hFC, hF, rfl⟩
    refine ⟨G, hGC, hG, fun x hx => ?_⟩
    have : (⟨x, hx⟩ : K) ∈ ⋃₀ ((fun U => Subtype.val ⁻¹' U) '' G) := hFu ▸ mem_univ _
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU⟩ := this
    exact ⟨U, hU, hxU⟩
  · intro h C hC hu
    obtain ⟨F, hFC, hF, hKF⟩ := h {U | IsOpen U ∧ Subtype.val ⁻¹' U ∈ C} (fun U hU => hU.1) (by
      intro x hx
      have : (⟨x, hx⟩ : K) ∈ ⋃₀ C := hu ▸ mem_univ _
      obtain ⟨V, hV, hxV⟩ := this
      obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 (hC V hV)
      exact ⟨U, ⟨hU, hV⟩, hxV⟩)
    refine ⟨(fun U => Subtype.val ⁻¹' U) '' F, ?_, hF.image _, ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact (hFC hU).2
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨U, hU, hxU⟩ := hKF x.2
      exact ⟨_, ⟨U, hU, rfl⟩, hxU⟩

/-- Mathlib's `IsCompact` is compactness by coverings. -/
theorem isCompact_iff_cover (K : Set X) :
    IsCompact K ↔
      ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → K ⊆ ⋃₀ C → ∃ F ⊆ C, F.Finite ∧ K ⊆ ⋃₀ F := by
  constructor
  · intro h C hC hK
    obtain ⟨t, ht⟩ := h.elim_finite_subcover (fun V : C => (V : Set X)) (fun V => hC V V.2)
      (by rwa [← sUnion_eq_iUnion])
    refine ⟨Subtype.val '' (t : Set C), by rintro _ ⟨V, -, rfl⟩; exact V.2,
      t.finite_toSet.image _, fun x hx => ?_⟩
    obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨V, ⟨V, hV, rfl⟩, hxV⟩
  · intro h
    refine isCompact_of_finite_subcover fun {ι} U hU hK => ?_
    obtain ⟨F, hF, hfin, hKF⟩ := h (range U) (by rintro _ ⟨i, rfl⟩; exact hU i)
      (by rwa [sUnion_range])
    obtain ⟨t, rfl⟩ := hfin.exists_finset_coe
    classical
    obtain ⟨s, hs⟩ : ∃ s : Finset ι, s.image U = t := by
      obtain ⟨s, -, hs⟩ := Finset.subset_set_image_iff.1 (by simpa using hF : (t : Set _) ⊆ U '' univ)
      exact ⟨s, hs⟩
    refine ⟨s, fun x hx => ?_⟩
    obtain ⟨V, hV, hxV⟩ := hKF hx
    rw [← hs] at hV
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hV)
    exact mem_iUnion₂.2 ⟨i, hi, hxV⟩

/-- The definition of the prose, by the open sets of the space `K` itself, is Mathlib's `IsCompact`. -/
theorem compact_as_space (K : Set X) :
    (∀ C : Set (Set K), (∀ U ∈ C, IsOpen U) → ⋃₀ C = univ →
        ∃ F ⊆ C, F.Finite ∧ ⋃₀ F = univ) ↔ IsCompact K :=
  (cover_by_traces K).trans (isCompact_iff_cover K).symm

omit [TopologicalSpace X] in
/-- In Step 1: the union of finitely many members of an ideal is a member. One unites them one after
another, beginning with the empty union. -/
theorem IsIdeal.sUnion_mem {P : Set (Set X)} (hP : IsIdeal P) {F : Set (Set X)} (hF : F.Finite)
    (h : F ⊆ P) : ⋃₀ F ∈ P := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using hP.empty
  | @insert U F _ _ ih =>
    rw [sUnion_insert]
    exact hP.union (h (mem_insert _ _)) (ih ((subset_insert _ _).trans h))

omit [TopologicalSpace X] in
/-- Step 2: the sets that finitely many members of a family cover form an ideal. -/
theorem covered_isIdeal (C : Set (Set X)) :
    IsIdeal {A : Set X | ∃ F ⊆ C, F.Finite ∧ A ⊆ ⋃₀ F} where
  empty := ⟨∅, empty_subset _, finite_empty, empty_subset _⟩
  subset := fun ⟨F, hFC, hF, hB⟩ hAB => ⟨F, hFC, hF, hAB.trans hB⟩
  union := fun ⟨F, hFC, hF, hA⟩ ⟨G, hGC, hG, hB⟩ =>
    ⟨F ∪ G, union_subset hFC hGC, hF.union hG, by
      rw [sUnion_union]; exact union_subset_union hA hB⟩

/-- `top.finite.induction.proof`: a set `K` is compact exactly if every ideal of subsets that
contains an open set around each point of `K` contains `K`. -/
theorem compact_iff_induction (K : Set X) :
    IsCompact K ↔
      ∀ P : Set (Set X), IsIdeal P → (∀ x ∈ K, ∃ U ∈ P, IsOpen U ∧ x ∈ U) → K ∈ P := by
  rw [isCompact_iff_cover]
  constructor
  · -- Step 1
    intro hK P hP hloc
    choose! U hUP hUo hxU using hloc
    obtain ⟨F, hFC, hF, hKF⟩ := hK (U '' K) (by rintro _ ⟨x, hx, rfl⟩; exact hUo x hx)
      (fun x hx => ⟨U x, ⟨x, hx, rfl⟩, hxU x hx⟩)
    have hFP : F ⊆ P := hFC.trans (by rintro _ ⟨x, hx, rfl⟩; exact hUP x hx)
    exact hP.subset (hP.sUnion_mem hF hFP) hKF
  · -- Step 2
    intro h C hC hK
    refine h _ (covered_isIdeal C) fun x hx => ?_
    obtain ⟨U, hU, hxU⟩ := hK hx
    exact ⟨U, ⟨{U}, singleton_subset_iff.2 hU, finite_singleton U, by simp⟩, hC U hU, hxU⟩

/-- The principle for a whole compact space. -/
theorem induction_univ [CompactSpace X] {P : Set (Set X)} (hP : IsIdeal P)
    (h : ∀ x : X, ∃ U ∈ P, IsOpen U ∧ x ∈ U) : univ ∈ P :=
  (compact_iff_induction univ).1 isCompact_univ P hP fun x _ => h x

end Principle

/-! ### Margins in the unit interval -/

section Margins

/-- The unit interval with the usual distance. -/
abbrev I := Icc (0 : ℝ) 1

/-- The set that belongs to the point `x`. -/
noncomputable def U (x : I) : Set I :=
  if (x : ℝ) = 0 then {y | (y : ℝ) < 1 / 10} else {y | 0 < (y : ℝ) ∧ (y : ℝ) < 2 * x}

def zero : I := ⟨0, by norm_num, by norm_num⟩
def one : I := ⟨1, by norm_num, by norm_num⟩
noncomputable def twentieth : I := ⟨1 / 20, by norm_num, by norm_num⟩
noncomputable def tenth : I := ⟨1 / 10, by norm_num, by norm_num⟩
/-- The points `1/1000, 1/1000000, …`. -/
noncomputable def small (n : ℕ) : I :=
  ⟨(1 / 1000) ^ (n + 1), by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem mem_ball_I {x y : I} {r : ℝ} : y ∈ ball x r ↔ |(y : ℝ) - x| < r := by
  rw [mem_ball, Subtype.dist_eq, Real.dist_eq]

theorem mem_U_zero {y : I} : y ∈ U zero ↔ (y : ℝ) < 1 / 10 := by simp [U, zero]

theorem mem_U_pos {x y : I} (hx : 0 < (x : ℝ)) :
    y ∈ U x ↔ 0 < (y : ℝ) ∧ (y : ℝ) < 2 * x := by simp [U, hx.ne']

theorem eq_zero_of {x : I} (h : ¬ 0 < (x : ℝ)) : x = zero :=
  Subtype.ext (le_antisymm (not_lt.1 h) x.2.1)

theorem U_open (x : I) : IsOpen (U x) := by
  unfold U
  split_ifs
  · exact isOpen_lt continuous_subtypeVal continuous_const
  · have h1 : IsOpen {y : I | 0 < (y : ℝ)} := isOpen_lt continuous_const continuous_subtypeVal
    have h2 : IsOpen {y : I | (y : ℝ) < 2 * x} := isOpen_lt continuous_subtypeVal continuous_const
    exact h1.inter h2

theorem self_mem_U (x : I) : x ∈ U x := by
  by_cases hx : 0 < (x : ℝ)
  · exact (mem_U_pos hx).2 ⟨hx, by linarith⟩
  · rw [eq_zero_of hx, mem_U_zero]; norm_num [zero]

/-- The own margin of `x > 0` is `x`. -/
theorem own_margin {x : I} (hx : 0 < (x : ℝ)) : IsGreatest {r : ℝ | ball x r ⊆ U x} x := by
  constructor
  · intro y hy
    rw [mem_ball_I, abs_lt] at hy
    exact (mem_U_pos hx).2 ⟨by linarith, by linarith⟩
  · intro r hr
    by_contra hlt
    have h0 : zero ∈ ball x r := by
      rw [mem_ball_I]; simpa [zero, abs_of_pos hx] using hlt
    exact lt_irrefl _ ((mem_U_pos hx).1 (hr h0)).1

/-- The margin of `0` in its own set is `1/10`. -/
theorem margin_zero : IsGreatest {r : ℝ | ball zero r ⊆ U zero} (1 / 10) := by
  constructor
  · intro y hy
    rw [mem_ball_I, abs_lt] at hy
    rw [mem_U_zero]
    have : ((zero : I) : ℝ) = 0 := rfl
    linarith
  · intro r hr
    by_contra hlt
    have h : tenth ∈ ball zero r := by
      rw [mem_ball_I]; norm_num [zero, tenth, abs_of_pos] at hlt ⊢; exact hlt
    have := mem_U_zero.1 (hr h)
    norm_num [tenth] at this

/-- The margin `1/20` serves for every point. -/
theorem one_margin (x : I) : ball x (1 / 20) ⊆ U x ∨ ball x (1 / 20) ⊆ U zero := by
  by_cases hx : 1 / 20 ≤ (x : ℝ)
  · left
    exact (ball_subset_ball hx).trans (own_margin (by linarith)).1
  · right
    intro y hy
    rw [mem_ball_I, abs_lt] at hy
    rw [mem_U_zero]
    linarith

/-- No larger margin serves, and the point `1/20` shows it. -/
theorem no_larger {δ : ℝ} (hδ : 1 / 20 < δ) (z : I) : ¬ ball twentieth δ ⊆ U z := by
  intro h
  have h0 : zero ∈ U z := h (by
    rw [mem_ball_I]; norm_num [zero, twentieth, abs_of_pos] at hδ ⊢; exact hδ)
  have hz : z = zero := by
    by_contra hne
    have hz : 0 < (z : ℝ) := by
      by_contra hn; exact hne (eq_zero_of hn)
    exact lt_irrefl _ ((mem_U_pos hz).1 h0).1
  subst hz
  have h1 : tenth ∈ U zero := h (by
    rw [mem_ball_I]; norm_num [tenth, twentieth, abs_of_pos] at hδ ⊢; exact hδ)
  have := mem_U_zero.1 h1
  norm_num [tenth] at this

/-- `top.finite.eg-margins`. The sets are open and cover the interval; the own margin of `x > 0` is
`x`, and these margins tend to `0`; the margin `1/20` serves for all points and no larger one does;
two sets of the family cover, with margins `1/10` at `0` and `1` at `1`, and `1/10` is too large. -/
theorem margins :
    ((∀ x, IsOpen (U x)) ∧ (∀ x, x ∈ U x) ∧ ⋃ x, U x = univ) ∧
    ((∀ x : I, 0 < (x : ℝ) → IsGreatest {r : ℝ | ball x r ⊆ U x} x) ∧
      (∀ n, IsGreatest {r : ℝ | ball (small n) r ⊆ U (small n)} ((1 / 1000) ^ (n + 1))) ∧
      Tendsto (fun n : ℕ => ((1 : ℝ) / 1000) ^ (n + 1)) atTop (nhds 0)) ∧
    IsGreatest {δ : ℝ | ∀ x, ∃ z, ball x δ ⊆ U z} (1 / 20) ∧
    (∀ δ : ℝ, 1 / 20 < δ → ∀ z, ¬ ball twentieth δ ⊆ U z) ∧
    (U zero ∪ U one = univ ∧
      IsGreatest {r : ℝ | ball zero r ⊆ U zero} (1 / 10) ∧
      IsGreatest {r : ℝ | ball one r ⊆ U one} 1 ∧
      ¬ ∀ x, ∃ z, ball x (1 / 10) ⊆ U z) := by
  refine ⟨⟨U_open, self_mem_U, eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, self_mem_U x⟩⟩,
    ⟨fun x hx => own_margin hx, fun n => own_margin (x := small n) (by simp [small]), ?_⟩,
    ⟨fun x => ?_, fun δ hδ => ?_⟩, fun δ hδ => no_larger hδ, ?_, margin_zero,
    own_margin (x := one) (by simp [one]), fun h => ?_⟩
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  · rcases one_margin x with h | h
    exacts [⟨x, h⟩, ⟨zero, h⟩]
  · by_contra hlt
    obtain ⟨z, hz⟩ := hδ twentieth
    exact no_larger (not_le.1 hlt) z hz
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : 0 < (y : ℝ)
    · right
      have h1 : ((one : I) : ℝ) = 1 := rfl
      exact (mem_U_pos (by rw [h1]; norm_num)).2 ⟨hy, by rw [h1]; linarith [y.2.2]⟩
    · left; rw [eq_zero_of hy]; exact self_mem_U zero
  · obtain ⟨z, hz⟩ := h twentieth
    exact no_larger (by norm_num) z hz

end Margins

/-! ### The Lebesgue number -/

section Lebesgue
variable {X : Type*} [MetricSpace X]

/-- A set is good for the family `C` if one margin serves for all its points. -/
def Good (C : Set (Set X)) : Set (Set X) :=
  {A | ∃ δ > 0, ∀ x ∈ A, ∃ V ∈ C, ball x δ ⊆ V}

/-- Step 1: the good sets form an ideal. -/
theorem good_isIdeal (C : Set (Set X)) : IsIdeal (Good C) where
  empty := ⟨1, one_pos, fun _ h => h.elim⟩
  subset := fun ⟨δ, hδ, h⟩ hAB => ⟨δ, hδ, fun x hx => h x (hAB hx)⟩
  union := by
    rintro A B ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
    refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
    rintro x (hx | hx)
    · obtain ⟨V, hV, hs⟩ := h x hx
      exact ⟨V, hV, (ball_subset_ball (min_le_left _ _)).trans hs⟩
    · obtain ⟨V, hV, hs⟩ := h' x hx
      exact ⟨V, hV, (ball_subset_ball (min_le_right _ _)).trans hs⟩

/-- Step 2: if `B(x, 2r)` lies in a member of `C`, then `B(x, r)` is good with the margin `r`. -/
theorem half_ball_good {C : Set (Set X)} {V : Set X} (hV : V ∈ C) {x : X} {r : ℝ} (hr : 0 < r)
    (h : ball x (2 * r) ⊆ V) : ball x r ∈ Good C := by
  refine ⟨r, hr, fun y hy => ⟨V, hV, fun z hz => h ?_⟩⟩
  rw [mem_ball'] at hy hz ⊢
  calc dist x z ≤ dist x y + dist y z := dist_triangle _ _ _
    _ < 2 * r := by linarith

/-- `top.compact.lebesgue-number.proof-by-induction`: for a family of open sets that covers a compact
metric space there is one size of balls that fits everywhere. -/
theorem lebesgue_number [CompactSpace X] (C : Set (Set X)) (hC : ∀ V ∈ C, IsOpen V)
    (hcov : ⋃₀ C = univ) : ∃ δ > 0, ∀ x : X, ∃ V ∈ C, ball x δ ⊆ V := by
  have step2 : ∀ x : X, ∃ A ∈ Good C, IsOpen A ∧ x ∈ A := by
    intro x
    obtain ⟨V, hV, hxV⟩ : x ∈ ⋃₀ C := hcov ▸ mem_univ x
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 (hC V hV) x hxV
    have hr : 0 < ε / 2 := by positivity
    exact ⟨ball x (ε / 2), half_ball_good hV hr (by rwa [mul_div_cancel₀ ε two_ne_zero]),
      isOpen_ball, mem_ball_self hr⟩
  -- Step 3
  obtain ⟨δ, hδ, h⟩ := induction_univ (good_isIdeal C) step2
  exact ⟨δ, hδ, fun x => h x (mem_univ x)⟩

/-- In a compact space every set is good for an open covering, so also the ball `B(x, 2r)` before it
is halved. -/
theorem every_set_good [CompactSpace X] (C : Set (Set X)) (hC : ∀ V ∈ C, IsOpen V)
    (hcov : ⋃₀ C = univ) (A : Set X) : A ∈ Good C := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number C hC hcov
  exact ⟨δ, hδ, fun x _ => h x⟩

/-- Without compactness `B(x, 2r)` need not be good. In the line without `0`, covered by its two
halves, the ball of radius `1` around `1` lies in the right half, and its points near `0` have no
room. -/
theorem whole_ball_not_good :
    ∃ C : Set (Set {x : ℝ // x ≠ 0}), (∀ V ∈ C, IsOpen V) ∧ ⋃₀ C = univ ∧
      (∃ V ∈ C, ball ⟨1, one_ne_zero⟩ 1 ⊆ V) ∧ ball ⟨1, one_ne_zero⟩ 1 ∉ Good C := by
  have hl : IsOpen {x : {x : ℝ // x ≠ 0} | (x : ℝ) < 0} :=
    isOpen_lt continuous_subtypeVal continuous_const
  have hr : IsOpen {x : {x : ℝ // x ≠ 0} | 0 < (x : ℝ)} :=
    isOpen_lt continuous_const continuous_subtypeVal
  refine ⟨{{x : {x : ℝ // x ≠ 0} | (x : ℝ) < 0}, {x : {x : ℝ // x ≠ 0} | 0 < (x : ℝ)}}, ?_, ?_, ⟨_, Or.inr rfl, ?_⟩, ?_⟩
  · rintro V (rfl | rfl)
    exacts [hl, hr]
  · refine eq_univ_of_forall fun x => ?_
    rcases lt_or_gt_of_ne x.2 with h | h
    exacts [⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr rfl, h⟩]
  · intro y hy
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hy
    change 0 < (y : ℝ)
    linarith [hy.1]
  · rintro ⟨δ, hδ, h⟩
    have hm : 0 < min δ 1 / 4 := by positivity
    have h1 : min δ 1 ≤ δ := min_le_left _ _
    have h2 : min δ 1 ≤ 1 := min_le_right _ _
    obtain ⟨V, hV, hs⟩ := h ⟨min δ 1 / 4, hm.ne'⟩ (by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> simp only <;> linarith)
    have hp := hs (mem_ball_self hδ)
    have hn : (⟨-(min δ 1 / 4), by linarith⟩ : {x : ℝ // x ≠ 0}) ∈ V := hs (by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> simp only <;> linarith)
    rcases hV with rfl | rfl
    · change min δ 1 / 4 < 0 at hp; linarith
    · change 0 < -(min δ 1 / 4) at hn; linarith

end Lebesgue

/-! ### What can be proved by this induction? -/

section Crowded

/-- The sets on which `f` is bounded. -/
def BoundedOn {X : Type*} (f : X → ℝ) : Set (Set X) := {A | ∃ M, ∀ x ∈ A, |f x| ≤ M}
/-- The sets that are empty or on which `f` has a largest value. -/
def LargestOn {X : Type*} (f : X → ℝ) : Set (Set X) := {A | A = ∅ ∨ ∃ x ∈ A, ∀ y ∈ A, f y ≤ f x}
/-- The sets of numbers in `[0,1]` that lie in some interval of length `1/2`. -/
def InHalf : Set (Set I) := {A | ∃ a : ℝ, ∀ x ∈ A, (x : ℝ) ∈ Icc a (a + 1 / 2)}
/-- The sets that contain only finitely many points of `S`. -/
def FewOf {X : Type*} (S : Set X) : Set (Set X) := {A | (A ∩ S).Finite}

theorem boundedOn_isIdeal {X : Type*} (f : X → ℝ) : IsIdeal (BoundedOn f) where
  empty := ⟨0, fun _ h => h.elim⟩
  subset := fun ⟨M, h⟩ hAB => ⟨M, fun x hx => h x (hAB hx)⟩
  union := fun ⟨M, h⟩ ⟨M', h'⟩ => ⟨max M M', fun x hx =>
    hx.elim (fun hx => (h x hx).trans (le_max_left _ _))
      (fun hx => (h' x hx).trans (le_max_right _ _))⟩

theorem fewOf_isIdeal {X : Type*} (S : Set X) : IsIdeal (FewOf S) where
  empty := by simp [FewOf]
  subset := fun hB hAB => Set.Finite.subset hB (inter_subset_inter_left S hAB)
  union := fun {A B} hA hB => by
    change ((A ∪ B) ∩ S).Finite
    rw [union_inter_distrib_right]
    exact Set.Finite.union hA hB

/-- For `f x = x` the second family contains `[0,1]` and not `[0,1)`. -/
theorem largestOn_not : ¬ IsIdeal (LargestOn (fun x : I => (x : ℝ))) := by
  intro h
  have h1 : (univ : Set I) ∈ LargestOn (fun x : I => (x : ℝ)) :=
    Or.inr ⟨one, mem_univ _, fun y _ => y.2.2⟩
  rcases h.subset (A := {x : I | (x : ℝ) < 1}) h1 (subset_univ _) with h0 | ⟨x, hx, hmax⟩
  · have : zero ∈ {x : I | (x : ℝ) < 1} := by simp [zero]
    rw [h0] at this
    exact this
  · have hx1 : (x : ℝ) < 1 := hx
    have := hmax ⟨((x : ℝ) + 1) / 2, by linarith [x.2.1], by linarith⟩
      (show ((x : ℝ) + 1) / 2 < 1 by linarith)
    simp only at this
    linarith

/-- The halves `[0,1/2]` and `[1/2,1]` are in the third family, and their union is not. -/
theorem inHalf_not : ¬ IsIdeal InHalf := by
  intro h
  have hA : {x : I | (x : ℝ) ≤ 1 / 2} ∈ InHalf := ⟨0, fun x hx => ⟨x.2.1, by simpa using hx⟩⟩
  have hB : {x : I | 1 / 2 ≤ (x : ℝ)} ∈ InHalf :=
    ⟨1 / 2, fun x hx => ⟨hx, by linarith [x.2.2]⟩⟩
  obtain ⟨a, ha⟩ := h.union hA hB
  have h0 := (ha zero (Or.inl (by simp [zero]))).1
  have h1 := (ha one (Or.inr (by norm_num [one]))).2
  have e0 : ((zero : I) : ℝ) = 0 := rfl
  have e1 : ((one : I) : ℝ) = 1 := rfl
  linarith

/-- Step 2: in a compact space an infinite set has a point around which it is infinite. -/
theorem exists_crowded {X : Type*} [TopologicalSpace X] [CompactSpace X] {S : Set X}
    (hS : S.Infinite) : ∃ x : X, ∀ V : Set X, IsOpen V → x ∈ V → (V ∩ S).Infinite := by
  by_contra hno
  push Not at hno
  have hloc : ∀ x : X, ∃ V ∈ FewOf S, IsOpen V ∧ x ∈ V := by
    intro x
    obtain ⟨V, hV, hx, hfin⟩ := hno x
    exact ⟨V, Set.not_infinite.1 (by simpa using hfin), hV, hx⟩
  have h : (univ ∩ S).Finite := induction_univ (fewOf_isIdeal S) hloc
  rw [univ_inter] at h
  exact hS h

/-- Step 3: on `(0,1)` the sets where `1/x` is bounded. -/
theorem open_interval :
    IsIdeal (BoundedOn fun x : Ioo (0 : ℝ) 1 => 1 / (x : ℝ)) ∧
      (∀ x : Ioo (0 : ℝ) 1, ∃ V ∈ BoundedOn fun x : Ioo (0 : ℝ) 1 => 1 / (x : ℝ),
        IsOpen V ∧ x ∈ V) ∧
      univ ∉ BoundedOn fun x : Ioo (0 : ℝ) 1 => 1 / (x : ℝ) := by
  refine ⟨boundedOn_isIdeal _, fun x => ?_, ?_⟩
  · have hx := x.2.1
    refine ⟨{y | (x : ℝ) / 2 < y}, ⟨2 / x, fun y hy => ?_⟩,
      isOpen_lt continuous_const continuous_subtypeVal, by change (x : ℝ) / 2 < x; linarith⟩
    have hy0 : 0 < (y : ℝ) := y.2.1
    have hy' : (x : ℝ) / 2 < y := hy
    rw [abs_of_pos (by positivity), div_le_div_iff₀ hy0 hx]
    linarith
  · rintro ⟨M, hM⟩
    have hp : 0 < |M| + 2 := by positivity
    have := hM ⟨1 / (|M| + 2), by positivity, by
      rw [div_lt_one hp]; linarith [abs_nonneg M]⟩ (mem_univ _)
    simp only [one_div, inv_inv] at this
    rw [abs_of_pos hp] at this
    linarith [le_abs_self M]

/-- `x.top.finite.crowded.solution`: (a) the families 1 and 4 are ideals for every `f` and `S`, the
families 2 and 3 are not; (b) an infinite set in a compact space crowds around a point; (c) an ideal
on `(0,1)` that contains an open set around each point and not the whole interval. -/
theorem crowded :
    ((∀ f : I → ℝ, IsIdeal (BoundedOn f)) ∧ (¬ ∀ f : I → ℝ, IsIdeal (LargestOn f)) ∧
      ¬ IsIdeal InHalf ∧ ∀ S : Set I, IsIdeal (FewOf S)) ∧
    (∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] (S : Set X), S.Infinite →
      ∃ x : X, ∀ V : Set X, IsOpen V → x ∈ V → (V ∩ S).Infinite) ∧
    (IsIdeal (BoundedOn fun x : Ioo (0 : ℝ) 1 => 1 / (x : ℝ)) ∧
      (∀ x : Ioo (0 : ℝ) 1, ∃ V ∈ BoundedOn fun x : Ioo (0 : ℝ) 1 => 1 / (x : ℝ),
        IsOpen V ∧ x ∈ V) ∧
      univ ∉ BoundedOn fun x : Ioo (0 : ℝ) 1 => 1 / (x : ℝ)) :=
  ⟨⟨boundedOn_isIdeal, fun h => largestOn_not (h _), inHalf_not, fewOf_isIdeal⟩,
    fun _ _ _ _ hS => exists_crowded hS, open_interval⟩

end Crowded

end Arche.Lessons.Next.N4Finite.Induction

import Mathlib
import Arche.Developments.SameSpace.Claim2
import Arche.Developments.SameSpace.Claim3

/-! Certificates for the fixed drills of `dev.top.nearness.homeomorphism-tests.the-same-space`.
Subsets of the line and of the plane `ℝ × ℝ` carry the subspace topology. `Gate` is defined in
`Arche.Developments.SameSpace.Claim3`, by walks, as in the text. -/

set_option autoImplicit false

namespace Arche.Drills.Items.SameSpace

open Set Function Filter Topology
open Arche.Lessons.First.W4Topology.HomeomorphismTests (IsHomeo isHomeo_iff_open)
open Arche.Lessons.First.W4Topology
open Arche.Developments.OpenSetsOnly.Claim1 (ConvergesFor)
open Arche.Developments.SameSpace.Claim1 (isHomeo_iff)
open Arche.Developments.SameSpace.Claim2 (CompleteFor)
open Arche.Developments.SameSpace.Claim3 (Gate gate_homeo image_not_gates gate_of_value
  not_gate_of_star gate_open not_gate_zero differ')

/-! ### Which are homeomorphisms -/

/-- The numbers with `0 ≤ x ≤ 1` or `2 < x ≤ 3`. -/
def twoParts : Set ℝ := {x | 0 ≤ x ∧ x ≤ 1 ∨ 2 < x ∧ x ≤ 3}

open Classical in
/-- `x ↦ x` on the first part and `x ↦ x - 1` on the second. -/
noncomputable def close (x : twoParts) : Icc (0 : ℝ) 2 :=
  ⟨if (x : ℝ) ≤ 1 then x else x - 1, by
    rcases x.2 with h | h
    · rw [ite_eq_left h.2]
      exact ⟨h.1, by linarith [h.2]⟩
    · rw [ite_eq_right (by linarith [h.1])]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem close_first {x : twoParts} (h : (x : ℝ) ≤ 1) : (close x : ℝ) = x := ite_eq_left h
theorem close_second {x : twoParts} (h : 1 < (x : ℝ)) : (close x : ℝ) = x - 1 :=
  ite_eq_right h.not_ge

theorem second {x : twoParts} (h : 1 < (x : ℝ)) : 2 < (x : ℝ) :=
  x.2.elim (fun h' => absurd h'.2 h.not_ge) fun h' => h'.1

/-- The first part is open and closed in the space. -/
theorem isClopen_first : IsClopen {x : twoParts | (x : ℝ) ≤ 1} := by
  refine ⟨isClosed_le continuous_subtypeVal continuous_const, ?_⟩
  have : {x : twoParts | (x : ℝ) ≤ 1} = {x : twoParts | (x : ℝ) < 2} := by
    ext x
    constructor
    · intro h
      have h : (x : ℝ) ≤ 1 := h
      exact show (x : ℝ) < 2 by linarith
    · intro h
      have h : (x : ℝ) < 2 := h
      exact show (x : ℝ) ≤ 1 from not_lt.1 fun h' => lt_asymm h (second h')
  rw [this]
  exact isOpen_lt continuous_subtypeVal continuous_const

theorem continuous_close : Continuous close := by
  classical
  refine Continuous.subtype_mk ?_ _
  refine continuous_subtypeVal.if (fun x hx => ?_) (continuous_subtypeVal.sub continuous_const)
  rw [isClopen_first.frontier_eq] at hx
  exact hx.elim

theorem bijective_close : Bijective close := by
  constructor
  · intro x y h
    have h := congrArg Subtype.val h
    apply Subtype.ext
    rcases le_or_gt (x : ℝ) 1 with hx | hx <;> rcases le_or_gt (y : ℝ) 1 with hy | hy
    · rwa [close_first hx, close_first hy] at h
    · rw [close_first hx, close_second hy] at h
      linarith [second hy]
    · rw [close_second hx, close_first hy] at h
      linarith [second hx]
    · rw [close_second hx, close_second hy] at h
      linarith
  · intro y
    rcases le_or_gt (y : ℝ) 1 with hy | hy
    · exact ⟨⟨y, Or.inl ⟨y.2.1, hy⟩⟩, Subtype.ext (close_first hy)⟩
    · refine ⟨⟨y + 1, Or.inr ⟨by linarith, by linarith [y.2.2]⟩⟩, Subtype.ext ?_⟩
      rw [close_second (show (1 : ℝ) < y + 1 by linarith)]
      exact add_sub_cancel_right _ _

/-- The points `2 + 1/n` of the second part, for `n = 1, 2, 3, …`. -/
noncomputable def upper (n : ℕ) : twoParts := ⟨2 + 1 / ((n : ℝ) + 1), Or.inr
  ⟨by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity], by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    linarith⟩⟩

theorem close_upper (n : ℕ) : (close (upper n) : ℝ) = 1 + 1 / ((n : ℝ) + 1) := by
  have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [close_second (show (1 : ℝ) < 2 + 1 / ((n : ℝ) + 1) by linarith)]
  change 2 + 1 / ((n : ℝ) + 1) - 1 = _
  ring

/-- The number `1` of the first part. -/
def one : twoParts := ⟨1, Or.inl ⟨zero_le_one, le_rfl⟩⟩

theorem close_upper_tendsto : Tendsto (fun n => close (upper n)) atTop (𝓝 (close one)) := by
  rw [tendsto_subtype_rng]
  have h1 : (close one : ℝ) = 1 := close_first le_rfl
  simp only [h1, close_upper]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem upper_not_tendsto (x : twoParts) : ¬ Tendsto upper atTop (𝓝 x) := by
  intro h
  have h1 : Tendsto (fun n => (upper n : ℝ)) atTop (𝓝 x) :=
    (continuous_subtypeVal.tendsto x).comp h
  have h2 : Tendsto (fun n => (upper n : ℝ)) atTop (𝓝 2) := by
    simpa [upper] using (tendsto_const_nhds (x := (2 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have := tendsto_nhds_unique h1 h2
  rcases x.2 with h | h <;> linarith

theorem close_not : ¬ IsHomeo close := by
  intro h
  obtain ⟨e, he⟩ := (isHomeo_iff _).1 h
  have := close_upper_tendsto
  rw [← he] at this
  exact upper_not_tendsto one (e.isInducing.tendsto_nhds_iff.2 this)

/-- The integers, as a subset of the line. -/
def integers : Set ℝ := {x | ∃ n : ℤ, (n : ℝ) = x}

/-- `n ↦ n + 1`. -/
def next (x : integers) : integers := ⟨x + 1, by
  obtain ⟨n, hn⟩ := x.2
  exact ⟨n + 1, by push_cast; rw [hn]⟩⟩

/-- `n ↦ n - 1`. -/
def previous (x : integers) : integers := ⟨x - 1, by
  obtain ⟨n, hn⟩ := x.2
  exact ⟨n - 1, by push_cast; rw [hn]⟩⟩

theorem isOpen_integer (x : integers) : IsOpen ({x} : Set integers) := by
  have e : ({x} : Set integers) = Subtype.val ⁻¹' Ioo ((x : ℝ) - 1) (x + 1) := by
    ext y
    constructor
    · rintro rfl
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨m, hm⟩ := x.2
      obtain ⟨n, hn⟩ := y.2
      rw [← hm, ← hn] at h1 h2
      have h1 : m - 1 < n := by exact_mod_cast h1
      have h2 : n < m + 1 := by exact_mod_cast h2
      exact Subtype.ext (by rw [← hm, ← hn, show n = m by omega])
  rw [e]
  exact isOpen_Ioo.preimage continuous_subtypeVal

theorem inverse_pos (x : Ioi (0 : ℝ)) : 1 / (x : ℝ) ∈ Ioi (0 : ℝ) :=
  mem_Ioi.2 (one_div_pos.2 (mem_Ioi.1 x.2))

/-- The map `x ↦ 1/x` of the positive numbers. -/
noncomputable def invert (x : Ioi (0 : ℝ)) : Ioi (0 : ℝ) := ⟨1 / x, inverse_pos x⟩

theorem invert_invert (x : Ioi (0 : ℝ)) : invert (invert x) = x :=
  Subtype.ext (one_div_one_div (x : ℝ))

theorem continuous_invert : Continuous invert :=
  Continuous.subtype_mk (f := fun x : Ioi (0 : ℝ) => 1 / (x : ℝ))
    (continuous_const.div continuous_subtypeVal fun x => (mem_Ioi.1 x.2).ne') _

theorem cube_homeo : IsHomeo (fun x : ℝ => x ^ 3) := by
  have hm : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by decide)
  have hs : Surjective (fun x : ℝ => x ^ 3) := fun y => by
    have hc : Continuous (fun x : ℝ => x ^ 3) := by fun_prop
    refine mem_range_of_exists_le_of_exists_ge hc ⟨-(|y| + 1), ?_⟩ ⟨|y| + 1, ?_⟩
    · nlinarith [neg_abs_le y, abs_nonneg y, sq_nonneg |y|, pow_nonneg (abs_nonneg y) 3]
    · nlinarith [le_abs_self y, abs_nonneg y, sq_nonneg |y|, pow_nonneg (abs_nonneg y) 3]
  exact (isHomeo_iff _).2 ⟨(hm.orderIsoOfSurjective _ hs).toHomeomorph, rfl⟩

/-- `…/which-are-homeomorphisms`: the first, the second and the fifth map are homeomorphisms; the
third and the fourth are continuous bijections whose inverses are not continuous. The reasons of the
explanation are proved too. `IsHomeo` is the definition of the text: continuous, with a two-sided
inverse function that is continuous. -/
theorem which_are_homeomorphisms :
    -- `x ↦ x³`, whose inverse is the cube root
    IsHomeo (fun x : ℝ => x ^ 3) ∧
    -- `x ↦ 1/x` on the positive numbers, its own inverse
    (IsHomeo (fun x : Ioi (0 : ℝ) => (⟨1 / x, inverse_pos x⟩ : Ioi (0 : ℝ))) ∧
      ∀ x, invert (invert x) = x) ∧
    -- the identity from the discrete line to the line: `{0}` is open before and not after
    (¬ @IsHomeo ℝ ℝ ⊥ inferInstance (fun x => x) ∧ @Continuous ℝ ℝ ⊥ inferInstance (fun x => x) ∧
      IsOpen[(⊥ : TopologicalSpace ℝ)] {0} ∧ ¬ IsOpen ({0} : Set ℝ)) ∧
    -- the two parts: `1 + 1/n` converges to `1` and comes from `2 + 1/n`, which has no limit there
    ((∀ x : twoParts, ((x : ℝ) ≤ 1 → (close x : ℝ) = x) ∧ (2 < (x : ℝ) → (close x : ℝ) = x - 1)) ∧
      ¬ IsHomeo close ∧ Continuous close ∧ Bijective close ∧
      (∀ n : ℕ, (upper n : ℝ) = 2 + 1 / ((n : ℝ) + 1) ∧
        (close (upper n) : ℝ) = 1 + 1 / ((n : ℝ) + 1)) ∧
      (close one : ℝ) = 1 ∧ Tendsto (fun n => close (upper n)) atTop (𝓝 (close one)) ∧
      ∀ x, ¬ Tendsto upper atTop (𝓝 x)) ∧
    -- the integers, each of which is open by itself
    ((∀ x, (next x : ℝ) = x + 1) ∧ IsHomeo next ∧
      ∀ x : integers, IsOpen ({x} : Set integers)) := by
  have h0 : ¬ IsOpen ({0} : Set ℝ) := not_isOpen_singleton 0
  have hc : @Continuous ℝ ℝ ⊥ inferInstance (fun x => x) := continuous_bot
  refine ⟨cube_homeo, ⟨⟨continuous_invert, invert, invert_invert, invert_invert,
    continuous_invert⟩, invert_invert⟩, ⟨fun h => h0 ?_, hc, trivial, h0⟩,
    ⟨fun x => ⟨close_first, fun h => close_second (by linarith)⟩, close_not, continuous_close,
      bijective_close, fun n => ⟨rfl, close_upper n⟩, close_first le_rfl, close_upper_tendsto,
      upper_not_tendsto⟩,
    ⟨fun _ => rfl, ⟨Continuous.subtype_mk (by fun_prop) _, previous,
      fun x => Subtype.ext (add_sub_cancel_right _ _), fun x => Subtype.ext (sub_add_cancel _ _),
      Continuous.subtype_mk (by fun_prop) _⟩, isOpen_integer⟩⟩
  have := (@isHomeo_iff_open ℝ ℝ ⊥ inferInstance (fun x => x) hc bijective_id).1 h {0} trivial
  rwa [image_id'] at this

/-! ### Squeezed distances -/

/-- `…/squeezed-distances`: `h(x) = x / (1 + |x|)` takes the value `-3/4` exactly at `-3`; `h(9)` is
`9/10`, at distance `1/10` from `1`; and `1/2` is the least `c` with `|h(1) - h(x)| ≤ c` for all
`x ≥ 1`, though the distance is always less than `1/2`. -/
theorem squeezed_distances (h : ℝ → ℝ) (hh : ∀ x, h x = x / (1 + |x|)) :
    (∀ x, h x = -(3 / 4) ↔ x = -3) ∧ (h 9 = 9 / 10 ∧ |h 9 - 1| = 1 / 10) ∧
    (IsLeast {c : ℝ | ∀ x ≥ 1, |h 1 - h x| ≤ c} (1 / 2) ∧ (∀ x ≥ 1, |h 1 - h x| < 1 / 2) ∧
      h 1 = 1 / 2 ∧ ∀ x ≥ 1, 1 / 2 ≤ h x ∧ h x < 1) := by
  obtain rfl : h = Squeeze.h := funext hh
  have h3 : Squeeze.h (-3) = -(3 / 4) := by rw [hh]; norm_num [abs_of_neg]
  have h9 : Squeeze.h 9 = 9 / 10 := by rw [hh]; norm_num [abs_of_pos]
  have h1 : Squeeze.h 1 = 1 / 2 := by rw [hh]; norm_num
  have hb : ∀ x ≥ (1 : ℝ), 1 / 2 ≤ Squeeze.h x ∧ Squeeze.h x < 1 := fun x hx => by
    refine ⟨?_, (Squeeze.h_mem x).2⟩
    rw [hh, abs_of_nonneg (by linarith), div_le_div_iff₀ two_pos (by linarith)]
    linarith
  have hlt : ∀ x ≥ (1 : ℝ), |Squeeze.h 1 - Squeeze.h x| < 1 / 2 := fun x hx => by
    rw [h1, abs_lt]
    constructor <;> linarith [(hb x hx).1, (hb x hx).2]
  refine ⟨fun x => ⟨fun e => ?_, fun e => e ▸ h3⟩, ⟨h9, by rw [h9]; norm_num [abs_of_neg]⟩,
    ⟨⟨fun x hx => (hlt x hx).le, fun c hc => ?_⟩, hlt, h1, hb⟩⟩
  · exact (LeftInverse.injective Squeeze.g_h) (e.trans h3.symm)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h2 := (abs_le.1 (hc ((n + 1 : ℕ) : ℝ) (by simp))).1
    have h3 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    rw [h1, Squeeze.h_nat] at h2
    linarith

/-! ### Which are carried -/

/-- Every sequence has a part, with infinitely many terms, that converges. -/
def PartsConverge (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ a : ℕ → X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x, Tendsto (fun n => a (φ n)) atTop (𝓝 x)

/-- There is a sequence such that every nonempty open set contains one of its terms. -/
def DenseSequence (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ a : ℕ → X, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n, a n ∈ U

/-- `…/which-are-carried`: for all metric spaces `X` and `Y` that are homeomorphic, the second, the
fourth and the fifth property pass from `X` to `Y`. The first and the third do not: the interval
`(-1, 1)` and the line, with their usual distances, are homeomorphic; all distances in the interval
are less than `2` and in the line not; the line is complete and the interval is not. -/
theorem which_are_carried :
    (∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y], Nonempty (X ≃ₜ Y) →
      (PartsConverge X → PartsConverge Y) ∧
      ((∀ x : X, IsOpen ({x} : Set X)) → ∀ y : Y, IsOpen ({y} : Set Y)) ∧
      (DenseSequence X → DenseSequence Y)) ∧
    (Nonempty (Ioo (-1 : ℝ) 1 ≃ₜ ℝ) ∧ (∀ x y : Ioo (-1 : ℝ) 1, dist x y < 2) ∧
      ¬ ∀ x y : ℝ, dist x y < 2) ∧
    (Nonempty (ℝ ≃ₜ Ioo (-1 : ℝ) 1) ∧ CompleteFor (dist : ℝ → ℝ → ℝ) ∧
      ¬ CompleteFor (dist : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 → ℝ)) := by
  refine ⟨?_, ⟨⟨Squeeze.hHomeo.symm⟩, fun x y => ?_, fun h => ?_⟩, ⟨Squeeze.hHomeo⟩,
    Arche.Developments.SameSpace.Claim2.line_complete,
    Arche.Developments.SameSpace.Claim2.interval_not_complete⟩
  · rintro X Y _ _ ⟨e⟩
    refine ⟨fun h a => ?_, Arche.Developments.SameSpace.Claim2.pointsOpen e, ?_⟩
    · obtain ⟨φ, hφ, x, hx⟩ := h (fun n => e.symm (a n))
      refine ⟨φ, hφ, e x, ?_⟩
      simpa [Function.comp_def] using (e.continuous.tendsto x).comp hx
    · rintro ⟨a, ha⟩
      refine ⟨fun n => e (a n), fun U hU ⟨y, hy⟩ => ?_⟩
      exact ha (e ⁻¹' U) (hU.preimage e.continuous) ⟨e.symm y, by simpa using hy⟩
  · rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  · have := h 2 0
    norm_num at this

/-! ### Letters -/

/-- I: the segment from `(0, 0)` to `(0, 1)`. -/
def letterI : Set (ℝ × ℝ) := segment ℝ (0, 0) (0, 1)

/-- T: the segments from `(-1, 1)` to `(1, 1)` and from `(0, 0)` to `(0, 1)`. -/
def letterT : Set (ℝ × ℝ) := segment ℝ (-1, 1) (1, 1) ∪ segment ℝ (0, 0) (0, 1)

/-- X: the segments from `(-1, -1)` to `(1, 1)` and from `(-1, 1)` to `(1, -1)`. -/
def letterX : Set (ℝ × ℝ) := segment ℝ (-1, -1) (1, 1) ∪ segment ℝ (-1, 1) (1, -1)

theorem mem_stem (x : ℝ × ℝ) :
    x ∈ segment ℝ ((0, 0) : ℝ × ℝ) (0, 1) ↔ x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨by simp, by simpa using hb, ?_⟩
    simp
    linarith
  · rintro ⟨h, h0, h1⟩
    exact ⟨1 - x.2, x.2, by linarith, h0, by ring, by ext <;> simp [h]⟩

theorem mem_bar (x : ℝ × ℝ) :
    x ∈ segment ℝ ((-1, 1) : ℝ × ℝ) (1, 1) ↔ x.2 = 1 ∧ -1 ≤ x.1 ∧ x.1 ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨by simpa using hab, ?_, ?_⟩ <;> simp <;> linarith
  · rintro ⟨h, h0, h1⟩
    exact ⟨(1 - x.1) / 2, (1 + x.1) / 2, by linarith, by linarith, by ring,
      by ext <;> simp [h] <;> ring⟩

theorem mem_rising (x : ℝ × ℝ) :
    x ∈ segment ℝ ((-1, -1) : ℝ × ℝ) (1, 1) ↔ x.2 = x.1 ∧ -1 ≤ x.1 ∧ x.1 ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨by simp, ?_, ?_⟩ <;> simp <;> linarith
  · rintro ⟨h, h0, h1⟩
    exact ⟨(1 - x.1) / 2, (1 + x.1) / 2, by linarith, by linarith, by ring,
      by ext <;> simp [h] <;> ring⟩

theorem mem_falling (x : ℝ × ℝ) :
    x ∈ segment ℝ ((-1, 1) : ℝ × ℝ) (1, -1) ↔ x.2 = -x.1 ∧ -1 ≤ x.1 ∧ x.1 ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨by simp; ring, ?_, ?_⟩ <;> simp <;> linarith
  · rintro ⟨h, h0, h1⟩
    exact ⟨(1 - x.1) / 2, (1 + x.1) / 2, by linarith, by linarith, by ring,
      by ext <;> simp [h] <;> ring⟩

theorem mem_I (x : ℝ × ℝ) : x ∈ letterI ↔ x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1 := mem_stem x

theorem mem_T (x : ℝ × ℝ) : x ∈ letterT ↔
    (x.2 = 1 ∧ -1 ≤ x.1 ∧ x.1 ≤ 1) ∨ (x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) :=
  or_congr (mem_bar x) (mem_stem x)

theorem mem_X (x : ℝ × ℝ) : x ∈ letterX ↔
    (x.2 = x.1 ∧ -1 ≤ x.1 ∧ x.1 ≤ 1) ∨ (x.2 = -x.1 ∧ -1 ≤ x.1 ∧ x.1 ≤ 1) :=
  or_congr (mem_rising x) (mem_falling x)

/-- `p` is a gate of `S`, and without `p` the space falls into two parts: open sets without a common
point, both not empty, that together contain every other point. -/
def Splits {S : Set (ℝ × ℝ)} (p : S) : Prop :=
  Gate p ∧ ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ U ∩ V = ∅ ∧ U ∪ V = {p}ᶜ

/-- If a continuous function takes a value on `S` at `p` only, and smaller and greater values
elsewhere, then `S` falls apart at `p`. -/
theorem splits {S : Set (ℝ × ℝ)} (f : ℝ × ℝ → ℝ) (hf : Continuous f) (p : S)
    (hp : ∀ x ∈ S, f x = f p → x = p) {q r : ℝ × ℝ} (hq : q ∈ S) (hr : r ∈ S) (h1 : f q < f p)
    (h2 : f p < f r) : Splits p := by
  have hf' : Continuous fun x : S => f x := hf.comp continuous_subtypeVal
  refine ⟨gate_of_value hf' (q := ⟨q, hq⟩) (r := ⟨r, hr⟩) (fun x h => Subtype.ext (hp x x.2 h)) h1
      h2,
    {x | f x < f p}, {x | f p < f x}, isOpen_lt hf' continuous_const,
    isOpen_lt continuous_const hf', ⟨⟨q, hq⟩, h1⟩, ⟨⟨r, hr⟩, h2⟩, ?_, ?_⟩
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    have a : f x < f p := hx.1
    have b : f p < f x := hx.2
    exact lt_asymm a b
  · ext x
    constructor
    · rintro (h | h) e
      · have h : f x < f p := h
        rw [mem_singleton_iff.1 e] at h
        exact lt_irrefl _ h
      · have h : f p < f x := h
        rw [mem_singleton_iff.1 e] at h
        exact lt_irrefl _ h
    · intro h
      rcases lt_or_gt_of_ne (fun e => h (Subtype.ext (hp x x.2 e)) : f x ≠ f p) with a | a
      · exact Or.inl a
      · exact Or.inr a

theorem ends_I (p : letterI) : (¬ Gate p ↔ (p : ℝ × ℝ) = (0, 0) ∨ (p : ℝ × ℝ) = (0, 1)) ∧
    (Gate p → Splits p) := by
  obtain ⟨⟨a, b⟩, hp⟩ := p
  obtain ⟨h, h0, h1⟩ := (mem_I _).1 hp
  simp only at h h0 h1
  subst h
  have inner : b ≠ 0 → b ≠ 1 → Splits (⟨(0, b), hp⟩ : letterI) := fun n0 n1 =>
    splits (fun x => x.2) continuous_snd _
      (fun x hx e => Prod.ext ((mem_I x).1 hx).1 e) (q := (0, 0)) (r := (0, 1))
      ((mem_I _).2 (by norm_num)) ((mem_I _).2 (by norm_num)) (lt_of_le_of_ne h0 (Ne.symm n0))
      (lt_of_le_of_ne h1 n1)
  have ends : b = 0 ∨ b = 1 → ¬ Gate (⟨(0, b), hp⟩ : letterI) := by
    intro hb
    have hc : ((0, 1 / 2) : ℝ × ℝ) ∈ letterI \ {(0, b)} :=
      ⟨(mem_I _).2 (by norm_num), by rcases hb with rfl | rfl <;> norm_num⟩
    refine not_gate_of_star _ hc ((starConvex_iff_forall_pos hc).2 ?_)
    · rintro ⟨x, y⟩ ⟨hx, hn⟩ s t hs ht hst
      obtain ⟨h, k0, k1⟩ := (mem_I _).1 hx
      simp only at h k0 k1
      subst h
      refine ⟨(mem_I _).2 ⟨by simp, ?_, ?_⟩, fun e => ?_⟩
      · simp; positivity
      · simp; nlinarith
      · have e := congrArg Prod.snd (show _ = _ from e)
        simp at e
        rcases hb with rfl | rfl <;> nlinarith
  have hs : (¬ Gate (⟨(0, b), hp⟩ : letterI) ↔ b = 0 ∨ b = 1) := by
    refine ⟨fun h => ?_, ends⟩
    by_contra hn
    rw [not_or] at hn
    exact h (inner hn.1 hn.2).1
  refine ⟨by simpa using hs, fun hg => ?_⟩
  have := mt ends (not_not.2 hg)
  rw [not_or] at this
  exact inner this.1 this.2

theorem ends_T (p : letterT) : (¬ Gate p ↔ (p : ℝ × ℝ) = (-1, 1) ∨ (p : ℝ × ℝ) = (1, 1) ∨
    (p : ℝ × ℝ) = (0, 0)) ∧ (Gate p → Splits p) := by
  have m : (-1, 1) ∈ letterT ∧ (1, 1) ∈ letterT ∧ (0, 0) ∈ letterT ∧ (0, 1) ∈ letterT := by
    simp only [mem_T]; norm_num
  have inner : ¬ ((p : ℝ × ℝ) = (-1, 1) ∨ (p : ℝ × ℝ) = (1, 1) ∨ (p : ℝ × ℝ) = (0, 0)) →
      Splits p := by
    obtain ⟨⟨a, b⟩, hp⟩ := p
    intro hn
    simp only [Prod.mk.injEq, not_or, not_and] at hn
    obtain ⟨n1, n2, n3⟩ := hn
    rcases (mem_T _).1 hp with ⟨h, h0, h1⟩ | ⟨h, h0, h1⟩ <;> simp only at h h0 h1 <;> subst h
    · -- on the bar, the centre included
      have h0 := lt_of_le_of_ne h0 fun e => n1 e.symm rfl
      have h1 := lt_of_le_of_ne h1 fun e => n2 e rfl
      by_cases ha : a = 0
      · subst ha
        refine splits (fun x => x.1 + x.2) (by fun_prop) _ (fun x hx e => ?_) m.1 m.2.1
          (by norm_num) (by norm_num)
        simp only at e
        rcases (mem_T x).1 hx with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> ext <;> simp only <;> linarith
      · refine splits (fun x => x.1) (by fun_prop) _ (fun x hx e => ?_) m.1 m.2.1 h0 h1
        simp only at e
        rcases (mem_T x).1 hx with ⟨h, -, -⟩ | ⟨h, -, -⟩
        · exact Prod.ext e h
        · exact absurd (e.symm.trans h) ha
    · -- on the stem
      have h0 := lt_of_le_of_ne h0 fun e => n3 rfl e.symm
      rcases h1.eq_or_lt with rfl | h1
      · refine splits (fun x => x.1 + x.2) (by fun_prop) _ (fun x hx e => ?_) m.1 m.2.1
          (by norm_num) (by norm_num)
        simp only at e
        rcases (mem_T x).1 hx with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> ext <;> simp only <;> linarith
      · refine splits (fun x => x.2) (by fun_prop) _ (fun x hx e => ?_) m.2.2.1 m.2.2.2 h0 h1
        simp only at e
        rcases (mem_T x).1 hx with ⟨h, -, -⟩ | ⟨h, -, -⟩
        · linarith
        · exact Prod.ext h e
  have ends : ((p : ℝ × ℝ) = (-1, 1) ∨ (p : ℝ × ℝ) = (1, 1) ∨ (p : ℝ × ℝ) = (0, 0)) →
      ¬ Gate p := by
    intro hb
    have hc : ((0, 1) : ℝ × ℝ) ∈ letterT \ {(p : ℝ × ℝ)} :=
      ⟨m.2.2.2, by rcases hb with h | h | h <;> rw [h] <;> norm_num⟩
    refine not_gate_of_star p hc ((starConvex_iff_forall_pos hc).2 ?_)
    rintro ⟨x, y⟩ ⟨hx, hn⟩ s t hs ht hst
    rcases (mem_T _).1 hx with ⟨h, k0, k1⟩ | ⟨h, k0, k1⟩ <;> simp only at h k0 k1 <;> subst h
    · refine ⟨(mem_T _).2 (Or.inl ⟨by simpa using hst, ?_, ?_⟩), fun e => ?_⟩
      · simp; nlinarith
      · simp; nlinarith
      · have e : _ = _ := e
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        rcases hb with h | h | h <;> rw [h] at e1 e2 <;> simp at e1 e2 <;> nlinarith
    · refine ⟨(mem_T _).2 (Or.inr ⟨by simp, ?_, ?_⟩), fun e => ?_⟩
      · simp; positivity
      · simp; nlinarith
      · have e : _ = _ := e
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        rcases hb with h | h | h <;> rw [h] at e1 e2 <;> simp at e1 e2
        nlinarith
  exact ⟨⟨fun h => by_contra fun hn => h (inner hn).1, ends⟩,
    fun hg => inner fun h => ends h hg⟩

theorem ends_X (p : letterX) : (¬ Gate p ↔ (p : ℝ × ℝ) = (-1, -1) ∨ (p : ℝ × ℝ) = (1, 1) ∨
    (p : ℝ × ℝ) = (-1, 1) ∨ (p : ℝ × ℝ) = (1, -1)) ∧ (Gate p → Splits p) := by
  have m : (-1, -1) ∈ letterX ∧ (1, 1) ∈ letterX ∧ (-1, 1) ∈ letterX ∧ (1, -1) ∈ letterX ∧
      (0, 0) ∈ letterX := by
    simp only [mem_X]; norm_num
  have inner : ¬ ((p : ℝ × ℝ) = (-1, -1) ∨ (p : ℝ × ℝ) = (1, 1) ∨ (p : ℝ × ℝ) = (-1, 1) ∨
      (p : ℝ × ℝ) = (1, -1)) → Splits p := by
    obtain ⟨⟨a, b⟩, hp⟩ := p
    intro hn
    simp only [Prod.mk.injEq, not_or, not_and] at hn
    obtain ⟨n1, n2, n3, n4⟩ := hn
    by_cases ha : a = 0
    · -- the place where the strokes meet
      have hb : b = 0 := by
        rcases (mem_X _).1 hp with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> simp only at h <;> rw [h, ha]
        exact neg_zero
      subst ha hb
      refine splits (fun x => x.1 + x.2 + |x.1 - x.2|) (by fun_prop) _ (fun x hx e => ?_) m.1 m.2.1
        (by norm_num) (by norm_num)
      simp only [add_zero, sub_zero, abs_zero] at e
      have : x.1 = 0 := by
        rcases (mem_X x).1 hx with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> rw [h] at e
        · simp at e
          linarith
        · have : |x.1 - -x.1| = 0 := by linarith
          have := abs_eq_zero.1 this
          linarith
      rcases (mem_X x).1 hx with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> ext <;> simp [h, this]
    rcases (mem_X _).1 hp with ⟨h, h0, h1⟩ | ⟨h, h0, h1⟩ <;> simp only at h h0 h1 <;> subst h
    · have h0 := lt_of_le_of_ne h0 fun e => n1 e.symm e.symm
      have h1 := lt_of_le_of_ne h1 fun e => n2 e e
      refine splits (fun x => x.1 + x.2) (by fun_prop) _ (fun x hx e => ?_) m.1 m.2.1
        (by simp only; linarith) (by simp only; linarith)
      simp only at e
      rcases (mem_X x).1 hx with ⟨h, -, -⟩ | ⟨h, -, -⟩
      · ext <;> simp only <;> linarith
      · exact absurd (by linarith) ha
    · have h0 := lt_of_le_of_ne h0 fun e => n3 e.symm (by rw [← e, neg_neg])
      have h1 := lt_of_le_of_ne h1 fun e => n4 e (by rw [e])
      refine splits (fun x => x.1 - x.2) (by fun_prop) _ (fun x hx e => ?_) m.2.2.1 m.2.2.2.1
        (by simp only; linarith) (by simp only; linarith)
      simp only at e
      rcases (mem_X x).1 hx with ⟨h, -, -⟩ | ⟨h, -, -⟩
      · exact absurd (by linarith) ha
      · ext <;> simp only <;> linarith
  have ends : ((p : ℝ × ℝ) = (-1, -1) ∨ (p : ℝ × ℝ) = (1, 1) ∨ (p : ℝ × ℝ) = (-1, 1) ∨
      (p : ℝ × ℝ) = (1, -1)) → ¬ Gate p := by
    intro hb
    have hc : ((0, 0) : ℝ × ℝ) ∈ letterX \ {(p : ℝ × ℝ)} :=
      ⟨m.2.2.2.2, by rcases hb with h | h | h | h <;> rw [h] <;> norm_num⟩
    refine not_gate_of_star p hc ((starConvex_iff_forall_pos hc).2 ?_)
    rintro ⟨x, y⟩ ⟨hx, hn⟩ s t hs ht hst
    refine ⟨(mem_X _).2 ?_, fun e => ?_⟩
    · rcases (mem_X _).1 hx with ⟨h, k0, k1⟩ | ⟨h, k0, k1⟩ <;> simp only at h k0 k1 <;> subst h
      · refine Or.inl ⟨by simp, ?_, ?_⟩ <;> simp <;> nlinarith
      · refine Or.inr ⟨by simp, ?_, ?_⟩ <;> simp <;> nlinarith
    · have e : _ = _ := e
      have e1 := congrArg Prod.fst e
      have k : -1 ≤ x ∧ x ≤ 1 := by
        rcases (mem_X _).1 hx with ⟨-, k⟩ | ⟨-, k⟩ <;> exact k
      rcases hb with h | h | h | h <;> rw [h] at e1 <;> simp at e1 <;> nlinarith
  exact ⟨⟨fun h => by_contra fun hn => h (inner hn).1, ends⟩,
    fun hg => inner fun h => ends h hg⟩

/-- To count points of a subset of the plane one may count them in the plane. -/
theorem count {S : Set (ℝ × ℝ)} (F : Finset (ℝ × ℝ)) (hF : ∀ x ∈ F, x ∈ S)
    (h : ∀ p : S, ¬ Gate p ↔ (p : ℝ × ℝ) ∈ F) : {p : S | ¬ Gate p}.ncard = F.card := by
  rw [← ncard_image_of_injective _ Subtype.val_injective, ← ncard_coe_finset F]
  congr 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (h p).1 hp
  · exact fun hx => ⟨⟨x, hF x hx⟩, (h _).2 hx, rfl⟩

theorem same_count {S T : Set (ℝ × ℝ)} (e : S ≃ₜ T) :
    {p : S | ¬ Gate p}.ncard = {p : T | ¬ Gate p}.ncard := by
  rw [← image_not_gates e, ncard_image_of_injective _ e.injective]

theorem count_I : {p : letterI | ¬ Gate p}.ncard = 2 := by
  rw [count {(0, 0), (0, 1)} (by simp [mem_I]) (fun p => by simpa using (ends_I p).1)]
  exact Finset.card_pair (by simp)

theorem count_T : {p : letterT | ¬ Gate p}.ncard = 3 := by
  rw [count {(-1, 1), (1, 1), (0, 0)} (by simp [mem_T]) (fun p => by simpa using (ends_T p).1)]
  rw [Finset.card_eq_three]
  exact ⟨_, _, _, by norm_num, by norm_num, by norm_num, rfl⟩

theorem count_X : {p : letterX | ¬ Gate p}.ncard = 4 := by
  rw [count {(-1, -1), (1, 1), (-1, 1), (1, -1)} (by simp [mem_X])
    (fun p => by simpa using (ends_X p).1)]
  rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
    Finset.card_pair (by norm_num)]

/-- `…/letters`: I, T and X have 2, 3 and 4 points that are no gates, namely the free ends of the
strokes. At every other point, the place where the strokes meet included, the letter falls apart. No
two of the letters are homeomorphic. -/
theorem letters :
    ({p : letterI | ¬ Gate p}.ncard = 2 ∧ {p : letterT | ¬ Gate p}.ncard = 3 ∧
      {p : letterX | ¬ Gate p}.ncard = 4) ∧
    ((∀ p : letterI, ¬ Gate p ↔ (p : ℝ × ℝ) = (0, 0) ∨ (p : ℝ × ℝ) = (0, 1)) ∧
      (∀ p : letterT, ¬ Gate p ↔ (p : ℝ × ℝ) = (-1, 1) ∨ (p : ℝ × ℝ) = (1, 1) ∨
        (p : ℝ × ℝ) = (0, 0)) ∧
      (∀ p : letterX, ¬ Gate p ↔ (p : ℝ × ℝ) = (-1, -1) ∨ (p : ℝ × ℝ) = (1, 1) ∨
        (p : ℝ × ℝ) = (-1, 1) ∨ (p : ℝ × ℝ) = (1, -1))) ∧
    ((∀ p : letterI, Gate p → Splits p) ∧ (∀ p : letterT, Gate p → Splits p) ∧
      (∀ p : letterX, Gate p → Splits p)) ∧
    ((∃ p : letterT, (p : ℝ × ℝ) = (0, 1) ∧ Gate p) ∧
      (∃ p : letterX, (p : ℝ × ℝ) = (0, 0) ∧ Gate p)) ∧
    (IsEmpty (letterI ≃ₜ letterT) ∧ IsEmpty (letterI ≃ₜ letterX) ∧
      IsEmpty (letterT ≃ₜ letterX)) := by
  refine ⟨⟨count_I, count_T, count_X⟩, ⟨fun p => (ends_I p).1, fun p => (ends_T p).1,
    fun p => (ends_X p).1⟩, ⟨fun p => (ends_I p).2, fun p => (ends_T p).2, fun p => (ends_X p).2⟩,
    ⟨⟨⟨(0, 1), (mem_T _).2 (by norm_num)⟩, rfl, ?_⟩,
      ⟨⟨(0, 0), (mem_X _).2 (by norm_num)⟩, rfl, ?_⟩⟩,
    ⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩
  · by_contra h
    have := (ends_T _).1.1 h
    norm_num at this
  · by_contra h
    have := (ends_X _).1.1 h
    norm_num at this
  · have := same_count e
    rw [count_I, count_T] at this
    omega
  · have := same_count e
    rw [count_I, count_X] at this
    omega
  · have := same_count e
    rw [count_T, count_X] at this
    omega

/-! ### Each in the other -/

/-- `…/each-in-the-other`: both assumptions hold, for the subsets that the explanation names, and
`[0, 1]` and `(0, 1)` are not homeomorphic. The ends of `[0, 1]` are no gates, and in `(0, 1)` every
point is one. For sets without a topology the answer is yes: if each of two sets has a subset in
bijection with the other set, there is a bijection between them. -/
theorem each_in_the_other :
    (∃ S : Set (Icc (0 : ℝ) 1), Subtype.val '' S = Ioo (0 : ℝ) 1 ∧
      Nonempty (S ≃ₜ Ioo (0 : ℝ) 1)) ∧
    (∃ S : Set (Ioo (0 : ℝ) 1), Subtype.val '' S = Icc (1 / 4 : ℝ) (3 / 4) ∧
      Nonempty (S ≃ₜ Icc (0 : ℝ) 1)) ∧
    IsEmpty (Icc (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1) ∧
    (¬ Gate (0 : Icc (0 : ℝ) 1) ∧ ¬ Gate (1 : Icc (0 : ℝ) 1) ∧ ∀ p : Ioo (0 : ℝ) 1, Gate p) ∧
    (∀ (A B : Type*) (S : Set A) (T : Set B), Nonempty (S ≃ B) → Nonempty (T ≃ A) →
      Nonempty (A ≃ B)) := by
  have sub : ∀ {S T : Set ℝ}, S ⊆ T → ∃ R : Set T, Subtype.val '' R = S ∧ Nonempty (R ≃ₜ S) := by
    intro S T h
    have e : Subtype.val '' ((Subtype.val : T → ℝ) ⁻¹' S) = S := by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 h]
    exact ⟨Subtype.val ⁻¹' S, e,
      ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr e)⟩⟩
  have scale : Icc (1 / 4 : ℝ) (3 / 4) ≃ₜ Icc (0 : ℝ) 1 :=
    Squeeze.ofFormulas (fun x => 2 * x - 1 / 2) (fun y => y / 2 + 1 / 4) (by fun_prop)
      (by fun_prop) (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) (fun x _ => by ring)
      (fun y _ => by ring)
  refine ⟨sub Ioo_subset_Icc_self, ?_, differ' not_gate_zero gate_open,
    ⟨not_gate_zero, Arche.Developments.SameSpace.Claim3.not_gate_one, gate_open⟩, ?_⟩
  · obtain ⟨R, hR, ⟨e⟩⟩ := sub (S := Icc (1 / 4 : ℝ) (3 / 4)) (T := Ioo (0 : ℝ) 1)
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨R, hR, ⟨e.trans scale⟩⟩
  · rintro A B S T ⟨e⟩ ⟨f⟩
    obtain ⟨g, hg⟩ := Function.Embedding.schroeder_bernstein
      (Subtype.val_injective.comp f.symm.injective) (Subtype.val_injective.comp e.symm.injective)
    exact ⟨Equiv.ofBijective g hg⟩

end Arche.Drills.Items.SameSpace

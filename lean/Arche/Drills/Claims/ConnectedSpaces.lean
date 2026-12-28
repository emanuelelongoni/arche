import Arche.Lessons.SineCurve
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! Certificates for the claims on the page of `top.trace.connected`. "Connected" is taken in the page's own words,
so the empty space is connected. -/

set_option autoImplicit false

open Set Topology

namespace Arche.Drills.Claims.ConnectedSpaces

/-- The space `X` is made of the two parts `A` and `B`: both are open, both are not empty, they have
no point in common, and together they are `X`. -/
def OpenParts {X : Type*} [TopologicalSpace X] (A B : Set X) : Prop :=
  IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∩ B = ∅ ∧ A ∪ B = univ

/-- The page's definition: a space is connected if it is not made of two parts that are both open,
both not empty, and have no point in common. The empty space is connected. -/
def Connected (X : Type*) [TopologicalSpace X] : Prop :=
  ¬ ∃ A B : Set X, OpenParts A B

/-- The page's definition is Mathlib's `PreconnectedSpace`. -/
theorem connected_iff_preconnectedSpace (X : Type*) [TopologicalSpace X] :
    Connected X ↔ PreconnectedSpace X := by
  constructor
  · intro h
    refine ⟨fun U V hU hV hUV hxU hxV => ?_⟩
    by_contra hne
    rw [univ_inter] at hxU hxV hne
    exact h ⟨U, V, hU, hV, hxU, hxV, not_nonempty_iff_eq_empty.1 hne, univ_subset_iff.1 hUV⟩
  · rintro h ⟨A, B, hA, hB, hAn, hBn, hd, hu⟩
    obtain ⟨x, hx⟩ := nonempty_inter hA hB hu hAn hBn
    rw [hd] at hx
    exact hx

/-- A subset, as a space of its own, is connected exactly if it is `IsPreconnected`. -/
theorem connected_coe_iff {X : Type*} [TopologicalSpace X] (s : Set X) :
    Connected s ↔ IsPreconnected s := by
  rw [connected_iff_preconnectedSpace, isPreconnected_iff_preconnectedSpace]

/-- **The lamp.** Let `a ≤ b` and let `P` be a property of the points of `[a, b]`. If each point has
an `ε > 0` such that all points of `[a, b]` nearer than `ε` agree with it about `P`, then all points
agree about `P`. If `a < b`, the lamp is off (`¬ P`) at `a`, on at `b`, and changes once, then
exactly one of the two holds: there is a last moment without light; there is a first with light. -/
theorem lamp (a b : ℝ) (hab : a ≤ b) (P : Icc a b → Prop) :
    ((∀ t : Icc a b, ∃ ε > 0, ∀ u : Icc a b, |(u : ℝ) - t| < ε → (P u ↔ P t)) →
      ∀ t u : Icc a b, P t ↔ P u) ∧
    (a < b → ¬ P ⟨a, left_mem_Icc.2 hab⟩ → P ⟨b, right_mem_Icc.2 hab⟩ →
      (∀ t u : Icc a b, ¬ P t → P u → t < u) →
      ((∃ s : Icc a b, ¬ P s ∧ ∀ t, ¬ P t → t ≤ s) ∨ (∃ s : Icc a b, P s ∧ ∀ t, P t → s ≤ t)) ∧
      ¬ ((∃ s : Icc a b, ¬ P s ∧ ∀ t, ¬ P t → t ≤ s) ∧
        (∃ s : Icc a b, P s ∧ ∀ t, P t → s ≤ t))) := by
  have key : (∀ t : Icc a b, ∃ ε > 0, ∀ u : Icc a b, |(u : ℝ) - t| < ε → (P u ↔ P t)) →
      ∀ t u : Icc a b, P t ↔ P u := by
    intro h t u
    have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    have hc : IsLocallyConstant P := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      obtain ⟨ε, hε, hx⟩ := h x
      filter_upwards [Metric.ball_mem_nhds x hε] with y hy
      exact propext (hx y (by simpa [Subtype.dist_eq, Real.dist_eq] using hy))
    exact iff_of_eq (hc.apply_eq_of_preconnectedSpace t u)
  refine ⟨key, fun _ ha hb hch => ?_⟩
  constructor
  · by_contra hno
    push Not at hno
    obtain ⟨h1, h2⟩ := hno
    refine ha ((key fun t => ?_) _ _ |>.2 hb)
    by_cases ht : P t
    · obtain ⟨v, hv, hvt⟩ := h2 t ht
      refine ⟨t - v, sub_pos.2 hvt, fun u hu => iff_of_true ?_ ht⟩
      by_contra hn
      have h3 : (u : ℝ) < v := hch u v hn hv
      have := (abs_lt.1 hu).1
      linarith
    · obtain ⟨v, hv, hvt⟩ := h1 t ht
      refine ⟨v - t, sub_pos.2 hvt, fun u hu => iff_of_false (fun hn => ?_) ht⟩
      have h3 : (v : ℝ) < u := hch v u hv hn
      have := (abs_lt.1 hu).2
      linarith
  · rintro ⟨⟨s, hs, hs'⟩, u, hu, hu'⟩
    have hsu : (s : ℝ) < u := hch s u hs hu
    let m : Icc a b := ⟨((s : ℝ) + u) / 2, by
      constructor <;> linarith [s.2.1, s.2.2, u.2.1, u.2.2]⟩
    by_cases hm : P m
    · have : (u : ℝ) ≤ (s + u) / 2 := hu' m hm
      linarith
    · have : ((s : ℝ) + u) / 2 ≤ s := hs' m hm
      linarith

/-- Two parts of a space on which a continuous real function is below and above `c`. -/
theorem openParts_of_ne {X : Type*} [TopologicalSpace X] (f : X → ℝ) (hf : Continuous f) (c : ℝ)
    (hne : ∀ x, f x ≠ c) (hl : ∃ x, f x < c) (hg : ∃ x, c < f x) :
    OpenParts {x | f x < c} {x | c < f x} := by
  refine ⟨isOpen_lt hf continuous_const, isOpen_lt continuous_const hf, hl, hg, ?_, ?_⟩
  · ext x
    simpa using fun h : f x < c => h.le
  · ext x
    simpa using lt_or_gt_of_ne (hne x)

/-- **The table.** Every interval of the line (a set that contains with two points all points
between them) is connected; the opening hours of the shop are not; the fractions are not, and those
below `√2` and those above are two open parts; the line without a point is not, with its two sides
as open parts; the plane without a point is; the plane without a line is not, with its two sides as
open parts; the invertible real `2 × 2` matrices are not, with `ad - bc > 0` and `ad - bc < 0` as
open parts; and a space of two points, in which exactly the empty set, one of the points alone and
the whole are open, is connected, and there is such a space. -/
theorem table :
    (∀ s : Set ℝ, (∀ x ∈ s, ∀ y ∈ s, ∀ z, x ≤ z → z ≤ y → z ∈ s) → Connected s) ∧
    ¬ Connected {x : ℝ // (9 ≤ x ∧ x ≤ 12) ∨ (14 ≤ x ∧ x ≤ 18)} ∧
    (¬ Connected ℚ ∧ OpenParts {q : ℚ | (q : ℝ) < √2} {q : ℚ | √2 < (q : ℝ)}) ∧
    (∀ p : ℝ, ¬ Connected {x : ℝ // x ≠ p} ∧
      OpenParts {x : {x : ℝ // x ≠ p} | (x : ℝ) < p} {x : {x : ℝ // x ≠ p} | p < (x : ℝ)}) ∧
    (∀ p : ℝ × ℝ, Connected {x : ℝ × ℝ // x ≠ p}) ∧
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      ¬ Connected {p : ℝ × ℝ // ¬ a * p.1 + b * p.2 = c} ∧
      OpenParts {p : {p : ℝ × ℝ // ¬ a * p.1 + b * p.2 = c} | a * p.1.1 + b * p.1.2 < c}
        {p : {p : ℝ × ℝ // ¬ a * p.1 + b * p.2 = c} | c < a * p.1.1 + b * p.1.2}) ∧
    (¬ Connected {M : Matrix (Fin 2) (Fin 2) ℝ // ∃ N, M * N = 1 ∧ N * M = 1} ∧
      OpenParts
        {M : {M : Matrix (Fin 2) (Fin 2) ℝ // ∃ N, M * N = 1 ∧ N * M = 1} |
          M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 < 0}
        {M : {M : Matrix (Fin 2) (Fin 2) ℝ // ∃ N, M * N = 1 ∧ N * M = 1} |
          0 < M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0}) ∧
    (∀ (X : Type*) [TopologicalSpace X] (p q : X), p ≠ q → (∀ x, x = p ∨ x = q) →
      (∀ U : Set X, IsOpen U ↔ U = ∅ ∨ U = {p} ∨ U = univ) → Connected X) ∧
    (∃ _ : TopologicalSpace Bool,
      ∀ U : Set Bool, IsOpen U ↔ U = ∅ ∨ U = {true} ∨ U = univ) := by
  have no : ∀ {X : Type} [TopologicalSpace X] {A B : Set X}, OpenParts A B →
      ¬ Connected X ∧ OpenParts A B := fun h => ⟨fun hc => hc ⟨_, _, h⟩, h⟩
  refine ⟨fun s hs => ?_, ?_, no ?_, fun p => no ?_, fun p => ?_, fun a b c hab => no ?_, no ?_,
    ?_, ?_⟩
  · rw [connected_coe_iff]
    exact (⟨fun x hx y hy z hz => hs x hx y hy z hz.1 hz.2⟩ : s.OrdConnected).isPreconnected
  · refine (no (openParts_of_ne
      (fun x : {x : ℝ // (9 ≤ x ∧ x ≤ 12) ∨ (14 ≤ x ∧ x ≤ 18)} => (x : ℝ)) continuous_subtypeVal 13 ?_ ?_ ?_)).1
    · rintro ⟨x, hx⟩ (rfl : x = 13)
      norm_num at hx
    · exact ⟨⟨9, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨14, by norm_num⟩, by norm_num⟩
  · refine openParts_of_ne (fun q : ℚ => (q : ℝ)) Rat.continuous_coe_real _
      (fun q hq => irrational_sqrt_two ⟨q, hq⟩) ⟨0, by simp⟩ ⟨2, ?_⟩
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · exact openParts_of_ne (fun x : {x : ℝ // x ≠ p} => (x : ℝ)) continuous_subtypeVal p
      (fun x => x.2) ⟨⟨p - 1, by simp⟩, by simp⟩ ⟨⟨p + 1, by simp⟩, by simp⟩
  · have h : 1 < Module.rank ℝ (ℝ × ℝ) := by
      rw [rank_prod', Module.rank_self]
      exact Cardinal.one_lt_two.trans_eq one_add_one_eq_two.symm
    exact (connected_coe_iff _).2
      (isPathConnected_compl_singleton_of_one_lt_rank h p).isConnected.isPreconnected
  · have hpos : 0 < a * a + b * b := by
      rcases hab with h | h
      · nlinarith [mul_self_pos.2 h, mul_self_nonneg b]
      · nlinarith [mul_self_pos.2 h, mul_self_nonneg a]
    have val : ∀ t : ℝ, a * (t / (a * a + b * b) * a) + b * (t / (a * a + b * b) * b) = t := by
      intro t
      have := hpos.ne'
      calc _ = t / (a * a + b * b) * (a * a + b * b) := by ring
        _ = t := div_mul_cancel₀ _ this
    refine openParts_of_ne (fun p : {p : ℝ × ℝ // ¬ a * p.1 + b * p.2 = c} =>
      a * p.1.1 + b * p.1.2) (by fun_prop) c (fun p => p.2)
      ⟨⟨((c - 1) / (a * a + b * b) * a, (c - 1) / (a * a + b * b) * b), ?_⟩, ?_⟩
      ⟨⟨((c + 1) / (a * a + b * b) * a, (c + 1) / (a * a + b * b) * b), ?_⟩, ?_⟩ <;>
    simp [val]
  · refine openParts_of_ne
      (fun M : {M : Matrix (Fin 2) (Fin 2) ℝ // ∃ N, M * N = 1 ∧ N * M = 1} =>
        M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) ?_ 0 ?_ ?_ ?_
    · have h : ∀ i j, Continuous
          (fun M : {M : Matrix (Fin 2) (Fin 2) ℝ // ∃ N, M * N = 1 ∧ N * M = 1} => M.1 i j) :=
        fun i j => continuous_subtypeVal.matrix_elem i j
      exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
    · intro ⟨M, N, h, _⟩ (h0 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0)
      have := congrArg Matrix.det h
      rw [Matrix.det_mul, Matrix.det_fin_two M, Matrix.det_one] at this
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    · exact ⟨⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by simp [Matrix.one_fin_two],
        by simp [Matrix.one_fin_two]⟩, by simp⟩
    · exact ⟨⟨1, 1, by simp, by simp⟩, by simp⟩
  · rintro X _ p q hpq hX hU ⟨A, B, hA, hB, hAn, hBn, hd, -⟩
    have hp : ∀ U : Set X, IsOpen U → U.Nonempty → p ∈ U := by
      intro U ho hn
      rcases (hU U).1 ho with rfl | rfl | rfl
      · exact absurd hn (by simp)
      · rfl
      · trivial
    have : p ∈ A ∩ B := ⟨hp A hA hAn, hp B hB hBn⟩
    rw [hd] at this
    exact this
  · refine ⟨⟨fun U => false ∈ U → true ∈ U, fun _ => trivial, fun U V hU hV h => ⟨hU h.1, hV h.2⟩,
      fun S hS ⟨U, hU, h⟩ => ⟨U, hU, hS U hU h⟩⟩, fun U => ?_⟩
    change (false ∈ U → true ∈ U) ↔ _
    by_cases h0 : false ∈ U <;> by_cases h1 : true ∈ U <;>
      simp [h0, h1, Set.ext_iff]

/-- **Connected means: with every kind of stones.** A space `X` is connected exactly if for every
family of open sets that covers `X` and any two points `x`, `y` there are finitely many sets
`U 1, …, U n` of the family, `n ≥ 1`, with `x ∈ U 1`, `y ∈ U n`, such that each `U k` with
`1 ≤ k < n` has a point in common with `U (k + 1)`. -/
theorem chains (X : Type*) [TopologicalSpace X] :
    (¬ ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∩ B = ∅ ∧ A ∪ B = univ) ↔
    ∀ F : Set (Set X), (∀ U ∈ F, IsOpen U) → ⋃₀ F = univ → ∀ x y : X,
      ∃ (n : ℕ) (U : ℕ → Set X), 1 ≤ n ∧ (∀ k, 1 ≤ k → k ≤ n → U k ∈ F) ∧ x ∈ U 1 ∧ y ∈ U n ∧
        ∀ k, 1 ≤ k → k < n → (U k ∩ U (k + 1)).Nonempty := by
  constructor
  · intro hX F hF hcov x y
    let R : Set X → Prop := fun V => ∃ (n : ℕ) (U : ℕ → Set X), 1 ≤ n ∧
      (∀ k, 1 ≤ k → k ≤ n → U k ∈ F) ∧ x ∈ U 1 ∧ U n = V ∧
        ∀ k, 1 ≤ k → k < n → (U k ∩ U (k + 1)).Nonempty
    have step : ∀ V W, R V → W ∈ F → (V ∩ W).Nonempty → R W := by
      rintro V W ⟨n, U, hn, hUF, hx, rfl, hU⟩ hW hVW
      refine ⟨n + 1, fun k => if k ≤ n then U k else W, by omega, fun k h1 h2 => ?_, ?_, ?_,
        fun k h1 h2 => ?_⟩
      · by_cases hk : k ≤ n
        · simpa [hk] using hUF k h1 hk
        · simpa [hk] using hW
      · simpa [hn] using hx
      · simp
      · have hk : k ≤ n := by omega
        rcases hk.lt_or_eq with h | rfl
        · simpa [hk, Nat.succ_le_of_lt h] using hU k h1 h
        · simpa using hVW
    have cov : ∀ z : X, ∃ U ∈ F, z ∈ U := fun z => by
      have : z ∈ ⋃₀ F := hcov ▸ mem_univ z
      simpa using this
    by_contra hno
    refine hX ⟨⋃₀ {V | V ∈ F ∧ R V}, ⋃₀ {V | V ∈ F ∧ ¬ R V},
      isOpen_sUnion fun V hV => hF V hV.1, isOpen_sUnion fun V hV => hF V hV.1, ?_, ?_, ?_, ?_⟩
    · obtain ⟨U, hU, hx⟩ := cov x
      exact ⟨x, U, ⟨hU, 1, fun _ => U, le_rfl, fun _ _ _ => hU, hx, rfl,
        fun k h1 h2 => by omega⟩, hx⟩
    · obtain ⟨U, hU, hy⟩ := cov y
      refine ⟨y, U, ⟨hU, ?_⟩, hy⟩
      rintro ⟨n, W, hn, hWF, hx, rfl, hW⟩
      exact hno ⟨n, W, hn, hWF, hx, hy, hW⟩
    · rw [← not_nonempty_iff_eq_empty]
      rintro ⟨z, ⟨V, ⟨_, hV⟩, hzV⟩, W, ⟨hWF, hW⟩, hzW⟩
      exact hW (step V W hV hWF ⟨z, hzV, hzW⟩)
    · refine eq_univ_of_forall fun z => ?_
      obtain ⟨U, hU, hz⟩ := cov z
      by_cases h : R U
      · exact Or.inl ⟨U, ⟨hU, h⟩, hz⟩
      · exact Or.inr ⟨U, ⟨hU, h⟩, hz⟩
  · rintro h ⟨A, B, hA, hB, ⟨x, hx⟩, ⟨y, hy⟩, hd, hu⟩
    have dis : ∀ z, z ∈ A → z ∈ B → False := fun z h1 h2 => by
      have : z ∈ A ∩ B := ⟨h1, h2⟩
      rw [hd] at this
      exact this
    obtain ⟨n, U, hn, hUF, hx1, hyn, hU⟩ := h {A, B} (by rintro U (rfl | rfl) <;> assumption)
      (by simpa using hu) x y
    have all : ∀ k, 1 ≤ k → k ≤ n → U k = A := by
      intro k h1
      induction k, h1 using Nat.le_induction with
      | base =>
        intro h2
        rcases hUF 1 le_rfl h2 with h | h
        · exact h
        · exact (dis x hx (h ▸ hx1)).elim
      | succ k h1 ih =>
        intro h2
        rcases hUF (k + 1) (by omega) h2 with h | h
        · exact h
        · obtain ⟨z, hz1, hz2⟩ := hU k h1 (by omega)
          rw [ih (by omega)] at hz1
          exact (dis z hz1 (h ▸ hz2)).elim
    exact dis y (all n hn le_rfl ▸ hyn) hy

/-- **The rival definitions.** Without "open": a space is not the union of two disjoint non-empty
subsets exactly if it has at most one point. Without "no common point": a space is covered by two
non-empty open sets exactly if it has a point. With "closed" for "open" one gets the same. If the
fractions are divided into two non-empty parts, the parts come as near to each other as one likes.
A space in which any two points can be joined by a path is connected. -/
theorem rivals :
    (∀ X : Type*, (¬ ∃ A B : Set X, A.Nonempty ∧ B.Nonempty ∧ A ∩ B = ∅ ∧ A ∪ B = univ) ↔
      ∀ x y : X, x = y) ∧
    (∀ (X : Type*) [TopologicalSpace X],
      (∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∪ B = univ) ↔
        Nonempty X) ∧
    (∀ (X : Type*) [TopologicalSpace X],
      (∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∩ B = ∅ ∧ A ∪ B = univ) ↔
      ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∩ B = ∅ ∧
        A ∪ B = univ) ∧
    (∀ A B : Set ℚ, A.Nonempty → B.Nonempty → A ∩ B = ∅ → A ∪ B = univ →
      ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, ∃ b ∈ B, |(a : ℝ) - b| < ε) ∧
    (∀ (X : Type*) [TopologicalSpace X],
      (∀ x y : X, ∃ γ : unitInterval → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y) → Connected X) := by
  refine ⟨fun X => ?_, fun X _ => ?_, fun X _ => ?_, fun A B hA hB _ hu ε hε => ?_, fun X _ h => ?_⟩
  · constructor
    · intro h x y
      by_contra hxy
      exact h ⟨{x}, {x}ᶜ, ⟨x, rfl⟩, ⟨y, fun h => hxy h.symm⟩, inter_compl_self _, union_compl_self _⟩
    · rintro h ⟨A, B, ⟨x, hx⟩, ⟨y, hy⟩, hd, -⟩
      have : x ∈ A ∩ B := ⟨hx, h y x ▸ hy⟩
      rw [hd] at this
      exact this
  · constructor
    · rintro ⟨A, -, -, -, ⟨x, -⟩, -⟩
      exact ⟨x⟩
    · rintro ⟨x⟩
      exact ⟨univ, univ, isOpen_univ, isOpen_univ, ⟨x, trivial⟩, ⟨x, trivial⟩, union_self _⟩
  · have compl : ∀ A B : Set X, A ∩ B = ∅ → A ∪ B = univ → Aᶜ = B := fun A B hd hu =>
      (isCompl_iff.2 ⟨disjoint_iff_inter_eq_empty.2 hd, codisjoint_iff.2 hu⟩).compl_eq
    constructor
    · rintro ⟨A, B, hA, hB, hAn, hBn, hd, hu⟩
      refine ⟨A, B, ?_, ?_, hAn, hBn, hd, hu⟩
      · rw [← isOpen_compl_iff, compl A B hd hu]
        exact hB
      · rw [← compl A B hd hu]
        exact hA.isClosed_compl
    · rintro ⟨A, B, hA, hB, hAn, hBn, hd, hu⟩
      refine ⟨A, B, ?_, ?_, hAn, hBn, hd, hu⟩
      · rw [← isClosed_compl_iff, compl A B hd hu]
        exact hB
      · rw [← compl A B hd hu]
        exact hA.isOpen_compl
  · obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    by_contra hno
    push Not at hno
    obtain ⟨n, hn⟩ := exists_nat_gt (|(a : ℝ) - b| / ε)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have hnq : (n : ℚ) ≠ 0 := by
      have := hn0.ne'
      exact_mod_cast this
    have all : ∀ k : ℕ, a + k * ((b - a) / n) ∈ A := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        rcases (hu ▸ mem_univ _ : a + ((k + 1 : ℕ) : ℚ) * ((b - a) / n) ∈ A ∪ B) with h | h
        · exact h
        · exfalso
          have h1 := hno _ ih _ h
          have h2 : ((a + k * ((b - a) / n) : ℚ) : ℝ) -
              ((a + ((k + 1 : ℕ) : ℚ) * ((b - a) / n) : ℚ) : ℝ) = (a - b) / n := by
            push_cast
            ring
          rw [h2, abs_div, abs_of_pos hn0, le_div_iff₀ hn0] at h1
          rw [div_lt_iff₀ hε] at hn
          linarith
    have hbA : b ∈ A := by
      have := all n
      rwa [mul_div_cancel₀ _ hnq, add_sub_cancel] at this
    have := hno b hbA b hb
    rw [sub_self, abs_zero] at this
    linarith
  · rw [connected_iff_preconnectedSpace]
    rcases isEmpty_or_nonempty X with hX | hX
    · infer_instance
    · have : PathConnectedSpace X := ⟨hX, fun x y => by
        obtain ⟨γ, hγ, h0, h1⟩ := h x y
        exact ⟨⟨⟨γ, hγ⟩, h0, h1⟩⟩⟩
      infer_instance

/-- Connected exactly if only the empty set and the whole space are open and closed. -/
theorem b_conn_iff_clopen (X : Type*) [TopologicalSpace X] :
    Connected X ↔ ∀ A : Set X, IsOpen A → IsClosed A → A = ∅ ∨ A = univ := by
  constructor
  · intro h A ho hc
    by_contra! hA
    exact h ⟨A, Aᶜ, ho, hc.isOpen_compl, hA.1, nonempty_compl.2 hA.2,
      inter_compl_self A, union_compl_self A⟩
  · rintro h ⟨A, B, hA, hB, nA, nB, hd, hu⟩
    have hBA : Aᶜ = B := (isCompl_iff.2 ⟨disjoint_iff_inter_eq_empty.2 hd,
      codisjoint_iff_le_sup.2 hu.ge⟩).compl_eq
    rcases h A hA ⟨hBA ▸ hB⟩ with h | h
    · exact nA.ne_empty h
    · rw [← hBA, h, compl_univ] at nB
      exact not_nonempty_empty nB

/-- The page's word agrees with Mathlib's `PreconnectedSpace`. -/
theorem b_conn_iff (X : Type*) [TopologicalSpace X] : Connected X ↔ PreconnectedSpace X := by
  rw [b_conn_iff_clopen, preconnectedSpace_iff_clopen]
  exact ⟨fun h A hA => h A hA.2 hA.1, fun h A ho hc => h A ⟨hc, ho⟩⟩

/-- For subsets the page's word agrees with Mathlib's `IsPreconnected`. -/
theorem b_conn_set_iff {X : Type*} [TopologicalSpace X] (S : Set X) :
    Connected S ↔ IsPreconnected S := by
  rw [b_conn_iff, isPreconnected_iff_preconnectedSpace]

/-- In an open connected subset `U` of the plane any two points are joined by a path that stays in
`U`. And in a connected space a set that is not empty, is open and has an open complement is the
whole space. -/
theorem move :
    (∀ U : Set (ℝ × ℝ), IsOpen U → Connected U → ∀ p ∈ U, ∀ q ∈ U,
      ∃ w : unitInterval → ℝ × ℝ, Continuous w ∧ w 0 = p ∧ w 1 = q ∧ ∀ t, w t ∈ U) ∧
    (∀ (X : Type*) [TopologicalSpace X], Connected X →
      ∀ A : Set X, A.Nonempty → IsOpen A → IsOpen Aᶜ → A = univ) := by
  constructor
  · intro U hU hc p hp q hq
    have h := hU.isConnected_iff_isPathConnected.1 ⟨⟨p, hp⟩, (b_conn_set_iff U).1 hc⟩
    obtain ⟨w, hw⟩ := h.joinedIn p hp q hq
    exact ⟨w, w.continuous, w.source, w.target, hw⟩
  · intro X _ hX A hne ho hc
    exact ((b_conn_iff_clopen X).1 hX A ho ⟨hc⟩).resolve_left hne.ne_empty

/-- The curve `y = sin (1/x)` for `0 < x ≤ 1`, together with the wall. -/
def b_K : Set (ℝ × ℝ) :=
  {p | (0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = Real.sin (1 / p.1)) ∨ (p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1)}

theorem b_K_eq : b_K = SineCurve.curve := by
  ext ⟨x, y⟩
  simp only [b_K, SineCurve.curve, SineCurve.trace, mem_ofPred_eq, mem_union, mem_image, mem_Ioc,
    Prod.mk.injEq, mem_prod, mem_singleton_iff, mem_Icc, one_div]
  constructor
  · rintro (⟨h0, h1, rfl⟩ | h)
    · exact .inl ⟨x, ⟨h0, h1⟩, rfl, rfl⟩
    · exact .inr h
  · rintro (⟨_, ⟨h0, h1⟩, rfl, rfl⟩ | h)
    · exact .inl ⟨h0, h1, rfl⟩
    · exact .inr h

/-- Any two points of the wall are joined inside `K`. -/
theorem b_wall_joined {p : ℝ × ℝ} (hp : p ∈ SineCurve.curve) (h0 : p.1 = 0) :
    JoinedIn SineCurve.curve (0, 0) p := by
  have hW : IsPathConnected (({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
    ((convex_singleton 0).prod (convex_Icc _ _)).isPathConnected ⟨(0, 0), by simp⟩
  refine (hW.joinedIn (0, 0) (by simp) p ?_).mono subset_union_right
  rcases hp with ⟨x, hx, rfl⟩ | h
  · exact absurd h0 hx.1.ne'
  · exact h

/-- Any two points of the curve are joined inside `K`. -/
theorem b_curve_joined {p : ℝ × ℝ} (hp : p ∈ SineCurve.curve) (h0 : 0 < p.1) :
    JoinedIn SineCurve.curve p (1, Real.sin 1) := by
  have hT : IsPathConnected SineCurve.trace := by
    refine ((convex_Ioc (0 : ℝ) 1).isPathConnected ⟨1, by simp⟩).image' ?_
    exact continuousOn_id.prodMk (Real.continuous_sin.comp_continuousOn
      (continuousOn_id.inv₀ fun x hx => hx.1.ne'))
  refine (hT.joinedIn p ?_ _ ⟨1, by simp, by simp⟩).mono subset_union_left
  rcases hp with h | ⟨h, _⟩
  · exact h
  · exact absurd h h0.ne'

/-- The curve and the wall together are connected, and no path in them leads from a point with
`x = 0` to a point with `x > 0`. -/
theorem wall :
    Connected b_K ∧
    ¬ ∃ w : unitInterval → ℝ × ℝ, Continuous w ∧ (∀ t, w t ∈ b_K) ∧
      (w 0).1 = 0 ∧ 0 < (w 1).1 := by
  rw [b_conn_set_iff, b_K_eq]
  refine ⟨SineCurve.curveConnected.isPreconnected, ?_⟩
  rintro ⟨w, hw, hK, h0, h1⟩
  have h : JoinedIn SineCurve.curve (w 0) (w 1) := ⟨⟨⟨w, hw⟩, rfl, rfl⟩, hK⟩
  exact SineCurve.noCrossing
    (((b_wall_joined (hK 0) h0).trans h).trans (b_curve_joined (hK 1) h1))

/-- The two-colour test, with the two-point space `Fin 2` in which every set is open. -/
theorem b_conn_iff_two (X : Type*) [TopologicalSpace X] :
    Connected X ↔ ∀ c : X → Fin 2, Continuous c → ∀ x y, c x = c y := by
  rw [b_conn_iff]
  constructor
  · intro _ c hc x y
    exact hc.isConst_of_preconnectedSpace x y
  · intro h
    refine preconnectedSpace_of_forall_constant fun f hf x y => ?_
    have := h (fun z => if f z then 1 else 0)
      ((continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : Fin 2) else 0)).comp hf)
      x y
    revert this
    cases f x <;> cases f y <;> simp

/-- The test with idempotent functions. -/
theorem b_conn_iff_idem (X : Type*) [TopologicalSpace X] :
    Connected X ↔ ∀ e : X → ℝ, Continuous e → e ^ 2 = e → e = 0 ∨ e = 1 := by
  classical
  constructor
  · intro h e he hee
    have hv : ∀ x, e x = 0 ∨ e x = 1 := fun x => by
      have := congrFun hee x
      simp only [Pi.pow_apply] at this
      have h2 : e x * (e x - 1) = 0 := by linarith [sq (e x)]
      rcases mul_eq_zero.1 h2 with h | h
      · exact .inl h
      · exact .inr (by linarith)
    have ho : IsOpen (e ⁻¹' {1}) := by
      have : e ⁻¹' {1} = e ⁻¹' Ioi (1 / 2) := by
        ext x
        rcases hv x with h | h <;> norm_num [h]
      rw [this]
      exact isOpen_Ioi.preimage he
    rcases (b_conn_iff_clopen X).1 h _ ho (isClosed_singleton.preimage he) with h | h
    · exact .inl (funext fun x => (hv x).resolve_right fun hx => (h ▸ hx : x ∈ (∅ : Set X)))
    · exact .inr (funext fun x => (h ▸ mem_univ x : x ∈ e ⁻¹' {1}))
  · intro h
    rw [b_conn_iff_clopen]
    intro A ho hc
    have hcont : Continuous (A.indicator (1 : X → ℝ)) :=
      continuous_one.indicator (by simp [IsClopen.frontier_eq ⟨hc, ho⟩])
    have hid : A.indicator (1 : X → ℝ) ^ 2 = A.indicator 1 := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx]
    rcases h _ hcont hid with h | h
    · refine .inl (eq_empty_of_forall_notMem fun x hx => ?_)
      simpa [hx] using congrFun h x
    · refine .inr (eq_univ_of_forall fun x => ?_)
      by_contra hx
      simpa [hx] using congrFun h x

/-- Connected sets of real numbers. -/
theorem b_real (S : Set ℝ) :
    Connected S ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ z, x < z → z < y → z ∈ S := by
  rw [b_conn_set_iff, isPreconnected_iff_ordConnected, ordConnected_def]
  constructor
  · intro h x hx y hy z h1 h2
    exact h hx hy ⟨h1.le, h2.le⟩
  · rintro h x hx y hy z ⟨h1, h2⟩
    rcases h1.eq_or_lt with rfl | h1
    · exact hx
    rcases h2.eq_or_lt with rfl | h2
    · exact hy
    exact h x hx y hy z h1 h2

/-- The line without zero is not connected. -/
theorem b_punctured : ¬ Connected {x : ℝ | x ≠ 0} := by
  rw [b_real]
  intro h
  exact h (-1) (by simp) 1 (by simp) 0 (by norm_num) (by norm_num) rfl

/-- One can go everywhere along edges exactly if every division is crossed by an edge. -/
theorem b_graph {V : Type*} (G : SimpleGraph V) :
    (∀ u v, Nonempty (G.Walk u v)) ↔
      ∀ A B : Set V, A.Nonempty → B.Nonempty → A ∩ B = ∅ → A ∪ B = univ →
        ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  constructor
  · rintro h A B ⟨a, ha⟩ ⟨b, hb⟩ hd hu
    obtain ⟨w⟩ := h a b
    have hbA : b ∉ A := fun hA => (hd ▸ ⟨hA, hb⟩ : b ∈ (∅ : Set V))
    obtain ⟨d, _, h1, h2⟩ := w.exists_boundary_dart A ha hbA
    exact ⟨_, h1, _, (hu ▸ mem_univ d.snd : d.snd ∈ A ∪ B).resolve_left h2, d.adj⟩
  · intro h u v
    by_contra hv
    obtain ⟨a, ⟨w⟩, b, hb, hab⟩ := h {x | Nonempty (G.Walk u x)} {x | Nonempty (G.Walk u x)}ᶜ
      ⟨u, ⟨.nil⟩⟩ ⟨v, hv⟩ (inter_compl_self _) (union_compl_self _)
    exact hb ⟨w.concat hab⟩

/-- The neighbours: the test with two colours; the test with sets that are open and closed; the
connected sets of real numbers; the sentence about graphs; the test with functions `e` with
`e ^ 2 = e`; the numbers other than `0`; the intermediate value theorem. -/
theorem neighbours :
    (∀ (X : Type*) [TopologicalSpace X],
      Connected X ↔ ∀ c : X → Fin 2, Continuous c → ∀ x y, c x = c y) ∧
    (∀ s : Set (Fin 2), IsOpen s) ∧
    (∀ (X : Type*) [TopologicalSpace X],
      Connected X ↔ ∀ A : Set X, IsOpen A → IsClosed A → A = ∅ ∨ A = univ) ∧
    (∀ S : Set ℝ, Connected S ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ z, x < z → z < y → z ∈ S) ∧
    (∀ (V : Type*) [Nonempty V] (G : SimpleGraph V),
      (∀ u v, Nonempty (G.Walk u v)) ↔
        ∀ A B : Set V, A.Nonempty → B.Nonempty → A ∩ B = ∅ → A ∪ B = univ →
          ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) ∧
    (∀ (X : Type*) [TopologicalSpace X],
      Connected X ↔ ∀ e : X → ℝ, Continuous e → e ^ 2 = e → e = 0 ∨ e = 1) ∧
    ¬ Connected {x : ℝ | x ≠ 0} ∧
    (∀ (X : Type*) [TopologicalSpace X], Connected X → ∀ f : X → ℝ, Continuous f →
      ∀ x y c, f x < c → c < f y → ∃ z, f z = c) := by
  refine ⟨fun X _ => b_conn_iff_two X, fun s => isOpen_discrete s, fun X _ => b_conn_iff_clopen X,
    b_real, fun V _ G => b_graph G, fun X _ => b_conn_iff_idem X, b_punctured, ?_⟩
  intro X _ hX f hf x y c h1 h2
  have := (b_conn_iff X).1 hX
  exact mem_range_of_exists_le_of_exists_ge hf ⟨x, h1.le⟩ ⟨y, h2.le⟩

/-- The unit circle in the plane. -/
def b_Circle : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}

/-- The opposite point of the circle. -/
def b_opp (x : b_Circle) : b_Circle := ⟨-x.1, by simpa [b_Circle] using x.2⟩

/-- (1) A continuous real function on the unit circle has equal values at two opposite points.
(2) If `X` and `Y` are connected, so is the space of pairs. (3) No bijection from the line to the
plane is continuous in both directions. -/
theorem problems :
    (∀ T : b_Circle → ℝ, Continuous T → ∃ x, T x = T (b_opp x)) ∧
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y],
      Connected X → Connected Y → Connected (X × Y)) ∧
    ¬ ∃ f : ℝ ≃ ℝ × ℝ, Continuous f ∧ Continuous f.symm := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    let c : ℝ → b_Circle := fun t => ⟨(Real.cos t, Real.sin t), by simp [b_Circle]⟩
    have hc : Continuous c := by fun_prop
    have ho : ∀ t, c (t + Real.pi) = b_opp (c t) := fun t => by
      ext <;> simp [c, b_opp]
    have hoo : ∀ x, b_opp (b_opp x) = x := fun x => by ext <;> simp [b_opp]
    let g : ℝ → ℝ := fun t => T (c t) - T (c (t + Real.pi))
    have hg : Continuous g := by fun_prop
    have hs : g (0 + Real.pi) = -g 0 := by simp only [g, ho, hoo]; ring
    obtain ⟨t, ht⟩ : ∃ t, g t = 0 := by
      rcases le_total (g 0) 0 with h | h
      · exact mem_range_of_exists_le_of_exists_ge hg ⟨0, h⟩ ⟨0 + Real.pi, by linarith⟩
      · exact mem_range_of_exists_le_of_exists_ge hg ⟨0 + Real.pi, by linarith⟩ ⟨0, h⟩
    exact ⟨c t, by rw [← ho]; exact sub_eq_zero.1 ht⟩
  · intro X Y _ _ hX hY
    rw [b_conn_iff] at *
    infer_instance
  · rintro ⟨f, _, hf⟩
    have hr : 1 < Module.rank ℝ (ℝ × ℝ) := by
      rw [rank_prod', Module.rank_self, one_add_one_eq_two]
      exact Cardinal.one_lt_two
    have h := (isPathConnected_compl_singleton_of_one_lt_rank hr (f 0)).isConnected.isPreconnected
    have h2 := h.image f.symm hf.continuousOn
    have h3 : f.symm '' {f 0}ᶜ = {x : ℝ | x ≠ 0} := by
      ext x
      simp [Set.mem_image_equiv]
    rw [h3] at h2
    exact b_punctured ((b_conn_set_iff _).2 h2)

end Arche.Drills.Claims.ConnectedSpaces

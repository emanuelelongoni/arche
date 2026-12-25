import Arche.Developments.CountableLists.Claim1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

open Set

namespace Arche.Developments.CountableLists.Claim5

/-!
Certificate for the claim `m5` of `dev.top.base.construct.countable-lists`: the three problems.
-/

/-! ### Rising functions -/

/-- As in the text: give to each set of the family a point of the dense set that lies in it. -/
theorem family_countable {X : Type*} [TopologicalSpace X] {D : Set X} (hc : D.Countable)
    (hD : Dense D) {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i) ∧ (U i).Nonempty)
    (disj : ∀ i j, i ≠ j → U i ∩ U j = ∅) : Countable ι := by
  have pick (i : ι) : ∃ a : D, (a : X) ∈ U i :=
    let ⟨a, ha, haD⟩ := dense_iff_inter_open.1 hD _ (hU i).1 (hU i).2
    ⟨⟨a, haD⟩, ha⟩
  choose a ha using pick
  have : Countable D := hc
  refine Function.Injective.countable (f := a) fun i j h => ?_
  by_contra k
  exact (disj i j k).subset ⟨ha i, h ▸ ha j⟩

/-- `f` jumps at `p`. -/
def JumpsAt (f : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ u v : ℝ, u < v ∧ (∀ x < p, f x ≤ u) ∧ ∀ x > p, v ≤ f x

theorem jumps_countable (f : ℝ → ℝ) : {p | JumpsAt f p}.Countable := by
  have h (p : {p | JumpsAt f p}) := p.2
  choose u v huv hu hv using h
  have key (p q : {p | JumpsAt f p}) (h : p.1 < q.1) : Ioo (u p) (v p) ∩ Ioo (u q) (v q) = ∅ := by
    obtain ⟨x, h1, h2⟩ := exists_between h
    refine eq_empty_of_forall_notMem fun y hy => ?_
    linarith [hv p x h1, hu q x h2, hy.1.2, hy.2.1]
  refine family_countable (countable_range ((↑) : ℚ → ℝ)) Rat.denseRange_cast
    (fun p => Ioo (u p) (v p)) (fun p => ⟨isOpen_Ioo, nonempty_Ioo.2 (huv p)⟩) fun p q h => ?_
  rcases lt_or_gt_of_ne (Subtype.coe_injective.ne h) with h | h
  · exact key p q h
  · rw [inter_comm]
    exact key q p h

/-! ### From many to countably many -/

theorem countable_subcover {X : Type*} [TopologicalSpace X] {B : Set (Set X)} (hc : B.Countable)
    (hB : IsBase B) {F : Set (Set X)} (hF : ∀ U ∈ F, IsOpen U) (cover : ⋃₀ F = univ) :
    ∃ G ⊆ F, G.Countable ∧ ⋃₀ G = univ := by
  have h (V : {V ∈ B | ∃ U ∈ F, V ⊆ U}) := V.2.2
  choose U hU hVU using h
  have : Countable {V ∈ B | ∃ U ∈ F, V ⊆ U} := hc.mono fun V hV => hV.1
  refine ⟨range U, range_subset_iff.2 hU, countable_range U, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨W, hW, hx⟩ := cover.symm.subset (mem_univ x)
  obtain ⟨V, hV, hxV, h⟩ := hB.2 W (hF W hW) x hx
  exact ⟨_, ⟨⟨V, hV, W, hW, h⟩, rfl⟩, hVU _ hxV⟩

/-! ### Endless words -/

/-- The infinite sequences of zeros and ones. The digit at the place `i + 1` is `s i`, since Lean
counts from 0; `false` is the digit 0. -/
def Words : Type := ℕ → Bool

theorem words_ne {s t : Words} (h : s ≠ t) : ∃ i, s i ≠ t i := Function.ne_iff.1 h

open scoped Classical in
/-- `d(s, s) = 0`, and `d(s, t) = 1/k` if `k` is the first place at which `s` and `t` differ. -/
noncomputable def d (s t : Words) : ℝ :=
  if h : s = t then 0 else 1 / ((Nat.find (words_ne h) + 1 : ℕ) : ℝ)

theorem d_self (s : Words) : d s s = 0 := by simp [d]

/-- The definition, read off: the first difference is at the index `i`, so at the place `i + 1`. -/
theorem d_eq {s t : Words} {i : ℕ} (before : ∀ j < i, s j = t j) (at_i : s i ≠ t i) :
    d s t = 1 / ((i + 1 : ℕ) : ℝ) := by
  classical
  have h : s ≠ t := fun h => at_i (h ▸ rfl)
  have : Nat.find (words_ne h) = i :=
    (Nat.find_eq_iff _).2 ⟨at_i, fun j hj => not_not.2 (before j hj)⟩
  rw [d, dite_eq_right h, this]

theorem exists_first {s t : Words} (h : s ≠ t) : ∃ i, (∀ j < i, s j = t j) ∧ s i ≠ t i := by
  classical
  exact ⟨Nat.find (words_ne h), fun j hj => not_not.1 (Nat.find_min (words_ne h) hj),
    Nat.find_spec (words_ne h)⟩

theorem d_nonneg (s t : Words) : 0 ≤ d s t := by
  unfold d
  split_ifs <;> positivity

/-- `d(s, t) < 1/n` says that the first difference comes after the place `n`. -/
theorem d_lt_iff (s t : Words) {n : ℕ} (hn : 1 ≤ n) :
    d s t < 1 / (n : ℝ) ↔ ∀ i < n, s i = t i := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases h : s = t
  · subst h
    simp [d_self, hn']
  · obtain ⟨k, hk, hk'⟩ := exists_first h
    rw [d_eq hk hk', one_div_lt_one_div (by positivity) hn', Nat.cast_lt]
    constructor
    · exact fun h i hi => hk i (by omega)
    · intro h
      by_contra l
      exact hk' (h k (by omega))

theorem d_comm (s t : Words) : d s t = d t s := by
  by_cases h : s = t
  · rw [h]
  · obtain ⟨k, hk, hk'⟩ := exists_first h
    rw [d_eq hk hk', d_eq (fun j hj => (hk j hj).symm) hk'.symm]

theorem d_ultra (s t u : Words) : d s t ≤ max (d s u) (d u t) := by
  by_cases h : s = t
  · subst h
    rw [d_self]
    exact le_max_of_le_left (d_nonneg _ _)
  · obtain ⟨k, hk, hk'⟩ := exists_first h
    rw [d_eq hk hk']
    by_contra l
    obtain ⟨h1, h2⟩ := max_lt_iff.1 (not_le.1 l)
    exact hk' (((d_lt_iff s u (by omega)).1 h1 k (by omega)).trans
      ((d_lt_iff u t (by omega)).1 h2 k (by omega)))

theorem d_eq_zero {s t : Words} (h : d s t = 0) : s = t := by
  by_contra k
  obtain ⟨i, hi, hi'⟩ := exists_first k
  rw [d_eq hi hi'] at h
  have : (0 : ℝ) < 1 / ((i + 1 : ℕ) : ℝ) := by positivity
  linarith

noncomputable instance : MetricSpace Words where
  dist := d
  dist_self := d_self
  dist_comm := d_comm
  dist_triangle s u t := (d_ultra s t u).trans
    (max_le_add_of_nonneg (d_nonneg _ _) (d_nonneg _ _))
  eq_of_dist_eq_zero := d_eq_zero

/-- The sequences with only zeros from some place on. -/
def zerosAtEnd : Set Words := {s | ∃ N, ∀ i ≥ N, s i = false}

/-- All sequences whose first `n` digits are the word `w`. -/
def beginWith {n : ℕ} (w : Fin n → Bool) : Set Words := {s | ∀ i : Fin n, s i = w i}

/-- The sets of all sequences with a given beginning of at least one digit. -/
def beginnings : Set (Set Words) := {V | ∃ n : ℕ, 1 ≤ n ∧ ∃ w : Fin n → Bool, V = beginWith w}

theorem ball_eq (s : Words) {n : ℕ} (hn : 1 ≤ n) :
    Metric.ball s (1 / (n : ℝ)) = {t | ∀ i < n, t i = s i} :=
  ext fun t => d_lt_iff t s hn

/-- Continue a finite word by zeros. -/
def pad (w : Σ n : ℕ, Fin n → Bool) : Words := fun i => if h : i < w.1 then w.2 ⟨i, h⟩ else false

theorem pad_spec {n : ℕ} (w : Fin n → Bool) (i : Fin n) : pad ⟨n, w⟩ i = w i := by simp [pad]

theorem beginWith_eq_ball {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    beginWith w = Metric.ball (pad ⟨n, w⟩) (1 / (n : ℝ)) := by
  rw [ball_eq _ hn]
  ext t
  exact ⟨fun h i hi => (h ⟨i, hi⟩).trans (pad_spec w ⟨i, hi⟩).symm,
    fun h i => (h i i.2).trans (pad_spec w i)⟩

theorem zeros_countable : zerosAtEnd.Countable := by
  refine (countable_range pad).mono ?_
  rintro s ⟨N, hN⟩
  refine ⟨⟨N, fun i => s i⟩, funext fun i => ?_⟩
  by_cases h : i < N
  · simp [pad, h]
  · simp [pad, h, hN i (not_lt.1 h)]

theorem beginnings_countable : beginnings.Countable :=
  (countable_range fun w : Σ n : ℕ, Fin n → Bool => beginWith w.2).mono <| by
    rintro _ ⟨n, _, w, h⟩
    exact ⟨⟨n, w⟩, h.symm⟩

theorem beginnings_base : IsBase beginnings := by
  constructor
  · rintro V ⟨n, hn, w, rfl⟩
    rw [beginWith_eq_ball hn]
    exact Metric.isOpen_ball
  · intro U hU s hs
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU s hs
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    refine ⟨_, ⟨n + 1, by omega, fun i => s i, rfl⟩, fun i => rfl, fun t ht => h ?_⟩
    have : t ∈ Metric.ball s (1 / ((n + 1 : ℕ) : ℝ)) := by
      rw [ball_eq s (by omega)]
      exact fun i hi => ht ⟨i, hi⟩
    exact Metric.ball_subset_ball (by push_cast; exact hn.le) this

theorem zeros_dense : Dense zerosAtEnd := by
  refine dense_iff_inter_open.2 fun U hU ⟨s, hs⟩ => ?_
  obtain ⟨V, ⟨n, _, w, rfl⟩, _, h⟩ := beginnings_base.2 U hU s hs
  exact ⟨pad ⟨n, w⟩, h (pad_spec w), n, fun i hi => by simp [pad, not_lt.2 hi]⟩

/-- The sequence whose `n`-th digit differs from the `n`-th digit of the `n`-th one. -/
theorem not_listed (x : ℕ → Words) : ∃ s : Words, ∀ n, x n ≠ s := by
  refine ⟨fun n => !(x n n), fun n h => ?_⟩
  have := congrFun h n
  simp at this

theorem words_uncountable : ¬ (univ : Set Words).Countable := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_eq_range ⟨fun _ => false, trivial⟩
  obtain ⟨s, hs⟩ := not_listed x
  obtain ⟨n, hn⟩ := hx.subset (mem_univ s)
  exact hs n hn

/-- The claim `m5`. -/
theorem certificate :
    -- (1) in a space with a countable dense subset, a family of non-empty open sets, no two of which
    -- have a point in common, is countable
    (∀ (X : Type*) [TopologicalSpace X] (D : Set X), D.Countable → Dense D →
      ∀ (ι : Type*) (U : ι → Set X), (∀ i, IsOpen (U i) ∧ (U i).Nonempty) →
        (∀ i j, i ≠ j → U i ∩ U j = ∅) → Countable ι) ∧
    -- a rising function jumps at countably many points
    (∀ f : ℝ → ℝ, (∀ x y, x ≤ y → f x ≤ f y) →
      {p : ℝ | ∃ u v : ℝ, u < v ∧ (∀ x < p, f x ≤ u) ∧ ∀ x > p, v ≤ f x}.Countable) ∧
    -- (2) a space with a countable base that is the union of a family of open sets is the union of
    -- countably many of them
    (∀ (X : Type*) [TopologicalSpace X] (B : Set (Set X)), B.Countable → IsBase B →
      ∀ F : Set (Set X), (∀ U ∈ F, IsOpen U) → ⋃₀ F = univ →
        ∃ G ⊆ F, G.Countable ∧ ⋃₀ G = univ) ∧
    -- in the dust the sets `{x}` are open with the union `X`, no proper subfamily has this union,
    -- and the family is not countable
    ((∀ x : Dust, IsOpen ({x} : Set Dust)) ∧
      ⋃₀ (range fun x : Dust => ({x} : Set Dust)) = univ ∧
      (∀ G ⊆ range fun x : Dust => ({x} : Set Dust), ⋃₀ G = univ →
        G = range fun x : Dust => ({x} : Set Dust)) ∧
      ¬ (range fun x : Dust => ({x} : Set Dust)).Countable) ∧
    -- (3) the distance on the sequences of zeros and ones; the index `i` is the place `i + 1`
    ((∀ s : Words, dist s s = 0) ∧
      (∀ (s t : Words) (i : ℕ), (∀ j < i, s j = t j) → s i ≠ t i →
        dist s t = 1 / ((i + 1 : ℕ) : ℝ)) ∧
      -- it is a metric
      (∀ s t : Words, 0 ≤ dist s t ∧ (dist s t = 0 ↔ s = t) ∧ dist s t = dist t s) ∧
      (∀ s t u : Words, dist s t ≤ dist s u + dist u t) ∧
      -- and even more
      (∀ s t u : Words, dist s t ≤ max (dist s u) (dist u t)) ∧
      -- `B(s, 1/n)` consists of the sequences with the same first `n` digits as `s`
      (∀ (s : Words) (n : ℕ), 1 ≤ n →
        Metric.ball s (1 / (n : ℝ)) = {t | ∀ i < n, t i = s i}) ∧
      -- the sequences with only zeros from some place on are countable and dense
      zerosAtEnd.Countable ∧ Dense zerosAtEnd ∧
      -- the sets of all sequences with a given beginning form a countable base
      beginnings.Countable ∧ IsBase beginnings ∧
      -- there are uncountably many sequences
      ¬ (univ : Set Words).Countable) := by
  refine ⟨fun X _ D hc hD ι U hU h => family_countable hc hD U hU h,
    fun f _ => jumps_countable f, fun X _ B hc hB F hF h => countable_subcover hc hB hF h,
    ⟨dust_singleton_open, ?_, fun G hG h => hG.antisymm ?_, fun h => ?_⟩,
    d_self, fun s t i h k => d_eq h k,
    fun s t => ⟨dist_nonneg, dist_eq_zero, dist_comm s t⟩, fun s t u => dist_triangle s u t,
    d_ultra, fun s n hn => ball_eq s hn, zeros_countable, zeros_dense, beginnings_countable,
    beginnings_base, words_uncountable⟩
  · exact eq_univ_of_forall fun x => ⟨{x}, ⟨x, rfl⟩, rfl⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨V, hV, hx⟩ := h.symm.subset (mem_univ x)
    obtain ⟨y, rfl⟩ := hG hV
    obtain rfl : x = y := hx
    exact hV
  · refine dust_not_countable ((h.preimage singleton_injective).mono ?_)
    exact fun x _ => ⟨x, rfl⟩

end Arche.Developments.CountableLists.Claim5

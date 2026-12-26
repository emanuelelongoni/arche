import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Arche.Lessons.Next.N8Choice.WellOrderedReals

/-! Which ordinals embed into the real line (`logic.ordinals.lines`). The ordinal `α`, read as the set
of all smaller ordinals, is `Set.Iio α`. -/

namespace Arche.Lessons.Next.N8Ordinals.Lines

open Set Filter Topology Order

universe u

variable {α : Ordinal.{u}}

/-- The properties of the map in part (b): it preserves `<`, its values lie between `0` and `2`, and
its value at a limit ordinal is the least upper bound of the values before. -/
structure Steps (f : Iio α → ℝ) : Prop where
  strictMono : StrictMono f
  nonneg : ∀ x, 0 ≤ f x
  le_two : ∀ x, f x ≤ 2
  sup : ∀ l : Iio α, IsSuccLimit (l : Ordinal.{u}) → IsLUB (f '' Iio l) (f l)

/-- Step 1: the values of a strictly increasing map form a well-ordered set of real numbers. -/
lemma countable_of_strictMono {f : Iio α → ℝ} (hf : StrictMono f) : (Iio α).Countable := by
  have wo : N8Choice.WellOrderedReals.WellOrderedByUsual (range f) := by
    intro S hS ne
    have ne' : (f ⁻¹' S).Nonempty := by
      obtain ⟨s, hs⟩ := ne
      obtain ⟨x, rfl⟩ := hS hs
      exact ⟨x, hs⟩
    refine ⟨f (wellFounded_lt.min (f ⁻¹' S) ne'), wellFounded_lt.min_mem _ ne', ?_⟩
    intro s hs
    obtain ⟨x, rfl⟩ := hS hs
    exact hf.monotone (not_lt.mp (wellFounded_lt.not_lt_min (f ⁻¹' S) hs))
  have c := N8Choice.WellOrderedReals.countable_of_wellOrdered _ wo
  have : Countable (Iio α) := by
    have := c.to_subtype
    exact (rangeFactorization_injective.mpr hf.injective).countable
  exact countable_coe_iff.mp this

section Construction

variable (e : Iio α → ℕ)

open Classical in
/-- The summand with number `j`: it is `2^{-j}` if the element with number `j` lies before `x`. -/
noncomputable def term (x : Iio α) (j : ℕ) : ℝ := if ∃ y, y < x ∧ e y = j then (1 / 2) ^ j else 0

/-- The map of Step 2. -/
noncomputable def height (x : Iio α) : ℝ := ∑' j, term e x j

variable {e}

lemma term_nonneg (x : Iio α) (j : ℕ) : 0 ≤ term e x j := by
  unfold term; split_ifs <;> positivity

lemma term_le (x : Iio α) (j : ℕ) : term e x j ≤ (1 / 2) ^ j := by
  unfold term; split_ifs
  · exact le_rfl
  · positivity

lemma summable_term (x : Iio α) : Summable (term e x) :=
  Summable.of_nonneg_of_le (term_nonneg x) (term_le x) summable_geometric_two

lemma term_mono {x y : Iio α} (h : x ≤ y) (j : ℕ) : term e x j ≤ term e y j := by
  by_cases p : ∃ z, z < x ∧ e z = j
  · have q : ∃ z, z < y ∧ e z = j := p.imp fun z hz => ⟨hz.1.trans_le h, hz.2⟩
    simp only [term, ite_eq_left p, ite_eq_left q, le_refl]
  · simp only [term, ite_eq_right p]
    exact term_nonneg y j

lemma height_strictMono (he : Function.Injective e) : StrictMono (height e) := by
  intro x y h
  -- the sum for `y` has all summands of the sum for `x`, and the one that belongs to `x`
  refine (summable_term x).tsum_lt_tsum (i := e x) (term_mono h.le) ?_ (summable_term y)
  have p : ¬ ∃ z, z < x ∧ e z = e x := by
    rintro ⟨z, hz, eq⟩
    exact hz.ne (he eq)
  have q : ∃ z, z < y ∧ e z = e x := ⟨x, h, rfl⟩
  simp only [term, ite_eq_right p, ite_eq_left q]
  positivity

/-- Finitely many elements before a limit ordinal have a common upper bound before it. -/
lemma exists_above {l : Iio α} (hl : IsSuccLimit (l : Ordinal.{u})) {S : Set (Iio α)} (fin : S.Finite)
    (hS : ∀ y ∈ S, y < l) : ∃ x < l, ∀ y ∈ S, y < x := by
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨⟨0, hl.pos.trans l.2⟩, hl.pos, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨x, hx, up⟩ := ih fun y hy => hS y (mem_insert_of_mem _ hy)
    have ha : succ (a : Ordinal.{u}) < l := hl.succ_lt (hS a (mem_insert _ _))
    refine ⟨max x ⟨_, ha.trans l.2⟩, max_lt hx ha, ?_⟩
    rintro y (rfl | hy)
    · exact lt_max_of_lt_right (lt_succ (y : Ordinal.{u}))
    · exact lt_max_of_lt_left (up y hy)

lemma height_sup (he : Function.Injective e) {l : Iio α} (hl : IsSuccLimit (l : Ordinal.{u})) :
    IsLUB (height e '' Iio l) (height e l) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (height_strictMono he).monotone (le_of_lt hx)
  refine le_of_forall_sub_le fun ε hε => ?_
  -- finitely many summands have a sum larger than `f(λ) - ε`
  obtain ⟨N, hN⟩ := ((summable_term (e := e) l).hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (sub_lt_self (height e l) hε))).exists
  -- they belong to finitely many elements before `λ`
  have fin : {y | y < l ∧ e y < N}.Finite :=
    ((finite_Iio N).preimage he.injOn).subset fun y hy => hy.2
  obtain ⟨x, hx, up⟩ := exists_above hl fin fun y hy => hy.1
  have same : ∑ j ∈ Finset.range N, term e l j ≤ ∑ j ∈ Finset.range N, term e x j := by
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases p : ∃ y, y < l ∧ e y = j
    · obtain ⟨y, hy, rfl⟩ := p
      have q : ∃ z, z < x ∧ e z = e y := ⟨y, up y ⟨hy, Finset.mem_range.mp hj⟩, rfl⟩
      rw [term, term, ite_eq_left ⟨y, hy, rfl⟩, ite_eq_left q]
    · rw [term, ite_eq_right p]
      exact term_nonneg x j
  exact (hN.le.trans same).trans
    (((summable_term x).sum_le_tsum _ fun j _ => term_nonneg x j).trans (hb ⟨x, hx, rfl⟩))

end Construction

/-- Step 2: every finite or countable ordinal has a map as in (b). -/
theorem exists_steps (hα : (Iio α).Countable) : ∃ f : Iio α → ℝ, Steps f := by
  obtain ⟨e, he⟩ := hα.to_subtype.exists_injective_nat
  refine ⟨height e, height_strictMono he, fun x => tsum_nonneg (term_nonneg x), fun x => ?_,
    fun l hl => height_sup he hl⟩
  exact ((summable_term x).tsum_le_tsum (term_le x) summable_geometric_two).trans
    tsum_geometric_two.le

/-- A sequence of ordinals in which each value occurs finitely often has a strictly increasing part:
take a least value and its last occurrence, then the same among the later members, and so on. -/
lemma exists_increasing (u : ℕ → Iio α) (h : ∀ x, {n | u n = x}.Finite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (u ∘ φ) := by
  have last : ∀ N, ∃ n > N, ∀ m > n, u n < u m := by
    intro N
    have ne : (u '' Ioi N).Nonempty := ⟨_, N + 1, Nat.lt_succ_self N, rfl⟩
    obtain ⟨k, hk, least⟩ := wellFounded_lt.min_mem _ ne
    have low : ∀ m > N, u k ≤ u m := fun m hm => by
      rw [least]
      exact not_lt.mp (wellFounded_lt.not_lt_min _ (mem_image_of_mem u hm))
    obtain ⟨n, hn, top⟩ := (h (u k)).exists_maximal ⟨k, rfl⟩
    have kn : k ≤ n := (le_total k n).elim id fun q => top rfl q
    have hn' : u n = u k := hn
    refine ⟨n, lt_of_lt_of_le hk kn, fun m hm => ?_⟩
    rw [hn']
    refine (low m ((lt_of_lt_of_le hk kn).trans hm)).lt_of_ne fun eq => ?_
    exact absurd (top (show u m = u k from eq.symm) (le_of_lt hm)) (not_le.mpr hm)
  obtain ⟨φ, mono, hφ⟩ := Nat.exists_strictMono_subsequence last
  exact ⟨φ, mono, fun i j hij => hφ i _ (mono hij)⟩

/-- Step 3: if `α` has a largest element, the values of a map as in (b) form a closed bounded set. -/
theorem closed_bounded {f : Iio α → ℝ} (hf : Steps f) {m : Ordinal.{u}} (hm : IsGreatest (Iio α) m) :
    IsClosed (range f) ∧ Bornology.IsBounded (range f) := by
  constructor
  swap
  · refine (Metric.isBounded_Icc (0 : ℝ) 2).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨hf.nonneg x, hf.le_two x⟩
  refine IsSeqClosed.isClosed fun v r hv lim => ?_
  choose u hu using hv
  obtain rfl : f ∘ u = v := funext hu
  by_cases often : ∃ x, {n | u n = x}.Infinite
  · -- a value that occurs infinitely often is the limit
    obtain ⟨x, hx⟩ := often
    refine ⟨x, ?_⟩
    have freq : ∃ᶠ n in atTop, (f ∘ u) n ∈ ({f x} : Set ℝ) :=
      (Nat.frequently_atTop_iff_infinite.mpr hx).mono fun n hn => congrArg f hn
    exact (isClosed_singleton.mem_of_frequently_of_tendsto freq lim).symm
  push Not at often
  obtain ⟨φ, mono, inc⟩ := exists_increasing u often
  -- the least upper bound of the increasing part
  let s : Set Ordinal.{u} := range fun n => (u (φ n) : Ordinal.{u})
  have bdd : BddAbove s := ⟨m, by rintro _ ⟨n, rfl⟩; exact hm.2 (u (φ n)).2⟩
  have lub : IsLUB s (sSup s) := isLUB_csSup (range_nonempty _) bdd
  have lt : sSup s < α :=
    lt_of_le_of_lt (csSup_le (range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact hm.2 (u (φ n)).2)) hm.1
  let l : Iio α := ⟨sSup s, lt⟩
  have below : ∀ n, u (φ n) < l := fun n =>
    lt_of_lt_of_le (inc (Nat.lt_succ_self n)) (show (u (φ (n + 1)) : Ordinal.{u}) ≤ _ from
      lub.1 ⟨n + 1, rfl⟩)
  have approach : ∀ x < l, ∃ n, x < u (φ n) := by
    intro x hx
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (lt_isLUB_iff lub).mp (show (x : Ordinal.{u}) < sSup s from hx)
    exact ⟨n, hn⟩
  have limit : IsSuccLimit (l : Ordinal.{u}) := by
    refine ⟨not_isMin_of_lt (show (u (φ 0) : Ordinal.{u}) < _ from below 0), fun y hy => ?_⟩
    obtain ⟨n, hn⟩ := approach ⟨y, hy.lt.trans l.2⟩ hy.lt
    exact hy.2 (show y < (u (φ n) : Ordinal.{u}) from hn) (below n)
  -- the limit of the values is their least upper bound, and this is `f(λ)`
  have lub_r : IsLUB (range fun n => f (u (φ n))) r :=
    isLUB_of_tendsto_atTop (hf.strictMono.monotone.comp inc.monotone) (lim.comp mono.tendsto_atTop)
  have lub_l : IsLUB (range fun n => f (u (φ n))) (f l) := by
    refine ⟨?_, fun b hb => (hf.sup l limit).2 ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (hf.sup l limit).1 ⟨_, below n, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := approach x hx
      exact (hf.strictMono hn).le.trans (hb ⟨n, rfl⟩)
  exact ⟨l, lub_l.unique lub_r⟩

/-- **logic.ordinals.lines.proof**. (a) A map `α → ℝ` that preserves `<` exists if and only if `α` is
finite or countable. (b) Then there is one with values between `0` and `2` whose value at each limit
ordinal is the least upper bound of the values before. (c) For each map as in (b), if `α` has a largest
element, the set of the values is closed and bounded. -/
theorem lines (α : Ordinal.{u}) :
    ((∃ f : Iio α → ℝ, ∀ x y, x < y → f x < f y) ↔ (Iio α).Countable) ∧
    ((Iio α).Countable → ∃ f : Iio α → ℝ, Steps f) ∧
    ∀ f : Iio α → ℝ, Steps f → (∃ m, IsGreatest (Iio α) m) →
      IsClosed (range f) ∧ Bornology.IsBounded (range f) := by
  refine ⟨⟨fun ⟨f, hf⟩ => countable_of_strictMono fun x y h => hf x y h, fun h => ?_⟩,
    exists_steps, fun f hf ⟨m, hm⟩ => closed_bounded hf hm⟩
  obtain ⟨f, hf⟩ := exists_steps h
  exact ⟨f, fun x y h => hf.strictMono h⟩

end Arche.Lessons.Next.N8Ordinals.Lines

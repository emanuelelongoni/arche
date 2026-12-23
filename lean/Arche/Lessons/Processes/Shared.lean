import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic

/-!
Common definitions and tools for the family `prob.processes`: how a sequence of independent equally
distributed variables splits into one of them and all the others; the arrival times
`Sₙ = T₁ + ⋯ + Tₙ` and the number `N_t = |{n ≥ 1 : Sₙ ≤ t}|`. The waiting times are numbered from
`0` here: `x i` stands for `T_{i+1}`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace Arche.Lessons.Processes.Shared
noncomputable section

/-- One independent coordinate `a` and the others `b k` together: if `f (x, y)` has `x` at the place
`a` and `y k` at the place `b k`, and these are all places, then `f` carries the product of `μ` and
`μ^κ` to `μ^ι`. -/
theorem split_one {X κ ι : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X × (κ → X) → ι → X} {a : ι} {b : κ → ι} (hb : Function.Injective b)
    (hab : ∀ k, a ≠ b k) (all : ∀ i, i = a ∨ ∃ k, i = b k)
    (fa : ∀ p, f p a = p.1) (fb : ∀ p k, f p (b k) = p.2 k) :
    Measurable f ∧
    (μ.prod (Measure.infinitePi fun _ : κ => μ)).map f = Measure.infinitePi fun _ : ι => μ := by
  classical
  have hf : Measurable f := by
    refine measurable_pi_iff.mpr fun i => ?_
    rcases all i with rfl | ⟨k, rfl⟩
    · simp only [fa]; exact measurable_fst
    · simp only [fb]; exact (measurable_pi_apply k).comp measurable_snd
  refine ⟨hf, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hf (.pi s.countable_toSet ht)]
  have e : f ⁻¹' ((s : Set ι).pi t) =
      (if a ∈ s then t a else univ) ×ˢ (((s.preimage b hb.injOn : Finset κ) : Set κ).pi (t ∘ b)) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, Finset.mem_preimage,
      Function.comp]
    constructor
    · intro h
      refine ⟨?_, fun k hk => fb p k ▸ h _ hk⟩
      split_ifs with hs
      · exact fa p ▸ h a hs
      · trivial
    · rintro ⟨h₁, h₂⟩ i hi
      rcases all i with rfl | ⟨k, rfl⟩
      · rw [fa]; simpa [hi] using h₁
      · rw [fb]; exact h₂ k hi
  rw [e, Measure.prod_prod, Measure.infinitePi_pi (t := t ∘ b) _ fun k hk => ht _ (by simpa using hk)]
  have hs : s = s.filter (· = a) ∪ (s.preimage b hb.injOn).image b := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_preimage]
    constructor
    · intro hi
      rcases all i with h | ⟨k, rfl⟩
      · exact .inl ⟨hi, h⟩
      · exact .inr ⟨k, hi, rfl⟩
    · rintro (h | ⟨k, h, rfl⟩)
      · exact h.1
      · exact h
  conv_rhs => rw [hs]
  rw [Finset.prod_union, Finset.prod_image hb.injOn, Finset.prod_filter, Finset.prod_ite_eq']
  · congr 1
    split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro i hi h
    simp only [Finset.mem_filter] at hi
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
    exact hab k (hi.2.symm.trans hk.symm)

/-! ### Arrival times and their number -/

/-- `Sₙ = T₁ + ⋯ + Tₙ`. -/
def arrival (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, x i

/-- `N_t = |{n ≥ 1 : Sₙ ≤ t}|`. -/
def count (x : ℕ → ℝ) (t : ℝ) : ℕ := {n : ℕ | 1 ≤ n ∧ arrival x n ≤ t}.ncard

/-- All waiting times are positive and their sums tend to infinity. -/
def Good (x : ℕ → ℝ) : Prop := (∀ i, 0 < x i) ∧ Tendsto (arrival x) atTop atTop

@[simp] lemma arrival_zero (x : ℕ → ℝ) : arrival x 0 = 0 := by simp [arrival]

lemma arrival_succ (x : ℕ → ℝ) (n : ℕ) : arrival x (n + 1) = arrival x n + x n :=
  Finset.sum_range_succ _ _

lemma Good.strictMono {x : ℕ → ℝ} (h : Good x) : StrictMono (arrival x) :=
  strictMono_nat_of_lt_succ fun n => by rw [arrival_succ]; linarith [h.1 n]

/-- `N_t ≥ n` means `Sₙ ≤ t`. -/
lemma le_count {x : ℕ → ℝ} (h : Good x) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    n ≤ count x t ↔ arrival x n ≤ t := by
  obtain ⟨m, h₁, h₂⟩ : ∃ m, arrival x m ≤ t ∧ t < arrival x (m + 1) := by
    classical
    have ex : ∃ n, t < arrival x n := (h.2.eventually_gt_atTop t).exists
    have pos : Nat.find ex ≠ 0 := fun e => by
      have := Nat.find_spec ex
      rw [e, arrival_zero] at this
      linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero pos
    exact ⟨m, not_lt.mp (Nat.find_min ex (by omega)), by have := Nat.find_spec ex; rwa [hm] at this⟩
  have key (n : ℕ) : arrival x n ≤ t ↔ n ≤ m := by
    constructor
    · intro e; by_contra! g
      linarith [h.strictMono.monotone (show m + 1 ≤ n by omega)]
    · intro e; exact (h.strictMono.monotone e).trans h₁
  have : count x t = m := by
    rw [count, show {n | 1 ≤ n ∧ arrival x n ≤ t} = ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) by
      ext n; simp [key], ncard_coe_finset]
    simp
  rw [this, key]

lemma arrival_count_le {x : ℕ → ℝ} (h : Good x) {t : ℝ} (ht : 0 ≤ t) :
    arrival x (count x t) ≤ t := (le_count h ht _).mp le_rfl

lemma lt_arrival_count {x : ℕ → ℝ} (h : Good x) {t : ℝ} (ht : 0 ≤ t) :
    t < arrival x (count x t + 1) := by
  by_contra! g
  have := (le_count h ht _).mpr g
  omega

/-- `N_t = n` means `Sₙ ≤ t < Sₙ₊₁`. -/
lemma count_eq {x : ℕ → ℝ} (h : Good x) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    count x t = n ↔ arrival x n ≤ t ∧ t < arrival x (n + 1) := by
  rw [← le_count h ht, ← not_le, ← le_count h ht]
  omega

lemma count_mono {x : ℕ → ℝ} (h : Good x) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    count x s ≤ count x t :=
  (le_count h (hs.trans hst) _).mpr ((arrival_count_le h hs).trans hst)

lemma count_zero {x : ℕ → ℝ} (h : Good x) : count x 0 = 0 :=
  (count_eq h le_rfl 0).mpr ⟨by simp, by rw [arrival_succ]; simpa using h.1 0⟩

/-- The counts tend to infinity. -/
lemma tendsto_count {x : ℕ → ℝ} (h : Good x) : Tendsto (count x) atTop atTop :=
  tendsto_atTop.mpr fun n => by
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (arrival x n)] with t ht hn
    exact (le_count h ht n).mpr hn

@[fun_prop] lemma measurable_arrival (n : ℕ) : Measurable fun x : ℕ → ℝ => arrival x n :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

/-- The number of the indices `n` for which an event `E n` happens is measurable. -/
lemma measurable_ncard {X : Type*} [MeasurableSpace X] {E : ℕ → Set X}
    (h : ∀ n, MeasurableSet (E n)) : Measurable fun x => {n | x ∈ E n}.ncard := by
  have pos (k : ℕ) (hk : k ≠ 0) : MeasurableSet {x | {n | x ∈ E n}.ncard = k} := by
    have : {x | {n | x ∈ E n}.ncard = k} =
        ⋃ s ∈ {s : Finset ℕ | s.card = k}, ⋂ n, {x | n ∈ s ↔ x ∈ E n} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
      constructor
      · intro e
        have fin := finite_of_ncard_ne_zero (e ▸ hk)
        exact ⟨fin.toFinset, by rw [← ncard_eq_toFinset_card _ fin, e], fun n => by simp⟩
      · rintro ⟨s, rfl, e⟩
        rw [← ncard_coe_finset]
        congr 1; ext n; exact (e n).symm
    rw [this]
    refine .biUnion (to_countable _) fun s _ => .iInter fun n => ?_
    by_cases hn : n ∈ s <;> simp only [hn, true_iff, false_iff]
    · exact h n
    · exact (h n).compl
  refine measurable_to_countable' fun k => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · have : (fun x => {n | x ∈ E n}.ncard) ⁻¹' {0} =
        (⋃ k ∈ {k : ℕ | k ≠ 0}, {x | {n | x ∈ E n}.ncard = k})ᶜ := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        exists_prop, not_exists, not_and]
      exact ⟨fun e k hk e' => hk (e'.symm.trans e), fun e => by_contra fun e' => e _ e' rfl⟩
    rw [this]
    exact (MeasurableSet.biUnion (to_countable _) fun k hk => pos k hk).compl
  · exact pos k hk

@[fun_prop] lemma measurable_count (t : ℝ) : Measurable fun x : ℕ → ℝ => count x t :=
  measurable_ncard (E := fun n => {x : ℕ → ℝ | 1 ≤ n ∧ arrival x n ≤ t}) fun n =>
    (MeasurableSet.const _).inter (measurableSet_le (measurable_arrival n) measurable_const)

/-! ### Independent positive waiting times -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `T₁, T₂, … > 0` are independent and have the same distribution. -/
structure Times (P : Measure Ω) (T : ℕ → Ω → ℝ) : Prop where
  meas : ∀ i, Measurable (T i)
  pos : ∀ i, ∀ᵐ ω ∂P, 0 < T i ω
  ident : ∀ i, IdentDistrib (T i) (T 0) P P
  indep : iIndepFun T P

namespace Times
variable {T : ℕ → Ω → ℝ} (h : Times P T)
include h

/-- The times cut off at `c`. -/
lemma cut {c : ℝ} (hc : 0 < c) : Times P fun i ω => min (T i ω) c where
  meas i := (h.meas i).min measurable_const
  pos i := (h.pos i).mono fun _ hω => lt_min hω hc
  ident i := (h.ident i).comp (u := fun y => min y c) (measurable_id.min measurable_const)
  indep := h.indep.comp (fun _ y => min y c) fun _ => measurable_id.min measurable_const

/-- The strong law of large numbers for integrable times. -/
lemma strong_law (int : Integrable (T 0) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => arrival (fun i => T i ω) n / n) atTop (𝓝 (∫ ω, T 0 ω ∂P)) :=
  strong_law_ae_real T int (fun _ _ hij => h.indep.indepFun hij) h.ident

lemma integrable_cut {c : ℝ} (hc : 0 < c) : Integrable (fun ω => min (T 0 ω) c) P := by
  have := h.indep.isProbabilityMeasure
  refine Integrable.of_bound ((h.cut hc).meas 0).aestronglyMeasurable c ?_
  filter_upwards [h.pos 0] with ω hω
  rw [Real.norm_of_nonneg (lt_min hω hc).le]
  exact min_le_right _ _

lemma mean_cut_pos {c : ℝ} (hc : 0 < c) : 0 < ∫ ω, min (T 0 ω) c ∂P := by
  have := h.indep.isProbabilityMeasure
  have p := (h.cut hc).pos 0
  rw [integral_pos_iff_support_of_nonneg_ae (p.mono fun _ hω => hω.le) (h.integrable_cut hc)]
  have : (Function.support fun ω => min (T 0 ω) c) =ᵐ[P] univ := by
    filter_upwards [p] with ω hω
    exact ⟨fun _ => trivial, fun _ => hω.ne'⟩
  simp [measure_congr this]

/-- Almost surely all times are positive and `Sₙ → ∞`. -/
lemma good : ∀ᵐ ω ∂P, Good fun i => T i ω := by
  filter_upwards [ae_all_iff.mpr h.pos,
    (h.cut one_pos).strong_law (h.integrable_cut one_pos)] with ω pos l
  refine ⟨pos, tendsto_atTop_mono (f := arrival fun i => min (T i ω) 1) (fun n => ?_)
    ((l.pos_mul_atTop (h.mean_cut_pos one_pos) tendsto_natCast_atTop_atTop).congr' ?_)⟩
  · exact Finset.sum_le_sum fun i _ => min_le_left _ _
  · filter_upwards [eventually_ne_atTop 0] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn)

end Times
end
end Arche.Lessons.Processes.Shared

import Arche.Lessons.Processes.Poisson

/-!
The increments of the Poisson process by the loss of memory: at a fixed time `s` the process starts
afresh. The waiting times are fixed one after the other until the time `s` is reached.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Processes.Memory
open Shared Poisson
noncomputable section

variable {r : ℝ≥0}

/-! ### Step 1: a new start at the time `s` -/

/-- Exponential variables have no memory: under the condition `T > s` the rest `T - s` is again
exponential. -/
lemma memory (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ a in Ioi s, g (a - s) ∂expMeasure r = expMeasure r (Ioi s) * ∫⁻ a, g a ∂expMeasure r := by
  set c := expMeasure r (Ioi s) with hc
  have c0 : c ≠ 0 := by rw [hc, exp_tail hr hs]; simp [Real.exp_pos]
  have ct : c ≠ ∞ := by rw [hc, exp_tail hr hs]; simp
  have ms : Measurable fun a : ℝ => a - s := measurable_id.sub_const s
  let ν := c⁻¹ • ((expMeasure r).restrict (Ioi s)).map fun a => a - s
  have val (t : ℝ) (ht : 0 ≤ t) : ν (Ioi t) = c⁻¹ * expMeasure r (Ioi (s + t)) := by
    rw [smul_apply, Measure.map_apply ms measurableSet_Ioi,
      Measure.restrict_apply (ms measurableSet_Ioi), smul_eq_mul]
    congr 2
    ext a
    simp only [mem_inter_iff, mem_preimage, mem_Ioi]
    constructor
    · rintro ⟨h, -⟩; linarith
    · intro h; exact ⟨by linarith, by linarith⟩
  have : IsProbabilityMeasure ν := ⟨by
    rw [smul_apply, Measure.map_apply ms .univ, preimage_univ, Measure.restrict_apply_univ,
      smul_eq_mul, ENNReal.inv_mul_cancel c0 ct]⟩
  have e : ν = expMeasure r := (exp_iff hr ν).mpr fun t ht => by
    rw [val t ht, hc, exp_tail hr hs, exp_tail hr (add_nonneg hs ht),
      ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_neg, ← Real.exp_add]
    congr 2; ring
  rw [← lintegral_map (f := g) hg ms]
  nth_rw 2 [← e]
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel c0 ct, one_mul]

/-- The waiting times after the time `s`, if there are `n` events until then: the first one is
`Sₙ₊₁ - s`, the others are `T_{n+2}, T_{n+3}, …` -/
def fresh (s : ℝ) (n : ℕ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => arrival x (n + 1) - s
  | i + 1 => x (n + 1 + i)

lemma fresh_zero (s a : ℝ) (y : ℕ → ℝ) : fresh s 0 (cons (a, y)) = cons (a - s, y) := by
  funext i
  cases i with
  | zero => simp [fresh, arrival_cons, cons]
  | succ i => simp [fresh, cons, show 0 + 1 + i = i + 1 by omega]

lemma fresh_succ (s a : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    fresh s (n + 1) (cons (a, y)) = fresh (s - a) n y := by
  funext i
  cases i with
  | zero => simp [fresh, arrival_cons]; ring
  | succ i => simp [fresh, cons, show n + 1 + 1 + i = n + 1 + i + 1 by omega]

lemma measurable_fresh (s : ℝ) (n : ℕ) : Measurable (fresh s n) :=
  measurable_pi_iff.mpr fun i => by
    cases i with
    | zero => exact (measurable_arrival _).sub_const s
    | succ i => exact measurable_pi_apply _

/-- `B` is a condition on the first `n` waiting times. -/
def Past (n : ℕ) (B : Set (ℕ → ℝ)) : Prop := ∀ x y, (∀ i < n, x i = y i) → (x ∈ B ↔ y ∈ B)

/-- Under every condition on `T₁, …, Tₙ` and `Sₙ ≤ s < Sₙ₊₁` the waiting times after `s` are
independent and exponential. The values of `T₁, …, Tₙ` are fixed one after the other. -/
lemma restart (hr : 0 < r) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) (n : ℕ) :
    ∀ (s : ℝ) (B : Set (ℕ → ℝ)), MeasurableSet B → Past n B →
    seqLaw r {x | x ∈ B ∧ arrival x n ≤ s ∧ s < arrival x (n + 1) ∧ fresh s n x ∈ A} =
      seqLaw r {x | x ∈ B ∧ arrival x n ≤ s ∧ s < arrival x (n + 1)} * seqLaw r A := by
  have := prob_exp hr
  have := prob_seq hr
  obtain ⟨mc, c⟩ := cons_law hr
  have split {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
      seqLaw r S = ∫⁻ a, seqLaw r {y | cons (a, y) ∈ S} ∂expMeasure r := by
    nth_rw 1 [← c]
    rw [Measure.map_apply mc hS, Measure.prod_apply (mc hS)]; rfl
  have m1 (n : ℕ) (s : ℝ) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
      MeasurableSet {x | x ∈ B ∧ arrival x n ≤ s ∧ s < arrival x (n + 1)} :=
    hB.inter ((measurableSet_le (measurable_arrival _) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_arrival _)))
  have m2 (n : ℕ) (s : ℝ) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
      MeasurableSet {x | x ∈ B ∧ arrival x n ≤ s ∧ s < arrival x (n + 1) ∧ fresh s n x ∈ A} :=
    hB.inter ((measurableSet_le (measurable_arrival _) measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_arrival _)).inter (measurable_fresh s n hA)))
  induction n with
  | zero =>
    intro s B _ pB
    by_cases h0 : 0 ≤ s ∧ (0 : ℕ → ℝ) ∈ B
    · obtain ⟨hs, h0⟩ := h0
      have all (x : ℕ → ℝ) : x ∈ B := (pB 0 x (by simp)).mp h0
      have e₁ : {x : ℕ → ℝ | x ∈ B ∧ arrival x 0 ≤ s ∧ s < arrival x (0 + 1) ∧ fresh s 0 x ∈ A} =
          {x | s < x 0 ∧ fresh s 0 x ∈ A} := by ext x; simp [all, hs, arrival]
      have e₂ : {x : ℕ → ℝ | x ∈ B ∧ arrival x 0 ≤ s ∧ s < arrival x (0 + 1)} = {x | s < x 0} := by
        ext x; simp [all, hs, arrival]
      have mx : MeasurableSet {x : ℕ → ℝ | s < x 0} :=
        measurableSet_lt measurable_const (measurable_pi_apply 0)
      have law0 : seqLaw r {x | s < x 0} = expMeasure r (Ioi s) := by
        rw [← (waiting_seq hr).law 0, Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi]
        rfl
      have mA : Measurable fun a => seqLaw r {y | cons (a, y) ∈ A} :=
        measurable_measure_prodMk_left (mc hA)
      rw [e₁, e₂, law0]
      change seqLaw r ({x | s < x 0} ∩ fresh s 0 ⁻¹' A) = _
      rw [split (mx.inter (measurable_fresh s 0 hA)), split hA,
        ← memory hr hs mA,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun a => ?_
      by_cases ha : s < a
      · rw [indicator_of_mem (mem_Ioi.mpr ha)]
        congr 1; ext y; simp [fresh_zero, ha, cons]
      · rw [indicator_of_notMem (by simpa using ha)]
        have : {y | cons (a, y) ∈ {x : ℕ → ℝ | s < x 0} ∩ fresh s 0 ⁻¹' A} = ∅ := by
          ext y; simp [cons, ha]
        exact this ▸ measure_empty
    · have no (x : ℕ → ℝ) (hx : x ∈ B) : ¬ 0 ≤ s := fun hs => h0 ⟨hs, (pB 0 x (by simp)).mpr hx⟩
      have e₁ : {x : ℕ → ℝ | x ∈ B ∧ arrival x 0 ≤ s ∧ s < arrival x (0 + 1) ∧ fresh s 0 x ∈ A} =
          ∅ := by ext x; simpa using fun hx hs => absurd hs (no x hx)
      have e₂ : {x : ℕ → ℝ | x ∈ B ∧ arrival x 0 ≤ s ∧ s < arrival x (0 + 1)} = ∅ := by
        ext x; simpa using fun hx hs => absurd hs (no x hx)
      rw [e₁, e₂]; simp
  | succ n ih =>
    intro s B hB pB
    have mm : Measurable fun a => seqLaw r {y | cons (a, y) ∈
        {x | x ∈ B ∧ arrival x (n + 1) ≤ s ∧ s < arrival x (n + 1 + 1)}} :=
      measurable_measure_prodMk_left (mc (m1 (n + 1) s hB))
    rw [split (m2 _ s hB), split (m1 _ s hB), ← lintegral_mul_const _ mm]
    refine lintegral_congr fun a => ?_
    -- `T₁ = a` is fixed
    have i := ih (s - a) {y | cons (a, y) ∈ B} ((mc.comp measurable_prodMk_left) hB)
      fun y z h => pB _ _ fun i hi => by
        cases i with
        | zero => rfl
        | succ i => exact h i (by omega)
    convert i using 2
    · ext y
      simp only [mem_ofPred_eq, arrival_cons, fresh_succ]
      rw [le_sub_iff_add_le', sub_lt_iff_lt_add']
    · congr 1
      ext y
      simp only [mem_ofPred_eq, arrival_cons]
      rw [le_sub_iff_add_le', sub_lt_iff_lt_add']

/-- The waiting times after the time `s`. -/
def renew (s : ℝ) (x : ℕ → ℝ) : ℕ → ℝ := fresh s (count x s) x

lemma measurable_renew (s : ℝ) : Measurable (renew s) :=
  (measurable_from_prod_countable_right (f := fun z : ℕ × (ℕ → ℝ) => fresh s z.1 z.2)
    fun n => measurable_fresh s n).comp ((measurable_count s).prodMk measurable_id)

/-- The path up to the time `s`. -/
def path (s : ℝ≥0) (x : ℕ → ℝ) (u : Iic s) : ℕ := count x (u : ℝ≥0)

lemma measurable_path (s : ℝ≥0) : Measurable (path s) :=
  measurable_pi_iff.mpr fun _ => measurable_count _

/-- The waiting times after `s` are independent of the path up to `s` and have the law of the
original ones: the path up to `s` is determined by `n = N_s` and `T₁, …, Tₙ`. -/
theorem split_at (hr : 0 < r) (s : ℝ≥0) :
    (seqLaw r).map (fun x => (path s x, renew s x)) = ((seqLaw r).map (path s)).prod (seqLaw r) := by
  have := prob_seq hr
  have := (Measure.isProbabilityMeasure_map_iff (measurable_path s).aemeasurable).mpr this
  refine (Measure.prod_eq fun C A hC hA => ?_).symm
  have mE (n : ℕ) : MeasurableSet {x : ℕ → ℝ | count x s = n} :=
    measurable_count _ (measurableSet_singleton n)
  have parts (S : Set (ℕ → ℝ)) (hS : MeasurableSet S) :
      seqLaw r S = ∑' n, seqLaw r (S ∩ {x | count x s = n}) := by
    rw [← measure_iUnion (fun i j hij => ?_) fun n => hS.inter (mE n)]
    · congr 1; ext x; simp
    · exact Set.disjoint_left.mpr fun x hx hy => hij (hx.2.symm.trans hy.2)
  rw [Measure.map_apply ((measurable_path s).prodMk (measurable_renew s)) (hC.prod hA),
    Measure.map_apply (measurable_path s) hC,
    parts _ (((measurable_path s).prodMk (measurable_renew s)) (hC.prod hA)),
    parts _ (measurable_path s hC), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  -- the path up to `s` if `N_s = n`
  let g : (ℕ → ℝ) → Iic s → ℕ := fun x u =>
    {k : ℕ | (1 ≤ k ∧ k ≤ n) ∧ arrival x k ≤ ((u : ℝ≥0) : ℝ)}.ncard
  have mg : Measurable g := measurable_pi_iff.mpr fun u =>
    measurable_ncard (E := fun k => {x : ℕ → ℝ | (1 ≤ k ∧ k ≤ n) ∧ arrival x k ≤ ((u : ℝ≥0) : ℝ)})
      fun k => (MeasurableSet.const _).inter (measurableSet_le (measurable_arrival k) measurable_const)
  have pg : Past n (g ⁻¹' C) := fun x y h => by
    have : g x = g y := by
      funext u
      simp only [g]
      congr 1; ext k
      refine and_congr_right fun hk => ?_
      rw [arrival, arrival, Finset.sum_congr rfl fun i hi =>
        h i ((Finset.mem_range.mp hi).trans_le hk.2)]
    rw [mem_preimage, mem_preimage, this]
  have gp {x : ℕ → ℝ} (h : Good x) (hn : count x s = n) : path s x = g x := by
    funext u
    simp only [path, g, count]
    congr 1; ext k
    simp only [mem_ofPred_eq]
    have : arrival x k ≤ ((u : ℝ≥0) : ℝ) → k ≤ n := fun e => hn ▸ (le_count h s.coe_nonneg k).mpr
      (e.trans (by exact_mod_cast u.2))
    tauto
  have key := restart hr hA n s _ (mg hC) pg
  convert key using 1
  · refine measure_congr ?_
    filter_upwards [good_seq hr] with x h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, b⟩, e⟩
      exact ⟨gp h e ▸ a, ((count_eq h s.coe_nonneg n).mp e).1, ((count_eq h s.coe_nonneg n).mp e).2,
        by rwa [renew, e] at b⟩
    · rintro ⟨a, b, c, d⟩
      have e := (count_eq h s.coe_nonneg n).mpr ⟨b, c⟩
      exact ⟨⟨gp h e ▸ a, by rwa [renew, e]⟩, e⟩
  · congr 1
    refine measure_congr ?_
    filter_upwards [good_seq hr] with x h
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
    rw [← count_eq h s.coe_nonneg n]
    exact and_congr_left fun e => by rw [gp h e]

end
end Arche.Lessons.Processes.Memory

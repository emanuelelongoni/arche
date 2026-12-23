import Arche.Lessons.Processes.MemoryIncrements
import Arche.Lessons.Processes.Multinomial
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic

/-!
The events of a Poisson process with independent colours from a finite set: the events of the
different colours form independent Poisson processes. With two colours this is the first part of
`prob.processes.thinning`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Arche.Lessons.Processes.Colours
open Shared Poisson
noncomputable section

variable {r : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ι : Type*} [Fintype ι] {q : ι → ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {C : ℕ → Ω → ι}

/-- Independent colours `C 0, C 1, …` (of the first, the second, … event), each equal to `i` with the
probability `q i`. -/
structure IsColouring [MeasurableSpace ι] (P : Measure Ω) (q : ι → ℝ≥0) (C : ℕ → Ω → ι) : Prop where
  meas : ∀ k, Measurable (C k)
  law : ∀ k i, P (C k ⁻¹' {i}) = q i
  indep : iIndepFun C P

/-- The number of the events with the colour `i` up to the time `t`: the events up to `t` are the
first `N_t` events. -/
def coloured {ι : Type*} [DecidableEq ι] (N : ℝ≥0 → Ω → ℕ) (C : ℕ → Ω → ι) (i : ι) (t : ℝ≥0) (ω : Ω) : ℕ :=
  ((Finset.range (N t ω)).filter fun k => C k ω = i).card

/-! ### Step 1: one interval -/

/-- The number `K` with the Poisson distribution of mean `a` splits into independent Poisson numbers
with the means `a q i`. -/
lemma split (hq : ∑ i, q i = 1) (a : ℝ≥0) (k : ι → ℕ) :
    poissonMeasure a {∑ i, k i} * (Nat.multinomial Finset.univ k * ∏ i, (q i : ℝ≥0∞) ^ k i) =
      ∏ i, poissonMeasure (a * q i) {k i} := by
  have hq' : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hq
  simp only [poissonMeasure_singleton]
  rw [← ENNReal.ofReal_natCast, Multinomial.multinomial_real,
    ← ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity]
  have e (i : ι) : (q i : ℝ≥0∞) ^ k i = ENNReal.ofReal ((q i : ℝ) ^ k i) := by
    rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  simp only [e]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => by positivity,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have exps : Real.exp (-a) = ∏ i, Real.exp (-(a * q i : ℝ≥0)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
    simp only [NNReal.coe_mul]
    rw [← Finset.mul_sum, hq', mul_one]
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, NNReal.coe_mul, mul_pow] at exps ⊢
  rw [exps, Finset.prod_pow_eq_pow_sum]
  have : ((∑ i, k i).factorial : ℝ) ≠ 0 := by positivity
  field_simp

variable [DecidableEq ι]

/-- The colours of the events with the numbers from `a` to `b - 1`. -/
lemma block [MeasurableSpace ι] [MeasurableSingletonClass ι] (hC : IsColouring P q C) {a b : ℕ} {k : ι → ℕ} (h : ∑ i, k i = b - a) :
    P {ω | ∀ i, (Finset.univ.filter fun l : Finset.Ico a b => C l ω = i).card = k i} =
      Nat.multinomial Finset.univ k * ∏ i, (q i : ℝ≥0∞) ^ k i := by
  rw [← Multinomial.cells (P := P) (A := Finset.Ico a b) (X := fun l => C l) (fun l => hC.meas l)
    (hC.indep.precomp Subtype.val_injective) (C := fun i => {i}) (fun _ => measurableSet_singleton _)
    (fun i j hij => Set.disjoint_singleton.mpr hij) (fun l i => hC.law l i) k (by simp [h])]
  congr 1; ext ω
  refine forall_congr' fun i => ?_
  rw [← Set.ncard_coe_finset]; simp

/-! ### Step 2: several intervals -/

/-- Disjoint blocks of independent variables are independent of each other. -/
lemma group {β E : Type*} [MeasurableSpace E] {κ : β → Type*} {X : (Σ b, κ b) → Ω → E}
    (mX : ∀ p, Measurable (X p)) (h : iIndepFun X P) :
    iIndepFun (fun b ω (l : κ b) => X ⟨b, l⟩ ω) P := by
  have := h.isProbabilityMeasure
  have mc : ∀ b, Measurable fun ω (l : κ b) => X ⟨b, l⟩ ω :=
    fun b => measurable_pi_iff.mpr fun l => mX _
  have inst (b : β) (l : κ b) : IsProbabilityMeasure (P.map (X ⟨b, l⟩)) :=
    (Measure.isProbabilityMeasure_map_iff (mX _).aemeasurable).mpr this
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map mc]
  have e (b : β) : P.map (fun ω (l : κ b) => X ⟨b, l⟩ ω) =
      Measure.infinitePi fun l => P.map (X ⟨b, l⟩) :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map fun l => mX _).mp (h.precomp sigma_mk_injective)
  simp only [e]
  rw [← Measure.infinitePi_map_piCurry (fun b l => P.map (X ⟨b, l⟩)),
    ← (iIndepFun_iff_map_fun_eq_infinitePi_map mX).mp h,
    Measure.map_map (MeasurableEquiv.measurable _) (measurable_pi_iff.mpr mX)]
  rfl

omit [Fintype ι] in
lemma coloured_sub (c : ℕ → ι) (i : ι) {a b : ℕ} (h : a ≤ b) :
    ((Finset.range b).filter fun k => c k = i).card - ((Finset.range a).filter fun k => c k = i).card =
      ((Finset.Ico a b).filter fun k => c k = i).card := by
  simp only [Finset.card_filter, Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le a) h, Nat.add_sub_cancel_left]

omit [Fintype ι] in
lemma block_eq (c : ℕ → ι) (i : ι) (a b : ℕ) :
    ((Finset.Ico a b).filter fun k => c k = i).card =
      (Finset.univ.filter fun l : Finset.Ico a b => c l = i).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact (Finset.sum_coe_sort (Finset.Ico a b) fun k => if c k = i then 1 else 0).symm

/-- The increments determine the values. -/
lemma values {f : ℝ≥0 → ℕ} (h0 : f 0 = 0) (hf : Monotone f) {m : ℕ} {t : Fin (m + 1) → ℝ≥0}
    (t0 : t 0 = 0) (ht : StrictMono t) {n : Fin m → ℕ}
    (h : ∀ j, f (t j.succ) - f (t j.castSucc) = n j) (j : Fin (m + 1)) :
    f (t j) = Fin.partialSum n j := by
  induction j using Fin.induction with
  | zero => simp [t0, h0]
  | succ j ih =>
    have := hf (ht.monotone (Fin.castSucc_lt_succ (i := j)).le)
    rw [Fin.partialSum_succ, ← ih, ← h j]; omega

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The joint distribution of the increments of all colours. -/
theorem joint [IsProbabilityMeasure P] (hN : Increments P r N) (mN : ∀ t, Measurable (N t))
    (pN : ∀ᵐ ω ∂P, N 0 ω = 0 ∧ Monotone fun t => N t ω) (hC : IsColouring P q C)
    (ind : IndepFun (fun ω t => N t ω) (fun ω k => C k ω) P) (hq : ∑ i, q i = 1)
    {m : ℕ} {t : Fin (m + 1) → ℝ≥0} (t0 : t 0 = 0) (ht : StrictMono t) (k : ι → Fin m → ℕ) :
    P {ω | ∀ i j, coloured N C i (t j.succ) ω - coloured N C i (t j.castSucc) ω = k i j} =
      ∏ i, ∏ j : Fin m, poissonMeasure (r * q i * (t j.succ - t j.castSucc)) {k i j} := by
  let n : Fin m → ℕ := fun j => ∑ i, k i j
  let s : Fin (m + 1) → ℕ := Fin.partialSum n
  have sn (j : Fin m) : s j.succ = s j.castSucc + n j := Fin.partialSum_succ n j
  have sm : Monotone s := Fin.monotone_iff_le_succ.mpr fun j => by rw [sn]; omega
  -- a condition for the increments of `N` and one for the colours
  let E₁ : Set (ℝ≥0 → ℕ) := {f | ∀ j : Fin m, f (t j.succ) - f (t j.castSucc) = n j}
  let E₂ : Set (ℕ → ι) := {c | ∀ (j : Fin m) i,
    ((Finset.Ico (s j.castSucc) (s j.succ)).filter fun l => c l = i).card = k i j}
  have m₁ : MeasurableSet E₁ := by
    have : E₁ = ⋂ j : Fin m, {f | f (t j.succ) - f (t j.castSucc) = n j} := by ext; simp [E₁]
    rw [this]
    refine .iInter fun j => ?_
    have : Measurable fun f : ℝ≥0 → ℕ => f (t j.succ) - f (t j.castSucc) :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact this (measurableSet_singleton _)
  have m₂ : MeasurableSet E₂ := by
    have : E₂ = ⋂ j : Fin m, ⋂ i, {c | ((Finset.Ico (s j.castSucc) (s j.succ)).filter
        fun l => c l = i).card = k i j} := by ext; simp [E₂]
    rw [this]
    refine .iInter fun j => .iInter fun i => ?_
    have : Measurable fun c : ℕ → ι =>
        ((Finset.Ico (s j.castSucc) (s j.succ)).filter fun l => c l = i).card := by
      simp only [Finset.card_filter]
      exact Finset.measurable_sum _ fun l _ => Measurable.ite
        (show MeasurableSet {c : ℕ → ι | c l = i} from
          (show Measurable fun c : ℕ → ι => c l from measurable_pi_apply l)
            (measurableSet_singleton i)) measurable_const measurable_const
    exact this (measurableSet_singleton _)
  have e : {ω | ∀ i j, coloured N C i (t j.succ) ω - coloured N C i (t j.castSucc) ω = k i j} =ᵐ[P]
      ((fun ω t => N t ω) ⁻¹' E₁ ∩ (fun ω l => C l ω) ⁻¹' E₂ : Set Ω) := by
    filter_upwards [pN] with ω ⟨h0, hf⟩
    have sub (i : ι) (j : Fin m) :
        coloured N C i (t j.succ) ω - coloured N C i (t j.castSucc) ω =
          ((Finset.Ico (N (t j.castSucc) ω) (N (t j.succ) ω)).filter fun l => C l ω = i).card :=
      coloured_sub (fun l => C l ω) i (hf (ht.monotone (Fin.castSucc_lt_succ (i := j)).le))
    constructor
    · intro h
      have h' (i : ι) (j : Fin m) := (sub i j).symm.trans (h i j)
      have inc (j : Fin m) : N (t j.succ) ω - N (t j.castSucc) ω = n j := by
        rw [← Nat.card_Ico, Finset.card_eq_sum_card_fiberwise (f := fun l => C l ω)
          (t := Finset.univ) fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)]
        exact Finset.sum_congr rfl fun i _ => h' i j
      refine ⟨inc, fun j i => ?_⟩
      have v := values h0 hf t0 ht inc
      have := h' i j
      rwa [v, v] at this
    · rintro ⟨inc, h⟩ i j
      have v := values h0 hf t0 ht inc
      have := sub i j
      rw [v, v] at this
      exact this.trans (h j i)
  have p₁ : P ((fun ω t => N t ω) ⁻¹' E₁) =
      ∏ j : Fin m, poissonMeasure (r * (t j.succ - t j.castSucc)) {n j} := by
    have md (j : Fin m) : Measurable fun ω => N (t j.succ) ω - N (t j.castSucc) ω :=
      (mN _).sub (mN _)
    rw [← Measure.pi_singleton, ← (indep_iff (fun j => (md j).aemeasurable) _).mp (hN m t t0 ht),
      Measure.map_apply (measurable_pi_iff.mpr md) (measurableSet_singleton _)]
    congr 1; ext ω; exact funext_iff.symm
  have p₂ : P ((fun ω l => C l ω) ⁻¹' E₂) = ∏ j : Fin m,
      (Nat.multinomial Finset.univ (fun i => k i j) * ∏ i, (q i : ℝ≥0∞) ^ k i j : ℝ≥0∞) := by
    let κ (j : Fin m) := Finset.Ico (s j.castSucc) (s j.succ)
    have inj : Function.Injective fun p : (Σ j, κ j) => (p.2 : ℕ) := by
      rintro ⟨j, l, hl⟩ ⟨j', l', hl'⟩ (h : l = l')
      subst h
      have a := Finset.mem_Ico.mp hl
      have b := Finset.mem_Ico.mp hl'
      have : j = j' := by
        by_contra ne
        rcases lt_or_gt_of_ne ne with g | g
        · have := sm (show j.succ ≤ j'.castSucc from Fin.le_def.mpr (Fin.lt_def.mp g)); omega
        · have := sm (show j'.succ ≤ j.castSucc from Fin.le_def.mpr (Fin.lt_def.mp g)); omega
      subst this; rfl
    have g := group (fun p => hC.meas _) (hC.indep.precomp inj)
    have := g.measure_inter_preimage_eq_mul Finset.univ (sets := fun j =>
      {c | ∀ i, (Finset.univ.filter fun l : κ j => c l = i).card = k i j})
        fun j _ => (Set.toFinite _).measurableSet
    simp only [Finset.mem_univ, iInter_true] at this
    rw [Finset.prod_congr rfl fun j _ => (block hC (a := s j.castSucc) (b := s j.succ)
      (k := fun i => k i j) (by rw [sn, Nat.add_sub_cancel_left])).symm]
    refine Eq.trans (congrArg P ?_) this
    ext ω
    simp only [mem_preimage, mem_iInter, E₂, mem_ofPred_eq, block_eq]
    rfl
  rw [measure_congr e, ind.measure_inter_preimage_eq_mul _ _ m₁ m₂, p₁, p₂,
    ← Finset.prod_mul_distrib, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [split hq]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_right_comm]

/-- The increments of the different colours are independent, and those of one colour have the
property (a) with the rate `r q i`. -/
lemma grouped [IsProbabilityMeasure P] (hN : Increments P r N) (mN : ∀ t, Measurable (N t))
    (pN : ∀ᵐ ω ∂P, N 0 ω = 0 ∧ Monotone fun t => N t ω) (hC : IsColouring P q C)
    (ind : IndepFun (fun ω t => N t ω) (fun ω k => C k ω) P) (hq : ∑ i, q i = 1)
    (mR : ∀ i t, Measurable (coloured N C i t))
    {m : ℕ} {t : Fin (m + 1) → ℝ≥0} (t0 : t 0 = 0) (ht : StrictMono t) :
    iIndepFun (fun i ω (j : Fin m) =>
      coloured N C i (t j.succ) ω - coloured N C i (t j.castSucc) ω) P ∧
    ∀ i, P.map (fun ω (j : Fin m) =>
      coloured N C i (t j.succ) ω - coloured N C i (t j.castSucc) ω) =
        Measure.pi fun j : Fin m => poissonMeasure (r * q i * (t j.succ - t j.castSucc)) := by
  refine indep_of_values (fun i => measurable_pi_iff.mpr fun j => (mR i _).sub (mR i _)) _
    fun k => ?_
  simp only [Measure.pi_singleton]
  rw [← joint hN mN pN hC ind hq t0 ht k]
  congr 1; ext ω
  exact forall_congr' fun i => funext_iff

omit [Fintype ι] in
lemma measurable_coloured (mN : ∀ t, Measurable (N t)) (hC : IsColouring P q C) (i : ι) (t : ℝ≥0) :
    Measurable (coloured N C i t) := by
  have f : Measurable fun p : ℕ × Ω => ((Finset.range p.1).filter fun k => C k p.2 = i).card := by
    refine measurable_from_prod_countable_right fun n => ?_
    simp only [Finset.card_filter]
    exact Finset.measurable_sum _ fun l _ => Measurable.ite
      (hC.meas l (measurableSet_singleton i)) measurable_const measurable_const
  exact f.comp ((mN t).prodMk measurable_id)

omit [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The paths of the coloured counts are as good as those of the counts. -/
lemma path_coloured {ω : Ω} (h : Jumps.Path fun t => N t ω) (i : ι) :
    Jumps.Path fun t => coloured N C i t ω where
  zero := by simp [coloured, show N 0 ω = 0 from h.zero]
  mono s t hst := Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_subset_range.mpr (h.mono hst)))
  right t := (continuous_of_discreteTopology
    (f := fun n => ((Finset.range n).filter fun k => C k ω = i).card)).continuousAt.comp_continuousWithinAt
      (h.right t)

/-- **The first part of the thinning theorem for finitely many colours.** Colour the events of a
Poisson process independently of each other and of the process, with the probabilities `q i > 0`.
Then the numbers of the events of the different colours are independent Poisson processes with the
rates `r q i`. -/
theorem colours (hr : 0 < r) (pos : ∀ i, 0 < q i) (hq : ∑ i, q i = 1) (hN : IsPoisson P r N)
    (hC : IsColouring P q C) (ind : IndepFun (fun ω t => N t ω) (fun ω k => C k ω) P) :
    iIndepFun (fun i ω t => coloured N C i t ω) P ∧ ∀ i, IsPoisson P (r * q i) (coloured N C i) := by
  have := hC.indep.isProbabilityMeasure
  obtain ⟨T, wait, ae⟩ := hN
  -- a version of `N` that is measurable at each time
  let N' : ℝ≥0 → Ω → ℕ := fun t ω => count (fun i => T i ω) t
  have hN' : IsPoisson P r N' := ⟨T, wait, .of_forall fun _ _ => rfl⟩
  have m' (t : ℝ≥0) : Measurable (N' t) :=
    (measurable_count t).comp (measurable_pi_iff.mpr wait.meas)
  have ind' : IndepFun (fun ω t => N' t ω) (fun ω k => C k ω) P :=
    ind.process_congr_left fun t => ae.mono fun ω h => h t
  have inc := increments_of_seq hr (MemoryIncrements.increments_seq hr) hN'
  have path : ∀ᵐ ω ∂P, Jumps.Path fun t => N' t ω :=
    (wait.good hr).mono fun ω h => Jumps.path_count h
  have p' : ∀ᵐ ω ∂P, N' 0 ω = 0 ∧ Monotone fun t => N' t ω := path.mono fun ω h => ⟨h.zero, h.mono⟩
  have mR := measurable_coloured m' hC
  have eq (i : ι) (t : ℝ≥0) : coloured N' C i t =ᵐ[P] coloured N C i t :=
    ae.mono fun ω h => by simp only [coloured, h, N']
  constructor
  · -- all values at finitely many times are functions of the increments
    refine iIndepFun.process_congr (X := fun i t => coloured N' C i t) ?_ eq
    refine iIndepFun.iIndepFun_process mR fun I J => ?_
    obtain ⟨m, t, j, t0, ht, hj⟩ := Jumps.in_order (Finset.univ.biUnion J)
    have H := (grouped inc m' p' hC ind' hq mR t0 ht).1.precomp
      (Subtype.val_injective (p := fun i => i ∈ I))
    have mem (i : I) (u : J i) : (u : ℝ≥0) ∈ Finset.univ.biUnion J :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, u.2⟩
    let g (i : I) (d : Fin m → ℕ) (u : J i) : ℕ :=
      ∑ l : Fin m, if l.castSucc < j ⟨u, mem i u⟩ then d l else 0
    refine (H.comp g fun i => measurable_of_countable _).congr fun i => ?_
    filter_upwards [path] with ω h
    funext u
    have R := path_coloured (C := C) h (i : ι)
    have := Jumps.sum_increments R.zero R.mono t0 ht (j ⟨u, mem i u⟩)
    rw [hj] at this
    exact this.symm
  · intro i
    have inc' : Increments P (r * q i) (coloured N' C i) := fun m t t0 ht =>
      (indep_iff (fun j => ((mR i _).sub (mR i _)).aemeasurable) _).mpr
        ((grouped inc m' p' hC ind' hq mR t0 ht).2 i)
    have pr : 0 < r * q i := mul_pos hr (pos i)
    obtain ⟨⟨T', w', a'⟩, -⟩ := Jumps.converse pr (MemoryIncrements.increments_seq pr) inc' (mR i)
      (path.mono fun ω h => path_coloured h i)
    refine ⟨T', w', ?_⟩
    filter_upwards [a', ae] with ω h₁ h₂ t
    rw [← h₁ t]; simp only [coloured, h₂, N']

end
end Arche.Lessons.Processes.Colours

import Mathlib.Probability.Moments.Variance
import Arche.Lessons.Concentration.Differences

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace Arche.Lessons.Concentration.Variance

open Shared
open Differences (before past revealed increment)

variable {n : ℕ}

/-- Step 1. The steps of a square integrable martingale are orthogonal. -/
lemma orthogonal {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration (Fin (n + 1)) m0} {M : Fin (n + 1) → Ω → ℝ} (hM : Martingale M ℱ P)
    (h2 : ∀ t, MemLp (M t) 2 P) :
    ∫ ω, (M (Fin.last n) ω - M 0 ω) ^ 2 ∂P =
      ∑ i : Fin n, ∫ ω, (M i.succ ω - M i.castSucc ω) ^ 2 ∂P := by
  let D : Fin n → Ω → ℝ := fun i ω => M i.succ ω - M i.castSucc ω
  have hD (i) : MemLp (D i) 2 P := (h2 _).sub (h2 _)
  have prod (i j) : Integrable (fun ω => D i ω * D j ω) P := (hD i).integrable_mul (hD j)
  have early {i j : Fin n} (h : i < j) : ∫ ω, D i ω * D j ω ∂P = 0 := by
    have hi : StronglyMeasurable[ℱ j.castSucc] (D i) := by
      have h1 : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr h
      have h2 : i.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr h.le
      exact ((hM.stronglyMeasurable _).mono (ℱ.mono h1)).sub
        ((hM.stronglyMeasurable _).mono (ℱ.mono h2))
    have pull := condExp_mul_of_stronglyMeasurable_left hi (prod i j) ((hD j).integrable one_le_two)
    rw [← integral_condExp (ℱ.le j.castSucc)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [pull, increment hM j] with ω h1 h2
    refine h1.trans ?_
    rw [Pi.mul_apply, h2]; simp
  have tele (ω) : M (Fin.last n) ω - M 0 ω = ∑ i, D i ω := by
    have := Fin.sum_univ_castSucc (fun t => M t ω)
    have h := Fin.sum_univ_succ (fun t => M t ω)
    simp only [D, Finset.sum_sub_distrib]; linarith
  simp_rw [tele, sq (∑ i, D i _), Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => prod i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => prod i j, Finset.sum_eq_single i]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun ω => (sq _).symm)
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · simp_rw [mul_comm (D i _)]; exact early h
    · exact early h
  · simp

section Moments
variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {h : α → ℝ}

lemma expand (hh : MemLp h 2 ν) (a : ℝ) :
    ∫ y, (a - h y) ^ 2 ∂ν = a ^ 2 - 2 * a * ∫ y, h y ∂ν + ∫ y, h y ^ 2 ∂ν := by
  have i1 := (hh.integrable one_le_two).const_mul (2 * a)
  have e : ∀ y, (a - h y) ^ 2 = a ^ 2 - 2 * a * h y + h y ^ 2 := fun y => by ring
  have i2 : Integrable (fun y => a ^ 2 - 2 * a * h y) ν := (integrable_const _).sub i1
  simp_rw [e]
  rw [integral_add i2 hh.integrable_sq, integral_sub (integrable_const _) i1, integral_const_mul]
  simp

/-- Two independent variables with one distribution and the mean `z`: `E(U-V)² = 2E(U-z)²`. -/
lemma two_copies (hh : MemLp h 2 ν) :
    ∫ x, ∫ y, (h x - h y) ^ 2 ∂ν ∂ν = 2 * ∫ x, (h x - ∫ y, h y ∂ν) ^ 2 ∂ν := by
  have i1 := (hh.integrable one_le_two).const_mul (2 * ∫ y, h y ∂ν)
  have e1 : ∀ x, h x ^ 2 - 2 * h x * ∫ y, h y ∂ν = h x ^ 2 - (2 * ∫ y, h y ∂ν) * h x :=
    fun x => by ring
  have e2 : ∀ x, (h x - ∫ y, h y ∂ν) ^ 2 = ((∫ y, h y ∂ν) - h x) ^ 2 := fun x => by ring
  simp_rw [expand hh, e2]
  rw [expand hh]
  simp_rw [e1]
  have i2 : Integrable (fun x => h x ^ 2 - (2 * ∫ y, h y ∂ν) * h x) ν := hh.integrable_sq.sub i1
  rw [integral_add i2 (integrable_const _),
    integral_sub hh.integrable_sq i1, integral_const_mul]
  simp; ring

/-- The inequality of Jensen for the square. -/
lemma jensen (hh : MemLp h 2 ν) : (∫ y, h y ∂ν) ^ 2 ≤ ∫ y, h y ^ 2 ∂ν := by
  have := integral_nonneg (μ := ν) (f := fun y => ((∫ y, h y ∂ν) - h y) ^ 2) fun y => sq_nonneg _
  rw [expand hh] at this
  linarith
end Moments

variable {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
  [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, E i) → ℝ}

lemma memLp_mean (S : Set (Fin n)) (hm : Measurable f) (hf : MemLp f 2 (Measure.pi μ)) :
    MemLp (mean μ S f) 2 (Measure.pi μ) :=
  (hf.condExp one_le_two).ae_eq (mean_eq_condExp μ S hm (hf.integrable one_le_two)).symm

/-- For almost all `x` the function stays square integrable when some coordinates are fixed. -/
lemma memLp_fixed (S : Set (Fin n)) (hm : Measurable f) (hf : MemLp f 2 (Measure.pi μ)) :
    ∀ᵐ x ∂Measure.pi μ, MemLp (fun y => f (join S x y)) 2 (Measure.pi μ) := by
  have := (integrable_join μ (S := S) hf.integrable_sq).prod_right_ae
  filter_upwards [this] with x hx
  exact (memLp_two_iff_integrable_sq (hm.comp ((measurable_join S).comp
    (measurable_const.prodMk measurable_id))).aestronglyMeasurable).mpr hx

/-- The estimate of an estimate: only what is known both times counts. -/
lemma mean_mean (S T : Set (Fin n)) (hf : Integrable f (Measure.pi μ)) :
    ∀ᵐ x ∂Measure.pi μ, mean μ S (mean μ T f) x = mean μ (S ∩ T) f x := by
  filter_upwards [(integrable_join μ (S := S ∩ T) hf).prod_right_ae] with x hx
  have := integral_mean μ (S := T) hx
  refine Eq.trans ?_ this
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => congrArg f (funext fun i => ?_))
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp [join, h1, h2]

/-- Means do not increase mean squares. -/
lemma mean_sq_le (S : Set (Fin n)) (hm : Measurable f) (hf : MemLp f 2 (Measure.pi μ)) :
    ∫ x, mean μ S f x ^ 2 ∂Measure.pi μ ≤ ∫ x, f x ^ 2 ∂Measure.pi μ := by
  rw [← integral_mean μ (S := S) hf.integrable_sq]
  refine integral_mono_ae (memLp_mean μ S hm hf).integrable_sq (integrable_mean μ hf.integrable_sq) ?_
  filter_upwards [memLp_fixed μ S hm hf] with x hx using jensen hx

/-- The step `D_i` of the martingale of the estimates. -/
def step (f : (∀ i, E i) → ℝ) (i : Fin n) (x : ∀ i, E i) : ℝ :=
  mean μ (before i.succ) f x - mean μ (before i.castSucc) f x

lemma before_inter (i : Fin n) : before i.succ ∩ {i}ᶜ = before i.castSucc := by
  ext j
  simp only [before, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, Fin.lt_def,
    Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  omega

/-- Step 2, first half: `D_i = E(Y-Z_i | F_i)`, so its mean square is at most that of `Y-Z_i`. -/
lemma step_le (i : Fin n) (hm : Measurable f) (hf : MemLp f 2 (Measure.pi μ)) :
    ∫ x, step μ f i x ^ 2 ∂Measure.pi μ ≤ ∫ x, (f x - mean μ {i}ᶜ f x) ^ 2 ∂Measure.pi μ := by
  have hZ := memLp_mean μ {i}ᶜ hm hf
  have hZm := measurable_mean μ {i}ᶜ hm
  refine (le_of_eq ?_).trans (mean_sq_le μ (before i.succ) (hm.sub hZm) (hf.sub hZ))
  refine integral_congr_ae ?_
  filter_upwards [mean_mean μ (before i.succ) {i}ᶜ (hf.integrable one_le_two),
    (integrable_join μ (S := before i.succ) (hf.integrable one_le_two)).prod_right_ae,
    (integrable_join μ (S := before i.succ) (hZ.integrable one_le_two)).prod_right_ae]
    with x h1 h2 h3
  have : mean μ (before i.succ) (fun x => f x - mean μ {i}ᶜ f x) x = step μ f i x := by
    rw [step, ← before_inter, ← h1]
    exact integral_sub h2 h3
  rw [this]

/-- Step 2, second half: given the other variables, `Y` and `Y_i` are two independent copies. -/
lemma copies (i : Fin n) (hm : Measurable f) (hf : MemLp f 2 (Measure.pi μ)) :
    ∫ x, ∫ y, (f x - f (join {i}ᶜ x y)) ^ 2 ∂Measure.pi μ ∂Measure.pi μ =
      2 * ∫ x, (f x - mean μ {i}ᶜ f x) ^ 2 ∂Measure.pi μ := by
  set T : Set (Fin n) := {i}ᶜ
  have hJ : MemLp (fun p : (∀ i, E i) × (∀ i, E i) => f p.1 - f (join T p.1 p.2)) 2
      ((Measure.pi μ).prod (Measure.pi μ)) :=
    (hf.comp_measurePreserving measurePreserving_fst).sub
      (hf.comp_measurePreserving (preserving_join μ T))
  have hK : Integrable (fun x => ∫ y, (f x - f (join T x y)) ^ 2 ∂Measure.pi μ) (Measure.pi μ) :=
    hJ.integrable_sq.integral_prod_left
  have hZ : Integrable (fun x => (f x - mean μ T f x) ^ 2) (Measure.pi μ) :=
    (hf.sub (memLp_mean μ T hm hf)).integrable_sq
  rw [← integral_mean μ (S := T) hK, ← integral_mean μ (S := T) hZ, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [memLp_fixed μ T hm hf] with x hx
  have jj (y z : ∀ i, E i) : join T (join T x y) z = join T x z := by
    funext j; by_cases h : j ∈ T <;> simp [join, h]
  have a := two_copies hx
  simp only [mean, jj]
  exact a

/-- The variance on the product space is the sum of the mean squares of the steps. -/
lemma variance_steps (hm : Measurable f) (hf : MemLp f 2 (Measure.pi μ)) :
    variance f (Measure.pi μ) = ∑ i, ∫ x, step μ f i x ^ 2 ∂Measure.pi μ := by
  have := orthogonal (revealed μ hm (hf.integrable one_le_two)) fun t => memLp_mean μ _ hm hf
  have last : before (Fin.last n) = univ := eq_univ_of_forall fun i => Fin.castSucc_lt_last i
  have zero : before (0 : Fin (n + 1)) = ∅ := eq_empty_of_forall_notMem fun i hi => by
    simp [before] at hi
  simp only [last, zero, mean_univ, mean_empty] at this
  rw [variance_eq_integral hm.aemeasurable, this]
  rfl

/-- For a sum the steps are `D_i = Y - Z_i = X_i - E(X_i)`. -/
lemma step_sum (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hf : MemLp (fun x : Fin n → ℝ => ∑ j, x j) 2 (Measure.pi ν)) (i : Fin n) (x : Fin n → ℝ) :
    step ν (fun x => ∑ j, x j) i x = ∑ j, x j - mean ν {i}ᶜ (fun x => ∑ j, x j) x := by
  -- each summand has a mean, because the sum with the other places fixed has one
  have int (j : Fin n) : Integrable (fun y : Fin n → ℝ => y j) (Measure.pi ν) := by
    obtain ⟨x, hx⟩ := (memLp_fixed ν {j}ᶜ (by fun_prop) hf).exists
    refine ((hx.integrable one_le_two).sub (integrable_const (∑ k ∈ Finset.univ.erase j, x k))).congr
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_congr (g := fun k => x k) rfl
      fun k hk => by simp [join, Finset.ne_of_mem_erase hk]]
    simp [join]
  have means (S : Set (Fin n)) : mean ν S (fun x => ∑ j, x j) x =
      ∑ j, if j ∈ S then x j else ∫ y, y j ∂Measure.pi ν := by
    simp only [mean]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j ∈ S <;> simp [join, h]
    · intro j _
      by_cases h : j ∈ S <;> simp only [join, h, ite_true, ite_false]
      · exact integrable_const _
      · exact int j
  rw [step, means, means, means, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (j ∈ ·) (before_inter i)
  by_cases e : j = i
  · subst e; simp [before]
  · simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, e, not_false_eq_true, and_true] at h
    simp [h, e]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The common distribution of all `2n` variables. -/
lemma joint {X X' : ∀ i, Ω → E i} (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (ind : iIndepFun (fun p : Fin n × Bool => (if p.2 then X' p.1 else X p.1 : Ω → E p.1)) P)
    (same : ∀ i, P.map (X' i) = P.map (X i)) :
    MeasurePreserving (fun ω => ((fun i => X i ω), fun i => X' i ω)) P
      ((Measure.pi fun i => P.map (X i)).prod (Measure.pi fun i => P.map (X i))) := by
  have := ind.isProbabilityMeasure
  have mX : Measurable fun ω i => X i ω := Measurable.of_eval hX
  have mX' : Measurable fun ω i => X' i ω := Measurable.of_eval hX'
  have i1 : iIndepFun X P := by
    simpa using ind.precomp (g := fun i : Fin n => (i, false)) fun _ _ h => (Prod.ext_iff.mp h).1
  have i2 : iIndepFun X' P := by
    simpa using ind.precomp (g := fun i : Fin n => (i, true)) fun _ _ h => (Prod.ext_iff.mp h).1
  have i3 : IndepFun (fun ω i => X i ω) (fun ω i => X' i ω) P := by
    have := ind.indepFun_finset (Finset.univ.filter fun p => p.2 = false)
      (Finset.univ.filter fun p => p.2 = true)
      (Finset.disjoint_filter.mpr fun p _ h h' => by simp [h] at h')
      (fun p => by rcases p with ⟨i, _ | _⟩ <;> simp [hX, hX'])
    have := this.comp
      (φ := fun z i => z ⟨(i, false), by simp⟩) (ψ := fun z i => z ⟨(i, true), by simp⟩)
      (Measurable.of_eval fun i => measurable_pi_apply _)
      (Measurable.of_eval fun i => measurable_pi_apply _)
    simpa [Function.comp_def] using this
  refine ⟨mX.prodMk mX', ?_⟩
  rw [i3.map_prod_eq_prod_map_map mX.aemeasurable mX'.aemeasurable,
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).mp i1,
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hX' i).aemeasurable).mp i2]
  simp_rw [same]

/-- Both sides of the statement, computed on the product space. -/
lemma transfer {X X' : ∀ i, Ω → E i} (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (ind : iIndepFun (fun p : Fin n × Bool => (if p.2 then X' p.1 else X p.1 : Ω → E p.1)) P)
    (same : ∀ i, P.map (X' i) = P.map (X i)) (hm : Measurable f)
    (hY : Integrable (fun ω => f (fun i => X i ω) ^ 2) P) :
    MemLp f 2 (Measure.pi fun i => P.map (X i)) ∧
    variance (fun ω => f fun i => X i ω) P =
      ∑ i, ∫ x, step (fun i => P.map (X i)) f i x ^ 2 ∂Measure.pi (fun i => P.map (X i)) ∧
    ∀ i, ∫ ω, (f (fun i => X i ω) - f (Function.update (fun i => X i ω) i (X' i ω))) ^ 2 ∂P =
      2 * ∫ x, (f x - mean (fun i => P.map (X i)) {i}ᶜ f x) ^ 2
        ∂Measure.pi (fun i => P.map (X i)) := by
  have := ind.isProbabilityMeasure
  have (i : Fin n) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  have law := joint hX hX' ind same
  have law1 : MeasurePreserving (fun ω i => X i ω) P (Measure.pi fun i => P.map (X i)) :=
    measurePreserving_fst.comp law
  have hf : MemLp f 2 (Measure.pi fun i => P.map (X i)) := by
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable, ← law1.map_eq,
      integrable_map_measure (hm.pow_const 2).aestronglyMeasurable law1.measurable.aemeasurable]
    exact hY
  refine ⟨hf, ?_, fun i => ?_⟩
  · rw [← variance_steps _ hm hf, ← law1.map_eq, variance_map hm.aemeasurable
      law1.measurable.aemeasurable]
    rfl
  · have hJ : MemLp (fun p : (∀ i, E i) × (∀ i, E i) => f p.1 - f (join {i}ᶜ p.1 p.2)) 2
        ((Measure.pi fun i => P.map (X i)).prod (Measure.pi fun i => P.map (X i))) :=
      (hf.comp_measurePreserving measurePreserving_fst).sub
        (hf.comp_measurePreserving (preserving_join _ {i}ᶜ))
    rw [← copies _ i hm hf, ← integral_prod _ hJ.integrable_sq, ← law.map_eq,
      integral_map law.measurable.aemeasurable (by rw [law.map_eq]; exact hJ.integrable_sq.1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have e : join {i}ᶜ (fun i => X i ω) (fun i => X' i ω) =
        Function.update (fun i => X i ω) i (X' i ω) := by
      funext j
      by_cases h : j = i
      · subst h; simp [join]
      · simp [join, h]
    simp only [e]

/-- prob.concentration.variance.proof: the inequality of Efron and Stein. -/
theorem efronStein {X X' : ∀ i, Ω → E i} (hX : ∀ i, Measurable (X i))
    (hX' : ∀ i, Measurable (X' i))
    (ind : iIndepFun (fun p : Fin n × Bool => (if p.2 then X' p.1 else X p.1 : Ω → E p.1)) P)
    (same : ∀ i, P.map (X' i) = P.map (X i)) (hm : Measurable f)
    (hY : Integrable (fun ω => f (fun i => X i ω) ^ 2) P) :
    variance (fun ω => f fun i => X i ω) P ≤ 1 / 2 * ∑ i,
      ∫ ω, (f (fun i => X i ω) - f (Function.update (fun i => X i ω) i (X' i ω))) ^ 2 ∂P := by
  have := ind.isProbabilityMeasure
  have (i : Fin n) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  obtain ⟨hf, v, c⟩ := transfer hX hX' ind same hm hY
  rw [v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [c]
  linarith [step_le (fun i => P.map (X i)) i hm hf]

/-- prob.concentration.variance.proof, the last sentence: equality for a sum. -/
theorem sum_equality {X X' : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hX' : ∀ i, Measurable (X' i))
    (ind : iIndepFun (fun p : Fin n × Bool => if p.2 then X' p.1 else X p.1) P)
    (same : ∀ i, P.map (X' i) = P.map (X i))
    (hY : Integrable (fun ω => (∑ i, X i ω) ^ 2) P) :
    variance (fun ω => ∑ i, X i ω) P = 1 / 2 * ∑ i,
      ∫ ω, (∑ j, X j ω - ∑ j, Function.update (fun j => X j ω) i (X' i ω) j) ^ 2 ∂P := by
  have := ind.isProbabilityMeasure
  have (i : Fin n) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  obtain ⟨hf, v, c⟩ := transfer (f := fun x : Fin n → ℝ => ∑ j, x j) hX hX' ind same
    (by fun_prop) hY
  rw [v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [c]
  simp_rw [step_sum _ hf i]
  ring

/-- prob.concentration.variance.proof: the inequality, and the equality for a sum. -/
theorem both {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} :
    (∀ (E : Fin n → Type*) [∀ i, MeasurableSpace (E i)] (f : (∀ i, E i) → ℝ)
      (X X' : ∀ i, Ω → E i), (∀ i, Measurable (X i)) → (∀ i, Measurable (X' i)) →
      iIndepFun (fun p : Fin n × Bool => (if p.2 then X' p.1 else X p.1 : Ω → E p.1)) P →
      (∀ i, P.map (X' i) = P.map (X i)) → Measurable f →
      Integrable (fun ω => f (fun i => X i ω) ^ 2) P →
      variance (fun ω => f fun i => X i ω) P ≤ 1 / 2 * ∑ i,
        ∫ ω, (f (fun i => X i ω) - f (Function.update (fun i => X i ω) i (X' i ω))) ^ 2 ∂P) ∧
    ∀ X X' : Fin n → Ω → ℝ, (∀ i, Measurable (X i)) → (∀ i, Measurable (X' i)) →
      iIndepFun (fun p : Fin n × Bool => if p.2 then X' p.1 else X p.1) P →
      (∀ i, P.map (X' i) = P.map (X i)) → Integrable (fun ω => (∑ i, X i ω) ^ 2) P →
      variance (fun ω => ∑ i, X i ω) P = 1 / 2 * ∑ i,
        ∫ ω, (∑ j, X j ω - ∑ j, Function.update (fun j => X j ω) i (X' i ω) j) ^ 2 ∂P :=
  ⟨fun _ _ _ _ _ hX hX' ind same hm hY => efronStein hX hX' ind same hm hY,
    fun _ _ hX hX' ind same hY => sum_equality hX hX' ind same hY⟩

end Arche.Lessons.Concentration.Variance

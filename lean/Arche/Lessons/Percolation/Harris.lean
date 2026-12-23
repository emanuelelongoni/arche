import Mathlib
import Arche.Lessons.Percolation.Shared

/-! Harris's inequality: increasing functions of independent edges are positively correlated. First
for finitely many edges by induction, then for all by the convergence of a martingale. -/

noncomputable section
open MeasureTheory unitInterval Set Filter Topology
open scoped Classical
namespace Arche.Lessons.Percolation.Harris
open Arche.Lessons.Percolation.Shared

variable {E : Type*} {p : I}

/-- The functions of the proof: measurable, bounded, and not decreasing if edges are opened. -/
structure Good (f : (E → Bool) → ℝ) : Prop where
  mono : Monotone f
  meas : Measurable f
  bound : ∃ c, ∀ ω, |f ω| ≤ c

lemma integrable_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (m : Measurable f) (b : ∃ c, ∀ ω, |f ω| ≤ c) : Integrable f μ := by
  obtain ⟨c, hc⟩ := b
  exact .of_bound m.aestronglyMeasurable c (.of_forall hc)

lemma Good.integrable {f : (E → Bool) → ℝ} (h : Good f) : Integrable f (law E p) :=
  integrable_of_bound h.meas h.bound

lemma Good.mul_bound {f g : (E → Bool) → ℝ} (hf : Good f) (hg : Good g) :
    ∃ c, ∀ ω, |f ω * g ω| ≤ c := by
  obtain ⟨c, hc⟩ := hf.bound
  obtain ⟨d, hd⟩ := hg.bound
  exact ⟨c * d, fun ω => by
    rw [abs_mul]
    exact mul_le_mul (hc ω) (hd ω) (abs_nonneg _) ((abs_nonneg _).trans (hc ω))⟩

/-- The states on `S` and outside of `S` may be chosen one after the other. -/
lemma integral_mix (S : Set E) {f : (E → Bool) → ℝ} (m : Measurable f)
    (b : ∃ c, ∀ ω, |f ω| ≤ c) :
    ∫ ω, f ω ∂law E p = ∫ x, ∫ y, f (mix S x y) ∂law E p ∂law E p := by
  have mm := measurable_mix S
  conv_lhs => rw [← map_mix S]
  rw [integral_map mm.aemeasurable m.aestronglyMeasurable]
  exact integral_prod (fun z : (E → Bool) × (E → Bool) => f (mix S z.1 z.2))
    (integrable_of_bound (m.comp mm) (b.imp fun c h z => h _))

/-! ### Step 1: finitely many edges -/

lemma integral_coin (h : Bool → ℝ) : ∫ b, h b ∂coin p = p * h true + (1 - p) * h false := by
  rw [integral_fintype .of_finite, Fintype.sum_bool]
  simp only [measureReal_def, coin_true, coin_false, smul_eq_mul]
  rw [ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]

/-- One edge: the mean value of `(f X - f Y) (g X - g Y)` for two independent copies `X, Y` of its
state. -/
lemma one_edge {f g : Bool → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∫ b, f b ∂coin p) * (∫ b, g b ∂coin p) ≤ ∫ b, f b * g b ∂coin p := by
  have pos : 0 ≤ ∫ x, ∫ y, (f x - f y) * (g x - g y) ∂coin p ∂coin p := by
    refine integral_nonneg fun x => integral_nonneg fun y => ?_
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
    · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))
  have eq : ∫ x, ∫ y, (f x - f y) * (g x - g y) ∂coin p ∂coin p =
      2 * ∫ b, f b * g b ∂coin p - 2 * ((∫ b, f b ∂coin p) * ∫ b, g b ∂coin p) := by
    simp only [integral_coin]; ring
  linarith

/-- The mean value may be taken over the other edges first and then over the edge `e`. -/
lemma integral_one (e : E) {f : (E → Bool) → ℝ} (m : Measurable f) (b : ∃ c, ∀ ω, |f ω| ≤ c) :
    ∫ ω, f ω ∂law E p = ∫ b, ∫ ω, f (Function.update ω e b) ∂law E p ∂coin p := by
  have u : ∀ x y : E → Bool, mix {e} x y = Function.update y e (x e) := fun x y => by
    funext i
    by_cases h : i = e
    · subst h; rw [mix_of_mem rfl, Function.update_self]
    · rw [mix_of_notMem h, Function.update_of_ne h]
  rw [integral_mix {e} m b]
  simp only [u]
  have ev : (law E p).map (fun x => x e) = coin p := Measure.infinitePi_map_eval _ e
  rw [← ev, integral_map (measurable_pi_apply e).aemeasurable (.of_discrete)]

/-- Step 1. -/
lemma finitely_many (S : Finset E) : ∀ {f g : (E → Bool) → ℝ}, Good f → Good g →
    DependsOn f S → DependsOn g S →
    (∫ ω, f ω ∂law E p) * (∫ ω, g ω ∂law E p) ≤ ∫ ω, f ω * g ω ∂law E p := by
  induction S using Finset.induction_on with
  | empty =>
    intro f g _ _ df dg
    rw [Finset.coe_empty] at df dg
    have a : f = fun _ => f fun _ => false := funext fun ω => df.empty _ _
    have b : g = fun _ => g fun _ => false := funext fun ω => dg.empty _ _
    rw [a, b]; simp
  | insert e S he ih =>
    intro f g hf hg df dg
    have mu : ∀ b, Measurable fun ω : E → Bool => Function.update ω e b := fun b => by fun_prop
    -- the functions of the other edges, if the state of `e` is `b`
    have good : ∀ {f : (E → Bool) → ℝ}, Good f → ∀ b, Good fun ω => f (Function.update ω e b) :=
      fun h b => ⟨fun x y l => h.mono (fun i => by
        by_cases c : i = e
        · subst c; simp
        · simpa [c] using l i),
        h.meas.comp (mu b), h.bound.imp fun c a ω => a _⟩
    have dep : ∀ {f : (E → Bool) → ℝ}, DependsOn f (insert e S : Finset E) → ∀ b,
        DependsOn (fun ω => f (Function.update ω e b)) S := fun h b x y a => h fun i hi => by
      by_cases c : i = e
      · subst c; simp
      · simp only [Function.update_of_ne c]
        exact a i ((Finset.mem_insert.mp hi).resolve_left c)
    have inc : ∀ {f : (E → Bool) → ℝ}, Good f →
        Monotone fun b => ∫ ω, f (Function.update ω e b) ∂law E p := fun h b c l =>
      integral_mono (good h b).integrable (good h c).integrable fun ω =>
        h.mono (Function.update_mono l)
    rw [integral_one e hf.meas hf.bound, integral_one e hg.meas hg.bound,
      integral_one (f := fun ω => f ω * g ω) e (hf.meas.mul hg.meas) (hf.mul_bound hg)]
    refine (one_edge (inc hf) (inc hg)).trans (integral_mono .of_finite .of_finite fun b => ?_)
    exact ih (good hf b) (good hg b) (dep df b) (dep dg b)

/-! ### Step 2: all edges -/

variable (p) in
/-- The mean value of `f` over the states of the edges outside of `S`. -/
def average (S : Set E) (f : (E → Bool) → ℝ) (ω : E → Bool) : ℝ := ∫ y, f (mix S ω y) ∂law E p

lemma measurable_average (S : Set E) {f : (E → Bool) → ℝ} (m : Measurable f) :
    Measurable (average p S f) :=
  (StronglyMeasurable.integral_prod_right
    (f := fun ω y : E → Bool => f (mix S ω y))
    (m.comp (measurable_mix S)).stronglyMeasurable).measurable

lemma dependsOn_average (S : Set E) (f : (E → Bool) → ℝ) : DependsOn (average p S f) S := by
  intro x y h
  unfold average
  congr 1; funext z; congr 1; funext e
  by_cases he : e ∈ S
  · rw [mix_of_mem he, mix_of_mem he, h e he]
  · rw [mix_of_notMem he, mix_of_notMem he]

lemma good_average (S : Set E) {f : (E → Bool) → ℝ} (h : Good f) : Good (average p S f) := by
  have m : ∀ ω, Measurable fun y => f (mix S ω y) := fun ω =>
    (h.meas.comp (measurable_mix S)).comp (measurable_const.prodMk measurable_id)
  have i : ∀ ω, Integrable (fun y => f (mix S ω y)) (law E p) := fun ω =>
    integrable_of_bound (m ω) (h.bound.imp fun c a _ => a _)
  refine ⟨fun x y l => integral_mono (i x) (i y) fun z => h.mono (mix_mono S l le_rfl),
    measurable_average S h.meas, ?_⟩
  obtain ⟨c, hc⟩ := h.bound
  refine ⟨c, fun ω => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := law E p) (f := fun y => f (mix S ω y))
    (.of_forall fun y => hc _)
  simpa [average] using this

/-- The events that depend on the edges in `S`. -/
@[instance_reducible] def sigma (S : Set E) : MeasurableSpace (E → Bool) := ⨆ e ∈ S, .comap (fun ω => ω e) inferInstance

lemma sigma_le (S : Set E) : sigma S ≤ MeasurableSpace.pi :=
  iSup₂_le fun e _ => (measurable_pi_apply e).comap_le

/-- What depends on `S` only is measurable for the events that depend on `S`. -/
lemma measurable_sigma {S : Set E} {f : (E → Bool) → ℝ} (m : Measurable f) (d : DependsOn f S) :
    Measurable[sigma S] f := by
  have mT : Measurable[sigma S] fun ω : E → Bool => mix S ω fun _ => false := by
    refine @Measurable.of_eval _ _ _ (_) _ _ fun e => ?_
    by_cases he : e ∈ S
    · simp only [mix_of_mem he]
      exact Measurable.mono (comap_measurable fun ω : E → Bool => ω e)
        (le_iSup₂ (f := fun e (_ : e ∈ S) => MeasurableSpace.comap (fun ω : E → Bool => ω e)
          inferInstance) e he) le_rfl
    · simp only [mix_of_notMem he]; exact @measurable_const _ _ _ (_) _
  have : f = f ∘ fun ω => mix S ω fun _ => false :=
    funext fun ω => d fun e he => (mix_of_mem he).symm
  rw [this]
  exact m.comp mT

/-- An event that is measurable for `S` depends on `S` only. -/
lemma dependsOn_sigma {S : Set E} {A : Set (E → Bool)} (h : MeasurableSet[sigma S] A) :
    DependsOn (· ∈ A) S := by
  have le : sigma S ≤ MeasurableSpace.comap (S.domRestrict (π := fun _ : E => Bool))
      MeasurableSpace.pi := by
    refine iSup₂_le fun e he => ?_
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨{x | x ⟨e, he⟩ ∈ B}, measurable_pi_apply (⟨e, he⟩ : S) hB, rfl⟩
  obtain ⟨B, _, rfl⟩ := le _ h
  intro x y a
  have : S.domRestrict (π := fun _ : E => Bool) x = S.domRestrict y := funext fun e => a e e.2
  simp only [mem_preimage, this]

/-- `f` and its average have the same mean value over each event that depends on `S`. -/
lemma average_ae_eq (S : Set E) {f : (E → Bool) → ℝ} (h : Good f) :
    average p S f =ᵐ[law E p] (law E p)[f | sigma S] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (sigma_le S) h.integrable
    (fun _ _ _ => (good_average S h).integrable.integrableOn) (fun A hA _ => ?_)
    (measurable_sigma (measurable_average S h.meas)
      (dependsOn_average S f)).stronglyMeasurable.aestronglyMeasurable
  have mA := sigma_le S _ hA
  have mi : Measurable (A.indicator f) := h.meas.indicator mA
  have bi : ∃ c, ∀ ω, |A.indicator f ω| ≤ c := h.bound.imp fun c a ω =>
    (norm_indicator_le_norm_self f ω).trans (a ω)
  rw [← integral_indicator mA, ← integral_indicator mA]
  rw [integral_mix S mi bi]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have d : ∀ y, mix S x y ∈ A ↔ x ∈ A := fun y =>
    (dependsOn_sigma hA fun e he => mix_of_mem he).to_iff
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx]
    exact integral_congr_ae (.of_forall fun y => (indicator_of_mem ((d y).mpr hx) _).symm)
  · simp only [indicator_of_notMem hx]
    exact (integral_eq_zero_of_ae (.of_forall fun y =>
      indicator_of_notMem (fun a => hx ((d y).mp a)) _)).symm

/-- The averages over all but the first `n` edges form a martingale that converges to `f`. -/
lemma average_tendsto {j : E → ℕ} {f : (E → Bool) → ℝ} (h : Good f) :
    ∀ᵐ ω ∂law E p, Tendsto (fun n => average p {e | j e < n} f ω) atTop (𝓝 (f ω)) := by
  let F : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (E → Bool)) :=
    ⟨fun n => sigma {e | j e < n}, fun m n l => biSup_mono fun e (he : j e < m) => he.trans_le l,
      fun n => sigma_le _⟩
  have top : (⨆ n, F n) = MeasurableSpace.pi := by
    refine le_antisymm (iSup_le F.le) (iSup_le fun e => ?_)
    exact (le_iSup₂ (f := fun e' (_ : e' ∈ {e' | j e' < j e + 1}) =>
      MeasurableSpace.comap (fun ω : E → Bool => ω e') inferInstance) e (Nat.lt_succ_self _)).trans
      (le_iSup (fun n => F n) (j e + 1))
  have lim := tendsto_ae_condExp (μ := law E p) (ℱ := F) f
  have self : (law E p)[f | ⨆ n, F n] = f := by
    rw [top]; exact condExp_of_stronglyMeasurable le_rfl h.meas.stronglyMeasurable h.integrable
  rw [self] at lim
  have eq := ae_all_iff.mpr fun n => average_ae_eq (p := p) {e | j e < n} h
  filter_upwards [lim, eq] with ω a b
  exact a.congr fun n => (b n).symm

/-- Step 2: Harris's inequality for bounded functions that do not decrease. -/
theorem harris_mean [Countable E] {f g : (E → Bool) → ℝ} (hf : Good f) (hg : Good g) :
    (∫ ω, f ω ∂law E p) * (∫ ω, g ω ∂law E p) ≤ ∫ ω, f ω * g ω ∂law E p := by
  obtain ⟨j, hj⟩ := exists_injective_nat E
  let S : ℕ → Set E := fun n => {e | j e < n}
  have fin : ∀ n, (S n).Finite := fun n => (Set.finite_lt_nat n).preimage hj.injOn
  have step : ∀ n, (∫ ω, average p (S n) f ω ∂law E p) * (∫ ω, average p (S n) g ω ∂law E p) ≤
      ∫ ω, average p (S n) f ω * average p (S n) g ω ∂law E p := fun n =>
    finitely_many (fin n).toFinset (good_average _ hf) (good_average _ hg)
      (by simpa using dependsOn_average _ f) (by simpa using dependsOn_average _ g)
  have unif : ∀ {f : (E → Bool) → ℝ} {c : ℝ}, (∀ ω, |f ω| ≤ c) →
      ∀ n ω, |average p (S n) f ω| ≤ c := fun {f c} hc n ω => by
    have := norm_integral_le_of_norm_le_const (μ := law E p) (f := fun y => f (mix (S n) ω y))
      (.of_forall fun y => hc _)
    simpa [average] using this
  obtain ⟨c, hc⟩ := hf.bound
  obtain ⟨d, hd⟩ := hg.bound
  have lf := average_tendsto (p := p) (j := j) hf
  have lg := average_tendsto (p := p) (j := j) hg
  have A := tendsto_integral_of_dominated_convergence (μ := law E p) (fun _ => c)
    (fun n => (measurable_average (p := p) (S n) hf.meas).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall (unif hc n)) lf
  have B := tendsto_integral_of_dominated_convergence (μ := law E p) (fun _ => d)
    (fun n => (measurable_average (p := p) (S n) hg.meas).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall (unif hd n)) lg
  have C := tendsto_integral_of_dominated_convergence (μ := law E p)
    (F := fun n ω => average p (S n) f ω * average p (S n) g ω) (f := fun ω => f ω * g ω)
    (fun _ => c * d)
    (fun n => ((measurable_average (p := p) (S n) hf.meas).mul
      (measurable_average (p := p) (S n) hg.meas)).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun ω => by
      rw [norm_mul]
      exact mul_le_mul (unif hc n ω) (unif hd n ω) (norm_nonneg _)
        ((abs_nonneg _).trans (hc ω)))
    (by filter_upwards [lf, lg] with ω a b using a.mul b)
  exact le_of_tendsto_of_tendsto' (A.mul B) C step

/-! ### Step 3: events -/

lemma good_indicator {A : Set (E → Bool)} (mA : MeasurableSet A) (hA : IsUpperSet A) :
    Good (A.indicator fun _ => (1 : ℝ)) := by
  refine ⟨fun x y l => ?_, measurable_const.indicator mA, 1, fun ω => ?_⟩
  · by_cases a : x ∈ A
    · rw [indicator_of_mem a, indicator_of_mem (hA l a)]
    · rw [indicator_of_notMem a]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  · by_cases a : ω ∈ A <;> simp [a]

lemma good_neg_indicator {A : Set (E → Bool)} (mA : MeasurableSet A) (hA : IsLowerSet A) :
    Good fun ω => -A.indicator (fun _ => (1 : ℝ)) ω := by
  refine ⟨fun x y l => neg_le_neg ?_, (measurable_const.indicator mA).neg, 1, fun ω => ?_⟩
  · by_cases a : y ∈ A
    · rw [indicator_of_mem a, indicator_of_mem (hA l a)]
    · rw [indicator_of_notMem a]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  · by_cases a : ω ∈ A <;> simp [a]

lemma indicator_mul_indicator (A B : Set (E → Bool)) (ω : E → Bool) :
    A.indicator (fun _ => (1 : ℝ)) ω * B.indicator (fun _ => (1 : ℝ)) ω =
      (A ∩ B).indicator (fun _ => (1 : ℝ)) ω := by
  by_cases a : ω ∈ A <;> by_cases b : ω ∈ B <;> simp [a, b]

/-- Harris's inequality for two increasing events. -/
theorem increasing [Countable E] {A B : Set (E → Bool)} (mA : MeasurableSet A)
    (mB : MeasurableSet B) (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (law E p).real A * (law E p).real B ≤ (law E p).real (A ∩ B) := by
  have h := harris_mean (p := p) (good_indicator mA hA) (good_indicator mB hB)
  simp only [indicator_mul_indicator] at h
  rwa [integral_indicator_const _ mA, integral_indicator_const _ mB,
    integral_indicator_const _ (mA.inter mB), smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one, mul_one] at h

/-- The same for two decreasing events. -/
theorem decreasing [Countable E] {A B : Set (E → Bool)} (mA : MeasurableSet A)
    (mB : MeasurableSet B) (hA : IsLowerSet A) (hB : IsLowerSet B) :
    (law E p).real A * (law E p).real B ≤ (law E p).real (A ∩ B) := by
  have h := harris_mean (p := p) (good_neg_indicator mA hA) (good_neg_indicator mB hB)
  simp only [neg_mul_neg, indicator_mul_indicator, integral_neg] at h
  rwa [integral_indicator_const _ mA, integral_indicator_const _ mB,
    integral_indicator_const _ (mA.inter mB), smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one, mul_one] at h

/-- Step 3: increasing events with the same probability `a` whose union has the probability `u`. -/
theorem same_probability [Countable E] {k : ℕ} (hk : 0 < k) {A : Fin k → Set (E → Bool)}
    (mA : ∀ i, MeasurableSet (A i)) (hA : ∀ i, IsUpperSet (A i)) {a u : ℝ}
    (ha : ∀ i, (law E p).real (A i) = a) (hu : (law E p).real (⋃ i, A i) = u) :
    1 - (1 - u) ^ (1 / k : ℝ) ≤ a := by
  have a1 : 0 ≤ 1 - a := by rw [← ha ⟨0, hk⟩]; exact sub_nonneg.mpr measureReal_le_one
  have step : ∀ s : Finset (Fin k), (1 - a) ^ s.card ≤ (law E p).real (⋂ i ∈ s, (A i)ᶜ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ', Finset.set_biInter_insert]
      refine le_trans ?_ (decreasing (mA i).compl
        (Finset.measurableSet_biInter _ fun i _ => (mA i).compl) (hA i).compl
        (isLowerSet_iInter₂ fun i _ => (hA i).compl))
      rw [probReal_compl_eq_one_sub (mA i), ha i]
      exact mul_le_mul_of_nonneg_left ih a1
  have h := step Finset.univ
  have c : (⋂ i ∈ (Finset.univ : Finset (Fin k)), (A i)ᶜ) = (⋃ i, A i)ᶜ := by simp
  rw [c, probReal_compl_eq_one_sub (.iUnion mA), hu, Finset.card_univ, Fintype.card_fin] at h
  have r := Real.rpow_le_rpow (pow_nonneg a1 k) h (by positivity : (0 : ℝ) ≤ 1 / k)
  rw [one_div, Real.pow_rpow_inv_natCast a1 hk.ne', ← one_div] at r
  linarith

/-- prob.percolation.harris.proof, with both claims. -/
theorem harris [Countable E] (p : I) :
    (∀ A B : Set (E → Bool), MeasurableSet A → MeasurableSet B → IsUpperSet A → IsUpperSet B →
      (law E p).real A * (law E p).real B ≤ (law E p).real (A ∩ B)) ∧
    ∀ (k : ℕ) (_ : 0 < k) (A : Fin k → Set (E → Bool)) (a u : ℝ), (∀ i, MeasurableSet (A i)) →
      (∀ i, IsUpperSet (A i)) → (∀ i, (law E p).real (A i) = a) →
      (law E p).real (⋃ i, A i) = u → 1 - (1 - u) ^ (1 / k : ℝ) ≤ a :=
  ⟨fun _ _ => increasing, fun _ hk _ _ _ mA hA ha hu => same_probability hk mA hA ha hu⟩

end Arche.Lessons.Percolation.Harris

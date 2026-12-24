import Arche.Lessons.Processes.ReadColours

/-!
`prob.processes.thinning`: the red and the blue events of a Poisson process are independent Poisson
processes, and conversely the sum of two independent Poisson processes is a Poisson process whose
events have independent colours.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Arche.Lessons.Processes.Thinning
open Shared Poisson Jumps Colours ReadColours
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Step 3: the converse -/

/-- **Step 3** for processes that are measurable at each time. -/
lemma converse {α β : ℝ≥0} (ha : 0 < α) (hb : 0 < β) {R B : ℝ≥0 → Ω → ℕ} (hR : IsPoisson P α R)
    (hB : IsPoisson P β B) (mR : ∀ t, Measurable (R t)) (mB : ∀ t, Measurable (B t))
    (ind : IndepFun (fun ω t => R t ω) (fun ω t => B t ω) P) :
    IsPoisson P (α + β) (fun t ω => R t ω + B t ω) ∧ ∃ C : ℕ → Ω → Bool,
      IsColouring P (fun i => if i then α / (α + β) else β / (α + β)) C ∧
      IndepFun (fun ω t => R t ω + B t ω) (fun ω k => C k ω) P ∧
      ∀ᵐ ω ∂P, ∀ t, R t ω = among (C · ω) true (R t ω + B t ω) ∧
        B t ω = among (C · ω) false (R t ω + B t ω) := by
  obtain ⟨TR, wR, aR⟩ := hR
  obtain ⟨TB, wB, aB⟩ := hB
  have := wR.indep.isProbabilityMeasure
  have hr : 0 < α + β := by positivity
  have := prob_seq hr
  set q : Bool → ℝ≥0 := fun i => if i then α / (α + β) else β / (α + β) with hq
  have pos (i : Bool) : 0 < q i := by cases i <;> simp only [hq] <;> positivity
  have sum : ∑ i, q i = 1 := by
    rw [Fintype.sum_bool]; simp only [hq, ite_true, Bool.false_eq_true, ite_false]
    rw [← add_div, div_self hr.ne']
  -- a Poisson process with the rate `α + β` and coloured events
  let κ : Measure Bool := ∑ i, (q i : ℝ≥0∞) • Measure.dirac i
  have κ_apply (i : Bool) : κ {i} = q i := by cases i <;> simp [κ]
  have : IsProbabilityMeasure κ := ⟨by
    have : (q true : ℝ≥0∞) + q false = 1 := by
      rw [Fintype.sum_bool] at sum; exact_mod_cast sum
    simpa [κ] using this⟩
  have c₀ : IsColouring (Measure.infinitePi fun _ : ℕ => κ) q (fun k c => c k) :=
    ⟨fun k => measurable_pi_apply k, fun k i => by
      rw [← κ_apply, ← (measurePreserving_eval_infinitePi (fun _ : ℕ => κ) k).measure_preimage
        (measurableSet_singleton i).nullMeasurableSet],
      iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id⟩
  obtain ⟨w₀, C₀, i₀⟩ := model hr c₀
  set P₀ := (seqLaw (α + β)).prod (Measure.infinitePi fun _ : ℕ => κ)
  let N₀ : ℝ≥0 → (ℕ → ℝ) × (ℕ → Bool) → ℕ := fun t z => count z.1 t
  have p₀ : IsPoisson P₀ (α + β) N₀ := ⟨_, w₀, .of_forall fun _ _ => rfl⟩
  have mN₀ (t : ℝ≥0) : Measurable (N₀ t) := (measurable_count t).comp measurable_fst
  have mc : Measurable fun (x : ℕ → ℝ) (t : ℝ≥0) => count x t :=
    measurable_pi_iff.mpr fun t => measurable_count t
  have iN₀ : IndepFun (fun z t => N₀ t z) (fun z k => z.2 k) P₀ := i₀.comp mc measurable_id
  obtain ⟨ic, pc⟩ := colours hr pos sum p₀ C₀ iN₀
  have m₀ := measurable_coloured mN₀ C₀
  have rate_red : (α + β) * q true = α := mul_div_cancel₀ _ hr.ne'
  have rate_blue : (α + β) * q false = β := mul_div_cancel₀ _ hr.ne'
  -- the given pair of processes has the same distribution as the red and the blue events
  let F : Ω → (ℚ≥0 → ℕ) × (ℚ≥0 → ℕ) := fun ω => (rational fun t => R t ω, rational fun t => B t ω)
  let F₀ : (ℕ → ℝ) × (ℕ → Bool) → (ℚ≥0 → ℕ) × (ℚ≥0 → ℕ) := fun z =>
    (rational fun t => coloured N₀ (fun k z => z.2 k) true t z,
      rational fun t => coloured N₀ (fun k z => z.2 k) false t z)
  have mF : Measurable F := (measurable_rational mR).prodMk (measurable_rational mB)
  have mF₀ : Measurable F₀ := (measurable_rational (m₀ true)).prodMk (measurable_rational (m₀ false))
  have mr : Measurable fun (f : ℝ≥0 → ℕ) => rational f := measurable_pi_iff.mpr fun q =>
    measurable_pi_apply _
  have same : P.map F = P₀.map F₀ := by
    have e₁ := (ind.comp mr mr).map_prod_eq_prod_map_map (measurable_rational mR).aemeasurable
      (measurable_rational mB).aemeasurable
    have e₂ := ((ic.indepFun (show true ≠ false by simp)).comp mr mr).map_prod_eq_prod_map_map
      (measurable_rational (m₀ true)).aemeasurable (measurable_rational (m₀ false)).aemeasurable
    refine e₁.trans (Eq.trans ?_ e₂.symm)
    have a := rational_law ⟨TR, wR, aR⟩
    have b := rational_law ⟨TB, wB, aB⟩
    have a' := rational_law (rate_red ▸ pc true)
    have b' := rational_law (rate_blue ▸ pc false)
    exact congrArg₂ Measure.prod (a.trans a'.symm) (b.trans b'.symm)
  -- so all statements carry over
  have good₀ : ∀ᵐ z ∂P₀, Good z.1 := w₀.good hr
  let Q : (ℚ≥0 → ℕ) × (ℚ≥0 → ℕ) → (ℚ≥0 → ℕ) × (ℕ → Bool) := fun y => (fun a => y.1 a + y.2 a, read y)
  have mQ : Measurable Q := (measurable_pi_iff.mpr fun a =>
    (measurable_red a).add (measurable_blue a)).prodMk measurable_read
  have Q₀ : ∀ᵐ z ∂P₀, Q (F₀ z) = (rational fun t => N₀ t z, z.2) := by
    filter_upwards [good₀] with z h
    exact Prod.ext (funext fun a => among_add z.2 (N₀ a z)) (read_eq h z.2)
  have sameQ : P.map (fun ω => Q (F ω)) = P₀.map fun z => (rational fun t => N₀ t z, z.2) := by
    have e₁ := Measure.map_map (μ := P) mQ mF
    have e₂ := Measure.map_map (μ := P₀) mQ mF₀
    exact e₁.symm.trans ((congrArg _ same).trans (e₂.trans (Measure.map_congr Q₀)))
  have mrN₀ := measurable_rational mN₀
  let C : ℕ → Ω → Bool := fun k ω => read (F ω) k
  have mC (k : ℕ) : Measurable (C k) := (measurable_pi_apply k).comp (measurable_read.comp mF)
  have mCC : Measurable fun ω k => C k ω := measurable_pi_iff.mpr mC
  have mN (t : ℝ≥0) : Measurable fun ω => R t ω + B t ω := (mR t).add (mB t)
  -- the sum is a Poisson process
  have lawN : P.map (fun ω => rational fun t => R t ω + B t ω) =
      P₀.map fun z => rational fun t => N₀ t z := by
    have e₁ := Measure.map_map (μ := P) measurable_fst (mQ.comp mF)
    have e₂ := Measure.map_map (μ := P₀) measurable_fst (mrN₀.prodMk measurable_snd)
    exact e₁.symm.trans ((congrArg (Measure.map Prod.fst) sameQ).trans e₂)
  have lawC : P.map (fun ω k => C k ω) = P₀.map fun z k => z.2 k := by
    have e₁ := Measure.map_map (μ := P) measurable_snd (mQ.comp mF)
    have e₂ := Measure.map_map (μ := P₀) measurable_snd (mrN₀.prodMk measurable_snd)
    exact e₁.symm.trans ((congrArg (Measure.map Prod.snd) sameQ).trans e₂)
  have pathR : ∀ᵐ ω ∂P, Path fun t => R t ω := by
    filter_upwards [aR, wR.good ha] with ω e g
    simpa only [e] using path_count g
  have pathB : ∀ᵐ ω ∂P, Path fun t => B t ω := by
    filter_upwards [aB, wB.good hb] with ω e g
    simpa only [e] using path_count g
  have pathN : ∀ᵐ ω ∂P, Path fun t => R t ω + B t ω := by
    filter_upwards [pathR, pathB] with ω h₁ h₂
    exact ⟨by rw [h₁.zero, h₂.zero], h₁.mono.add h₂.mono, fun t => (h₁.right t).add (h₂.right t)⟩
  have pN : IsPoisson P (α + β) fun t ω => R t ω + B t ω :=
    (of_rational hr mN pathN (lawN.trans (rational_law p₀))).1
  refine ⟨pN, C, colouring_of_map_eq C₀ mC lawC, ?_, ?_⟩
  · -- the whole path of the sum is a function of its values at rational times
    have i : IndepFun (fun ω => rational fun t => R t ω + B t ω) (fun ω k => C k ω) P := by
      rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_rational mN).aemeasurable
        mCC.aemeasurable, lawN, lawC]
      refine Eq.trans sameQ ?_
      exact (iN₀.comp mr measurable_id).map_prod_eq_prod_map_map mrN₀.aemeasurable
        measurable_snd.aemeasurable
    have : IndepFun (fun ω (t : ℝ≥0) => count (waits (rational fun t => R t ω + B t ω)) t)
        (fun ω k => C k ω) P := i.comp (mc.comp measurable_waits) measurable_id
    refine this.process_congr_left 
      (X := fun (t : ℝ≥0) ω => count (waits (rational fun t => R t ω + B t ω)) t)
      fun t => ?_
    obtain ⟨T, w, a⟩ := pN
    filter_upwards [a, w.good hr] with ω e g
    simp only [e, waits_count g]
  · -- the colours belong to the jumps of `R` and `B`
    have H : ∀ᵐ ω ∂P, ∀ a, (F ω).1 a = among (read (F ω)) true ((F ω).1 a + (F ω).2 a) ∧
        (F ω).2 a = among (read (F ω)) false ((F ω).1 a + (F ω).2 a) := by
      let p : (ℚ≥0 → ℕ) × (ℚ≥0 → ℕ) → Prop := fun y => ∀ a,
        y.1 a = among (read y) true (y.1 a + y.2 a) ∧ y.2 a = among (read y) false (y.1 a + y.2 a)
      have mp : MeasurableSet {y | p y} := by
        have ma (i : Bool) : Measurable fun z : ℕ × (ℕ → Bool) => among z.2 i z.1 := by
          refine measurable_from_prod_countable_right fun n => ?_
          simp only [among, Finset.card_filter]
          exact Finset.measurable_sum _ fun l _ => Measurable.ite
            ((show Measurable fun c : ℕ → Bool => c l from measurable_pi_apply l)
              (measurableSet_singleton i)) measurable_const measurable_const
        have m' (i : Bool) (a : ℚ≥0) : Measurable fun y => among (read y) i (y.1 a + y.2 a) :=
          (ma i).comp (((measurable_red a).add (measurable_blue a)).prodMk measurable_read)
        have : {y | p y} = ⋂ a, {y | y.1 a = among (read y) true (y.1 a + y.2 a)} ∩
          {y | y.2 a = among (read y) false (y.1 a + y.2 a)} := by ext; simp [p]
        rw [this]
        exact .iInter fun a => (measurableSet_eq_fun (measurable_red a) (m' true a)).inter
          (measurableSet_eq_fun (measurable_blue a) (m' false a))
      refine ae_of_ae_map (p := p) mF.aemeasurable ?_
      rw [same, ae_map_iff mF₀.aemeasurable mp]
      filter_upwards [Q₀] with z h a
      have h₁ := congrFun (congrArg Prod.fst h) a
      have h₂ := congrArg Prod.snd h
      simp only [Q] at h₁ h₂
      rw [h₁, h₂]
      exact ⟨rfl, rfl⟩
    filter_upwards [H, pathR, pathB, pathN] with ω h h₁ h₂ h₃ t
    have pc (i : Bool) : Path fun t => among (C · ω) i (R t ω + B t ω) :=
      path_coloured (N := fun t ω => R t ω + B t ω) h₃ i
    exact ⟨congrFun (path_ext h₁ (pc true) (funext fun a => (h a).1)) t,
      congrFun (path_ext h₂ (pc false) (funext fun a => (h a).2)) t⟩

/-- **`prob.processes.thinning`** (`prob.processes.thinning.proof`). `coloured N C i t` is the number of
the events of `N` with the colour `i` up to the time `t`; `true` is red and `false` is blue, and
`C k` is the colour of the event with the number `k + 1`.
First part: let `N` be a Poisson process with the rate `r > 0`, let `0 < p < 1`, and let the colours
of the events be independent of each other and of `N` and red with the probability `p`. Then the
processes of the red and of the blue events are independent (as families of random variables, so for
all finite families of times) and Poisson with the rates `p r` and `(1 - p) r`.
Second part: if `R` and `B` are independent Poisson processes with the rates `α, β > 0`, then `R + B`
is a Poisson process with the rate `α + β`. Its events have colours `C k` for which `R` counts the
red and `B` the blue events; they are independent of each other and of `R + B`, and red with the
probability `α / (α + β)`. -/
theorem thinning {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} :
    (∀ r p : ℝ≥0, 0 < r → 0 < p → p < 1 → ∀ (N : ℝ≥0 → Ω → ℕ) (C : ℕ → Ω → Bool),
      IsPoisson P r N → (∀ k, Measurable (C k)) → iIndepFun C P →
      (∀ k, P {ω | C k ω = true} = p) → IndepFun (fun ω t => N t ω) (fun ω k => C k ω) P →
        IndepFun (fun ω t => coloured N C true t ω) (fun ω t => coloured N C false t ω) P ∧
        IsPoisson P (p * r) (coloured N C true) ∧ IsPoisson P ((1 - p) * r) (coloured N C false)) ∧
    ∀ α β : ℝ≥0, 0 < α → 0 < β → ∀ R B : ℝ≥0 → Ω → ℕ, IsPoisson P α R → IsPoisson P β B →
      IndepFun (fun ω t => R t ω) (fun ω t => B t ω) P →
        IsPoisson P (α + β) (fun t ω => R t ω + B t ω) ∧ ∃ C : ℕ → Ω → Bool,
          (∀ᵐ ω ∂P, ∀ t, R t ω = coloured (fun t ω => R t ω + B t ω) C true t ω ∧
            B t ω = coloured (fun t ω => R t ω + B t ω) C false t ω) ∧
          (∀ k, Measurable (C k)) ∧ iIndepFun C P ∧
          (∀ k, P {ω | C k ω = true} = (α / (α + β) : ℝ≥0)) ∧
          IndepFun (fun ω t => R t ω + B t ω) (fun ω k => C k ω) P := by
  constructor
  · intro r p hr p0 p1 N C hN mC iC lC ind
    have := iC.isProbabilityMeasure
    let q : Bool → ℝ≥0 := fun i => if i then p else 1 - p
    have hC : IsColouring P q C := by
      refine ⟨mC, fun k i => ?_, iC⟩
      cases i with
      | true => exact lC k
      | false =>
        have e : C k ⁻¹' {false} = {ω | C k ω = true}ᶜ := by ext ω; simp
        rw [e, prob_compl_eq_one_sub (s := {ω | C k ω = true})
          (mC k (measurableSet_singleton true)), lC]
        simp [q]
    have pos (i : Bool) : 0 < q i := by cases i <;> simp [q, p0, p1]
    obtain ⟨h₁, h₂⟩ := colours hr pos (by simp [q, add_tsub_cancel_of_le p1.le]) hN hC ind
    exact ⟨h₁.indepFun (show true ≠ false by simp), mul_comm r p ▸ h₂ true,
      mul_comm r (1 - p) ▸ h₂ false⟩
  · intro α β ha hb R B hR hB ind
    -- versions that are measurable at each time
    obtain ⟨TR, wR, aR⟩ := hR
    obtain ⟨TB, wB, aB⟩ := hB
    let R' : ℝ≥0 → Ω → ℕ := fun t ω => count (fun i => TR i ω) t
    let B' : ℝ≥0 → Ω → ℕ := fun t ω => count (fun i => TB i ω) t
    obtain ⟨⟨T, w, a⟩, C, hC, iC, e⟩ := converse (R := R') (B := B') ha hb
      ⟨TR, wR, .of_forall fun _ _ => rfl⟩ ⟨TB, wB, .of_forall fun _ _ => rfl⟩
      (fun t => (measurable_count t).comp (measurable_pi_iff.mpr wR.meas))
      (fun t => (measurable_count t).comp (measurable_pi_iff.mpr wB.meas))
      (ind.process_congr (fun t => aR.mono fun ω h => h t) fun t => aB.mono fun ω h => h t)
    have eq : ∀ᵐ ω ∂P, ∀ t, R' t ω = R t ω ∧ B' t ω = B t ω := by
      filter_upwards [aR, aB] with ω h₁ h₂ t using ⟨(h₁ t).symm, (h₂ t).symm⟩
    refine ⟨⟨T, w, ?_⟩, C, ?_, hC.meas, hC.indep, fun k => hC.law k true, ?_⟩
    · filter_upwards [a, eq] with ω h₁ h₂ t
      rw [← h₁ t, (h₂ t).1, (h₂ t).2]
    · filter_upwards [e, eq] with ω h₁ h₂ t
      have := h₁ t
      rwa [(h₂ t).1, (h₂ t).2] at this
    · refine iC.process_congr_left (X' := fun t ω => R t ω + B t ω) fun t => ?_
      filter_upwards [eq] with ω h
      rw [(h t).1, (h t).2]

end
end Arche.Lessons.Processes.Thinning

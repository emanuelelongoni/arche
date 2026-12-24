import Mathlib
import Arche.Lessons.Ergodic.InvariantMean

open Filter Topology Finset MeasureTheory
noncomputable section
namespace Arche.Lessons.IntervalAndLattices.Correspondence
open Ergodic.InvariantMean

open Classical in
/-- The part of `{0,…,N-1}` that lies in `S`. -/
def freq (S : Set ℕ) (N : ℕ) : ℝ := (#{i ∈ range N | i ∈ S} : ℝ)/N

/-- The upper density. -/
def ud (S : Set ℕ) : ℝ := limsup (freq S) atTop

/-- The set `S - n`. -/
def sh (S : Set ℕ) (n : ℕ) : Set ℕ := {s | s+n ∈ S}

lemma freq_nonneg (S : Set ℕ) (N : ℕ) : 0 ≤ freq S N := by unfold freq; positivity
lemma freq_le (S : Set ℕ) (N : ℕ) : freq S N ≤ 1 := by
  classical
  unfold freq
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg N)
  exact_mod_cast (card_filter_le _ _).trans (card_range N).le

lemma bdd (S : Set ℕ) : IsBoundedUnder (· ≤ ·) atTop (freq S) :=
  isBoundedUnder_of ⟨1,freq_le S⟩
lemma cobdd (S : Set ℕ) : IsCoboundedUnder (· ≤ ·) atTop (freq S) :=
  (isBoundedUnder_of ⟨0,freq_nonneg S⟩ : IsBoundedUnder (· ≥ ·) atTop (freq S)).isCoboundedUnder_le

/-- Choose the lengths `N_j` along which the frequencies tend to the upper density. -/
lemma attain (S : Set ℕ) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ Tendsto (fun j => freq S (N j)) atTop (𝓝 (ud S)) := by
  obtain ⟨N,hN,h⟩ := extraction_forall_of_frequently
    (P := fun j N => ud S - 1/((j:ℝ)+1) < freq S N ∧ freq S N < ud S + 1/((j:ℝ)+1)) (by
      intro j
      have p : (0:ℝ) < 1/((j:ℝ)+1) := by positivity
      exact (frequently_lt_of_lt_limsup (cobdd S) (show ud S - _ < ud S by linarith)).and_eventually
        (eventually_lt_of_limsup_lt (show ud S < ud S + _ by linarith) (bdd S)))
  refine ⟨N,hN,tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun j : ℕ => ud S - 1/((j:ℝ)+1))
    (h := fun j : ℕ => ud S + 1/((j:ℝ)+1)) ?_ ?_ (fun j => (h j).1.le) (fun j => (h j).2.le)⟩
  · simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- A limit of frequencies along a subsequence is at most the upper density. -/
lemma le_ud {S : Set ℕ} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {l : ℝ}
    (h : Tendsto (fun j => freq S (N j)) atTop (𝓝 l)) : l ≤ ud S := by
  by_contra hl
  obtain ⟨c,h1,h2⟩ := exists_between (not_le.mp hl)
  have e := hN.eventually (eventually_lt_of_limsup_lt h1 (bdd S))
  exact absurd (le_of_tendsto h (e.mono fun _ h => h.le)) (not_le.mpr h2)

/-! ### Step 1. The system and its measure -/
abbrev X := ℕ → Bool

def shift : C(X,X) := ⟨fun x i => x (i+1), by fun_prop⟩

/-- The set of the sequences that begin with `1`. -/
def A₀ : Set X := {x | x 0 = true}

open Classical in
/-- The sequence of `S`. -/
def pt (S : Set ℕ) : X := fun i => decide (i ∈ S)

lemma shift_iter (i : ℕ) (x : X) : shift^[i] x = fun j => x (j+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j
    exact congrArg x (by omega)

/-- `T^i s ∈ A` exactly if `i ∈ S`. -/
lemma visit (S : Set ℕ) (i : ℕ) : shift^[i] (pt S) ∈ A₀ ↔ i ∈ S := by
  rw [shift_iter]; simp [A₀, pt]

lemma A₀_clopen : IsClopen A₀ :=
  (isClopen_discrete {true}).preimage (continuous_apply (A := fun _ : ℕ => Bool) 0)

/-- The set of the times at which the orbit of `s` is in `B`. -/
def times (S : Set ℕ) (B : Set X) : Set ℕ := {i | shift^[i] (pt S) ∈ B}

/-- Riesz's theorem, and the uniqueness of the measure gives its invariance. -/
lemma represent {Y : Type} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (T : C(Y,Y)) (I) (hi : Mean T I) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧
      ∀ f : C(Y,ℝ), ∫ x, f x ∂μ = I f := by
  let P : CompactlySupportedContinuousMap Y ℝ →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f => I f.toContinuousMap
      map_add' := fun f g => I.map_add f.toContinuousMap g.toContinuousMap
      map_smul' := fun c f => I.map_smul c f.toContinuousMap }
    fun f hf => hi.2.1 f.toContinuousMap hf
  have rep (f : C(Y,ℝ)) : ∫ x, f x ∂(RealRMK.rieszMeasure P) = I f :=
    RealRMK.integral_rieszMeasure P ⟨f,HasCompactSupport.of_compactSpace _⟩
  have one : IsProbabilityMeasure (RealRMK.rieszMeasure P) := by
    have e := (rep 1).trans hi.1
    simp only [one_apply, integral_const, smul_eq_mul, mul_one, measureReal_def] at e
    exact ⟨(ENNReal.toReal_eq_one_iff _).mp e⟩
  have mT := T.continuous.measurable
  have := (Measure.isProbabilityMeasure_map_iff (μ := RealRMK.rieszMeasure P)
    mT.aemeasurable).mpr one
  refine ⟨_,one,⟨mT,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩,rep⟩
  rw [integral_map mT.aemeasurable f.continuous.aestronglyMeasurable]
  exact (rep (f.toContinuousMap.comp T)).trans ((hi.2.2 _).trans (rep f.toContinuousMap).symm)

/-- Step 1. The measure, the lengths `N_j`, and the formula for open and closed sets. -/
lemma system (S : Set ℕ) : ∃ μ : Measure X, IsProbabilityMeasure μ ∧
    MeasurePreserving shift μ μ ∧ ∃ N : ℕ → ℕ, StrictMono N ∧ μ.real A₀ = ud S ∧
      ∀ B : Set X, IsClopen B → Tendsto (fun j => freq (times S B) (N j)) atTop (𝓝 (μ.real B)) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨N₀,hN₀,lim₀⟩ := attain S
  obtain ⟨φ,hφ,I,hI,lim⟩ := extractMean shift N₀ hN₀.tendsto_atTop fun _ => pt S
  obtain ⟨μ,pr,inv,rep⟩ := represent shift I hI
  have formula (B : Set X) (hB : IsClopen B) :
      Tendsto (fun j => freq (times S B) (N₀ (φ j))) atTop (𝓝 (μ.real B)) := by
    let f : C(X,ℝ) := ⟨B.indicator fun _ => 1, hB.continuous_indicator continuous_const⟩
    have ev : I f = μ.real B := by
      rw [← rep f]
      exact (integral_indicator_const (1:ℝ) hB.1.measurableSet).trans (by simp)
    have av (n : ℕ) : A shift n f (pt S) = freq (times S B) n := by
      classical
      have e : A shift n f (pt S) = (n:ℝ)⁻¹ * ∑ i ∈ range n, f (shift^[i] (pt S)) := by
        simp only [A, LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_smul, Pi.smul_apply,
          FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
        rfl
      rw [e, freq, card_filter, div_eq_inv_mul]
      push_cast
      congr 1
    rw [← ev]
    exact (lim f).congr fun k => av _
  have tA : times S A₀ = S := Set.ext fun i => visit S i
  refine ⟨μ,pr,inv,N₀ ∘ φ,hN₀.comp hφ,?_,formula⟩
  have h := formula A₀ A₀_clopen
  rw [tA] at h
  exact tendsto_nhds_unique h (lim₀.comp hφ.tendsto_atTop)

/-- The set `T^{-n_1}A ∩ ⋯ ∩ T^{-n_k}A`. -/
def meet {Y : Type*} (T : Y → Y) (B : Set Y) {k : ℕ} (n : Fin k → ℕ) : Set Y :=
  ⋂ i, T^[n i] ⁻¹' B

/-- Step 2. The inequality. -/
lemma step2 (S : Set ℕ) {μ : Measure X} {N : ℕ → ℕ} (hN : StrictMono N)
    (h : ∀ B : Set X, IsClopen B → Tendsto (fun j => freq (times S B) (N j)) atTop (𝓝 (μ.real B)))
    {k : ℕ} (n : Fin k → ℕ) : μ.real (meet shift A₀ n) ≤ ud (⋂ i, sh S (n i)) := by
  have cl : IsClopen (meet shift A₀ n) :=
    isClopen_iInter_of_finite fun i => A₀_clopen.preimage (shift.continuous.iterate _)
  have t : times S (meet shift A₀ n) = ⋂ i, sh S (n i) := by
    ext i
    simp only [times, meet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    refine forall_congr' fun j => ?_
    rw [← Function.iterate_add_apply, visit, add_comm]; rfl
  exact le_ud hN.tendsto_atTop (t ▸ h _ cl)

/-- Part (a). -/
theorem partA (S : Set ℕ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (T : Y → Y) (μ : Measure Y) (B : Set Y),
      Continuous T ∧ IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧ IsClopen B ∧
      μ.real B = ud S ∧ ∀ k ≥ 1, ∀ n : Fin k → ℕ,
        μ.real (meet T B n) ≤ ud (⋂ i, sh S (n i)) := by
  obtain ⟨μ,pr,inv,N,hN,e,h⟩ := system S
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact ⟨X,inferInstance,inferInstance,inferInstance,inferInstance,shift,μ,A₀,shift.continuous,
    pr,inv,A₀_clopen,e,fun k _ n => step2 S hN h n⟩

/-- The first statement in (b): progressions with `k + 1` members. -/
def Progressions (k : ℕ) := ∀ S : Set ℕ, 0 < ud S → ∃ a n, 1 ≤ n ∧ ∀ j ≤ k, a+j*n ∈ S

/-- The second statement in (b): multiple recurrence. -/
def Recurrence (k : ℕ) := ∀ (Y : Type) (_ : MeasurableSpace Y) (T : Y → Y) (μ : Measure Y)
  (B : Set Y), IsProbabilityMeasure μ → MeasurePreserving T μ μ → MeasurableSet B → 0 < μ B →
    ∃ n ≥ 1, 0 < μ (meet T B fun j : Fin (k+1) => j*n)

lemma ud_empty : ud ∅ = 0 := by
  have : freq ∅ = fun _ => 0 := by ext N; simp [freq]
  rw [ud, this, limsup_const]

/-- Step 3. From measures to integers. -/
lemma step3 {k : ℕ} (h : Recurrence k) : Progressions k := by
  intro S hS
  obtain ⟨Y,_,_,_,_,T,μ,B,_,pr,inv,cl,e,le⟩ := partA S
  have pos : 0 < μ B := by
    rw [← e, measureReal_def] at hS
    exact (ENNReal.toReal_pos_iff.mp hS).1
  obtain ⟨n,hn,hm⟩ := h Y _ T μ B pr inv cl.1.measurableSet pos
  have dens := (ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)).trans_le
    (le (k+1) (by omega) fun j => j*n)
  have ne : (⋂ j : Fin (k+1), sh S (j*n)).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro z
    rw [z, ud_empty] at dens
    exact dens.false
  obtain ⟨a,ha⟩ := ne
  exact ⟨a,n,hn,fun j hj => Set.mem_iInter.mp ha ⟨j,by omega⟩⟩

/-- Step 4. From integers to measures, by Fatou's lemma. -/
lemma step4 {k : ℕ} (h : Progressions k) : Recurrence k := by
  classical
  intro Y _ T μ B pr inv mB pos
  let Sx (x : Y) : Set ℕ := {i | T^[i] x ∈ B}
  let f (N : ℕ) (x : Y) : ℝ := freq (Sx x) N
  have fsum (N : ℕ) (x : Y) : f N x = (N:ℝ)⁻¹ * ∑ i ∈ range N, (T^[i] ⁻¹' B).indicator 1 x := by
    simp only [f, freq, card_filter, div_eq_inv_mul]
    push_cast
    congr 1
  have mp (i : ℕ) : MeasurableSet (T^[i] ⁻¹' B) := (inv.measurable.iterate i) mB
  have mf (N : ℕ) : Measurable (f N) := by
    simp only [funext (fsum N)]
    exact (Finset.measurable_sum _ fun i _ => measurable_one.indicator (mp i)).const_mul _
  -- the integral of `f_N` is `μ(A)`
  have int (N : ℕ) (hN : 1 ≤ N) : ∫ x, f N x ∂μ = μ.real B := by
    simp only [fsum]
    have ind (i : ℕ) : Integrable ((T^[i] ⁻¹' B).indicator (1 : Y → ℝ)) μ :=
      (integrable_const (1:ℝ)).indicator (mp i)
    rw [integral_const_mul, integral_finsetSum _ fun i _ => ind i]
    have each (i : ℕ) : ∫ x, (T^[i] ⁻¹' B).indicator (1 : Y → ℝ) x ∂μ = μ.real B := by
      rw [integral_indicator_one (mp i), measureReal_def, measureReal_def,
        (inv.iterate i).measure_preimage mB.nullMeasurableSet]
    simp only [each, sum_const, card_range, nsmul_eq_mul]
    have : (N:ℝ) ≠ 0 := by positivity
    field_simp
  have intf (N : ℕ) : Integrable (f N) μ :=
    Integrable.of_bound (mf N).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (freq_nonneg _ _)]; exact freq_le _ _)
  let g (N : ℕ) (x : Y) : ENNReal := ENNReal.ofReal (1 - f N x)
  have low (N : ℕ) (hN : 1 ≤ N) : ∫⁻ x, g N x ∂μ = ENNReal.ofReal (1 - μ.real B) := by
    have e := ofReal_integral_eq_lintegral_ofReal ((integrable_const (1:ℝ)).sub (intf N))
      (ae_of_all _ fun x => sub_nonneg.mpr (freq_le _ _))
    refine e.symm.trans (congrArg _ ?_)
    refine (integral_sub (integrable_const 1) (intf N)).trans ?_
    rw [int N hN]
    simp
  have fatou : ∫⁻ x, liminf (fun N => g N x) atTop ∂μ < 1 := by
    have mg (N : ℕ) : Measurable (g N) := (measurable_const.sub (mf N)).ennreal_ofReal
    refine (lintegral_liminf_le mg).trans_lt ?_
    rw [liminf_congr (eventually_atTop.mpr ⟨1,low⟩), liminf_const]
    rw [ENNReal.ofReal_lt_one]
    have : 0 < μ.real B := ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
    linarith
  -- the points that visit `A` with positive upper density
  let E : Set Y := {x | 0 < ud (Sx x)}
  have hE : μ E ≠ 0 := by
    intro z
    have ae : ∀ᵐ x ∂μ, liminf (fun N => g N x) atTop = 1 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp z] with x hx
      have t : Tendsto (fun N => f N x) atTop (𝓝 0) := by
        refine tendsto_order.mpr ⟨fun a ha => .of_forall fun N => ha.trans_le (freq_nonneg _ _),
          fun a ha => eventually_lt_of_limsup_lt ((not_lt.mp hx).trans_lt ha) (bdd _)⟩
      have := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).sub t)
      rw [sub_zero, ENNReal.ofReal_one] at this
      exact this.liminf_eq
    rw [lintegral_congr_ae ae] at fatou
    simp at fatou
  -- `E` is covered by countably many preimages
  let P (n : ℕ) : Set Y := meet T B fun j : Fin (k+1) => j*n
  have cover : E ⊆ ⋃ a : ℕ, ⋃ n : {n : ℕ // 1 ≤ n}, T^[a] ⁻¹' (P n) := by
    intro x hx
    obtain ⟨a,n,hn,hj⟩ := h _ hx
    refine Set.mem_iUnion₂.mpr ⟨a,⟨n,hn⟩,Set.mem_iInter.mpr fun j => ?_⟩
    have := hj j (by omega)
    change T^[_] (T^[a] x) ∈ B
    rw [← Function.iterate_add_apply, add_comm]
    exact this
  have : ∃ a : ℕ, ∃ n : {n : ℕ // 1 ≤ n}, μ (T^[a] ⁻¹' (P n)) ≠ 0 := by
    by_contra none
    push Not at none
    exact hE (measure_mono_null cover
      (measure_iUnion_null fun a => measure_iUnion_null fun n => none a n))
  obtain ⟨a,n,ha⟩ := this
  have mP : MeasurableSet (P n) := .iInter fun j => mp _
  rw [(inv.iterate a).measure_preimage mP.nullMeasurableSet] at ha
  exact ⟨n,n.2,pos_iff_ne_zero.mpr ha⟩

/-- `ana.ergodic.correspondence.proof`, parts (a) and (b). -/
theorem cert : (∀ S : Set ℕ,
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : MeasurableSpace Y)
      (_ : BorelSpace Y) (T : Y → Y) (μ : Measure Y) (B : Set Y),
      Continuous T ∧ IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧ IsClopen B ∧
      μ.real B = ud S ∧ ∀ k ≥ 1, ∀ n : Fin k → ℕ,
        μ.real (meet T B n) ≤ ud (⋂ i, sh S (n i))) ∧
    ∀ k ≥ 1, (Progressions k ↔ Recurrence k) :=
  ⟨partA,fun _ _ => ⟨step4,step3⟩⟩

/-! ### The problem on differences -/

/-- The positive differences of members of `S`. -/
def Diff (S : Set ℕ) : Set ℕ := {n | 1 ≤ n ∧ ∃ s ∈ S, ∃ s' ∈ S, s = s'+n}

/-- Part (a) of the problem. The list `m_1 < ⋯ < m_r` is a finite set `M`. -/
lemma overlap {S : Set ℕ} (hS : 0 < ud S) (M : Finset ℕ) (hM : 1/ud S < #M) :
    ∃ a ∈ M, ∃ b ∈ M, a < b ∧ b-a ∈ Diff S := by
  obtain ⟨Y,_,_,_,_,T,μ,B,_,pr,inv,cl,e,le⟩ := partA S
  have mB := cl.1.measurableSet
  -- two of the preimages overlap in a set of positive measure
  have : ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ μ (T^[a] ⁻¹' B ∩ T^[b] ⁻¹' B) ≠ 0 := by
    by_contra none
    push Not at none
    have total := measure_biUnion_finset₀ (μ := μ) (s := M) (f := fun a => T^[a] ⁻¹' B)
      (fun a ha b hb hab => none a ha b hb hab)
      (fun a _ => ((inv.measurable.iterate a) mB).nullMeasurableSet)
    simp only [(inv.iterate _).measure_preimage mB.nullMeasurableSet, sum_const,
      nsmul_eq_mul] at total
    have le1 : (#M : ENNReal) * μ B ≤ 1 := by rw [← total]; exact prob_le_one
    have := ENNReal.toReal_mono ENNReal.one_ne_top le1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one, ← measureReal_def, e] at this
    rw [div_lt_iff₀ hS] at hM
    linarith
  obtain ⟨a,ha,b,hb,ne,hm⟩ := this
  wlog lt : a < b generalizing a b
  · exact this b hb a ha ne.symm (by rwa [Set.inter_comm]) (by omega)
  -- so the common shift has positive upper density and a member
  have dens := le 2 (by norm_num) ![a,b]
  have m2 : meet T B ![a,b] = T^[a] ⁻¹' B ∩ T^[b] ⁻¹' B := by
    ext x; simp [meet, Fin.forall_fin_two]
  rw [m2] at dens
  have dens := (ENNReal.toReal_pos hm (measure_ne_top _ _)).trans_le dens
  have ne : (⋂ i, sh S (![a,b] i)).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro z
    rw [z, ud_empty] at dens
    exact dens.false
  obtain ⟨c,hc⟩ := ne
  have ca : c+a ∈ S := Set.mem_iInter.mp hc 0
  have cb : c+b ∈ S := Set.mem_iInter.mp hc 1
  exact ⟨a,ha,b,hb,lt,by omega,_,cb,_,ca,by omega⟩

/-- Part (b) of the problem, from a longest list without a difference in `D`. -/
lemma gaps {S : Set ℕ} (hS : 0 < ud S) :
    ∃ g : ℕ, ∀ t ≥ 1, ∃ d ∈ Diff S, t ≤ d ∧ d < t+g := by
  classical
  let Free (M : Finset ℕ) := ∀ a ∈ M, ∀ b ∈ M, a < b → b-a ∉ Diff S
  have small (M : Finset ℕ) (h : Free M) : #M ≤ ⌊1/ud S⌋₊ := by
    apply Nat.le_floor
    by_contra big
    obtain ⟨a,ha,b,hb,lt,d⟩ := overlap hS M (not_le.mp big)
    exact h a ha b hb lt d
  let P (r : ℕ) := ∃ M, Free M ∧ #M = r
  have one : P 1 := ⟨{0},by intro a ha b hb; simp_all,rfl⟩
  have b1 : 1 ≤ ⌊1/ud S⌋₊ := by obtain ⟨M,h,e⟩ := one; exact e ▸ small M h
  obtain ⟨M,hM,card⟩ : P (Nat.findGreatest P ⌊1/ud S⌋₊) := Nat.findGreatest_spec b1 one
  have max (M' : Finset ℕ) (h : Free M') : #M' ≤ #M := by
    rw [card]; exact Nat.le_findGreatest (small M' h) ⟨M',h,rfl⟩
  have ne : M.Nonempty := card_pos.mp (max {0} (by intro a ha b hb; simp_all))
  let mr := M.max' ne
  have top (a) (ha : a ∈ M) : a ≤ mr := M.le_max' a ha
  refine ⟨mr+1,fun t ht => ?_⟩
  -- the list with `m = t + m_r` added is longer
  have new : t+mr ∉ M := fun h => by have := top _ h; omega
  by_contra none
  push Not at none
  have longer : Free (insert (t+mr) M) := by
    intro a ha b hb lt hd
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · omega
    · have := top b hb; omega
    · have := top a ha
      have := none _ hd (by omega)
      omega
    · exact hM a ha b hb lt hd
  have := max _ longer
  rw [card_insert_of_notMem new] at this
  omega

/-- `x.ana.ergodic.differences.solution`, parts (a) and (b). -/
theorem differences (S : Set ℕ) (hS : 0 < ud S) :
    (∀ M : Finset ℕ, 1/ud S < #M → ∃ a ∈ M, ∃ b ∈ M, a < b ∧ b-a ∈ Diff S) ∧
    ∃ g : ℕ, ∀ t ≥ 1, ∃ d ∈ Diff S, t ≤ d ∧ d < t+g :=
  ⟨overlap hS,gaps hS⟩
end Arche.Lessons.IntervalAndLattices.Correspondence

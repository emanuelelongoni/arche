import Arche.Lessons.EntropyPrinciple.Entropy
import Arche.Lessons.Dynamics.Entropy
import Arche.Lessons.MeasureTheory.Regular

/-! Steps 1 to 3 of top.dynamics.variational-principle.proof: powers of the map, the rough bound
and Goodwyn's inequality `h_μ(T) ≤ h(T)`. Step 4 is in `LimitMeasure.lean`,
steps 5 and 6 are in `VariationalPrinciple.lean`. -/

open Filter Topology MeasureTheory Finset Real Function
open scoped Classical ENNReal
noncomputable section
namespace Arche.Lessons.EntropyPrinciple.UpperBound
open Arche.Lessons.Ergodic.Entropy (Obs block p same total)
open Arche.Lessons.EntropyPrinciple.Entropy
open Arche.Lessons.Dynamics.Entropy (sep counts growth bound one)

variable {X S : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [Fintype S] {T : X → X} {μ : Measure X}

/-- The topological entropy of top.dynamics.entropy. -/
abbrev htop (T : X → X) := Dynamics.Entropy.entropy T
/-- `ln s_n(ε) / n`. -/
abbrev lrate (T : X → X) (ε : ℝ) (n : ℕ) := Dynamics.Entropy.rate (sep T ε) n

/-! ### Step 1 -/

omit [CompactSpace X] [BorelSpace X] [MetricSpace X] in
/-- Step 1 for a measure: `m h_μ(T) ≤ h_μ(T^m)`, with the names of length `m` as observation. -/
theorem power_measure [IsProbabilityMeasure μ] (ht : MeasurePreserving T μ μ) {m : ℕ}
    (hm : 0 < m) : (m:ℝ≥0∞) * hmu μ T ≤ hmu μ T^[m] := by
  simp only [hmu, ENNReal.mul_iSup]
  refine iSup_le fun Y => iSup_le fun _ => iSup_le fun f => iSup_le fun hf => ?_
  have hb := obs_block ht.measurable hf m
  refine le_iSup_of_le (Fin m → Y) (le_iSup_of_le inferInstance (le_iSup_of_le _
    (le_iSup_of_le hb ?_)))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have names (n : ℕ) : h μ (block T^[m] (block T f m) n) = h μ (block T f (n*m)) := by
    rw [h_eq, h_eq]
    congr 1
    refine same μ fun x y => ⟨fun e => funext fun i => ?_, fun e => funext fun i => funext fun j => ?_⟩
    · have a : i.val / m < n := Nat.div_lt_of_lt_mul (i.isLt.trans_eq (mul_comm n m))
      have := congrFun (congrFun e ⟨i.val/m,a⟩) ⟨i.val%m,Nat.mod_lt _ hm⟩
      simpa only [block, ← iterate_mul, ← iterate_add_apply, Nat.mod_add_div] using this
    · have a : j.val + m*i.val < n*m := by
        have := Nat.mul_le_mul_right m i.isLt
        have := j.isLt
        rw [Nat.succ_mul, mul_comm i.val] at *
        omega
      have := congrFun e ⟨j.val+m*i.val,a⟩
      simpa only [block, ← iterate_mul, ← iterate_add_apply] using this
  have l := ((hlimit ht hf).comp (tendsto_id.atTop_mul_const' hm)).const_mul (m:ℝ)
  refine tendsto_nhds_unique l ((hlimit (ht.iterate m) hb).congr fun n => ?_)
  rw [names]
  simp only [comp_apply, id_eq, Nat.cast_mul]
  have : (m:ℝ) ≠ 0 := by positivity
  field_simp

variable [Nonempty X]

omit [MeasurableSpace X] [BorelSpace X] in
lemma sep_pos (T : X → X) {ε : ℝ} (e : 0 < ε) (n : ℕ) : 1 ≤ sep T ε n :=
  le_csSup (bound T e n) (one T ε n)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Step 1 for the topological entropy: `h(T^m) ≤ m h(T)`. -/
theorem power_top (T : X → X) {m : ℕ} (hm : 0 < m) : htop T^[m] ≤ m * htop T := by
  refine iSup_le fun ε => le_trans ?_ (mul_le_mul_right (le_iSup (fun ε : Set.Ioi (0:ℝ) =>
    growth T ε) ε) _)
  have le (n : ℕ) : ENNReal.ofReal (lrate T^[m] ε n) ≤
      m * ENNReal.ofReal (lrate T ε (n*m)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    refine ENNReal.ofReal_le_ofReal ?_
    have s : sep T^[m] ε n ≤ sep T ε (n*m) := by
      refine csSup_le_csSup (bound T ε.2 _) ⟨1,one _ _ _⟩ ?_
      rintro k ⟨a,ha⟩
      refine ⟨a,fun i j ne => ?_⟩
      obtain ⟨t,l,r⟩ := ha i j ne
      refine ⟨m*t,?_,by simpa only [iterate_mul] using r⟩
      rw [mul_comm n]; exact Nat.mul_lt_mul_of_pos_left l hm
    have a : (0:ℝ) < sep T^[m] ε n := by exact_mod_cast sep_pos T^[m] ε.2 n
    have b := log_le_log a (by exact_mod_cast s : (sep T^[m] ε n : ℝ) ≤ sep T ε (n*m))
    have m0 : (m:ℝ) ≠ 0 := by positivity
    calc log (sep T^[m] ε n) / n ≤ log (sep T ε (n*m)) / n :=
          div_le_div_of_nonneg_right b (Nat.cast_nonneg n)
      _ = m * (log (sep T ε (n*m)) / (n*m : ℕ)) := by
          push_cast; rw [mul_div_assoc', mul_comm (n:ℝ), mul_div_mul_left _ _ m0]
  refine (limsup_le_limsup (Eventually.of_forall le)).trans ?_
  rw [ENNReal.limsup_const_mul_of_ne_top (ENNReal.natCast_ne_top m)]
  refine mul_le_mul_right ?_ _
  exact limsup_le_limsup_of_le (u := fun n => ENNReal.ofReal (lrate T ε n))
    (tendsto_id.atTop_mul_const' hm)

/-! ### Step 2 -/

omit [MeasurableSpace X] [BorelSpace X] in
/-- A largest separated set: every point stays `δ`-close to one of its points for `n` steps. -/
lemma largest (T : X → X) {δ : ℝ} (d : 0 < δ) (n : ℕ) : ∃ a : Fin (sep T δ n) → X,
    (∀ i j, i ≠ j → ∃ t < n, δ ≤ dist (T^[t] (a i)) (T^[t] (a j))) ∧
    ∀ y, ∃ i, ∀ t < n, dist (T^[t] y) (T^[t] (a i)) < δ := by
  obtain ⟨a,ha⟩ := Nat.sSup_mem ⟨1,one T δ n⟩ (bound T d n)
  refine ⟨a,ha,fun y => ?_⟩
  by_contra! no
  have : sep T δ n + 1 ∈ counts T δ n := by
    refine ⟨Fin.cons (α := fun _ => X) y a,fun i j ne => ?_⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j => exact no j
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        obtain ⟨t,l,r⟩ := no i
        exact ⟨t,l,r.trans_eq (dist_comm _ _)⟩
      | succ j => exact ha i j (fun e => ne (congrArg _ e))
  exact (Nat.lt_succ_self _).not_ge (le_csSup (bound T d n) this)

omit [CompactSpace X] [Nonempty X] in
/-- Closed subsets `B_s` of the sets of `ξ` with `μ(B_0) ln k ≤ 1`, by regularity. -/
lemma inner [IsProbabilityMeasure μ] {f : X → S} (hf : Obs f) : ∃ B : S → Set X,
    (∀ s, IsClosed (B s)) ∧ (∀ s, B s ⊆ f ⁻¹' {s}) ∧
    μ.real (⋃ s, B s)ᶜ * log (Fintype.card S) ≤ 1 := by
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have c : (1:ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨f x₀⟩
  have l := log_nonneg c
  let e : ℝ := ((Fintype.card S : ℝ) * (log (Fintype.card S) + 1))⁻¹
  have he : 0 < e := by unfold e; positivity
  have ap (s) := MeasureTheory.Regular.finiteRegular μ (hf s) _ (ENNReal.ofReal_pos.mpr he)
  choose B U hB hU sub sup small using ap
  refine ⟨B,hB,sub,?_⟩
  have le : μ.real (⋃ s, B s)ᶜ ≤ ∑ _s : S, e := by
    refine (measureReal_mono (s₂ := ⋃ s, U s \ B s) fun x hx => ?_).trans
      ((measureReal_iUnion_fintype_le _).trans (sum_le_sum fun s _ => ?_))
    · exact Set.mem_iUnion.mpr ⟨f x,sup _ rfl,fun h => hx (Set.mem_iUnion.mpr ⟨_,h⟩)⟩
    · exact ENNReal.toReal_le_of_le_ofReal he.le (small s).le
  rw [sum_const, card_univ, nsmul_eq_mul] at le
  refine (mul_le_mul_of_nonneg_right le l).trans ?_
  have : (Fintype.card S : ℝ) * e = (log (Fintype.card S) + 1)⁻¹ := by
    unfold e; field_simp
  rw [this, inv_mul_le_iff₀ (by positivity)]; linarith

omit [MeasurableSpace X] [BorelSpace X] [Nonempty X] in
/-- Disjoint compact sets have a positive distance. -/
lemma gap {B : S → Set X} (hB : ∀ s, IsClosed (B s))
    (dis : ∀ s t, s ≠ t → Disjoint (B s) (B t)) :
    ∃ δ > 0, ∀ s t, s ≠ t → ∀ x ∈ B s, ∀ y ∈ B t, 2*δ ≤ dist x y := by
  have ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ s t, s ≠ t → ∀ x ∈ B s, ∀ y ∈ B t, 2*δ ≤ dist x y := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun t => ?_
    by_cases ne : s = t
    · exact Eventually.of_forall fun _ h => (h ne).elim
    obtain ⟨r,hr,h⟩ := Metric.exists_pos_forall_lt_edist (hB s).isCompact (hB t) (dis s t ne)
    have r0 : (0:ℝ) < r/2 := by positivity
    filter_upwards [Ioo_mem_nhdsGT r0] with δ hδ _ x hx y hy
    have := h x hx y hy
    rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist] at this
    linarith [hδ.2]
  obtain ⟨δ,h,p⟩ := (ev.and self_mem_nhdsWithin).exists
  exact ⟨δ,p,h⟩

omit [MeasurableSpace X] [BorelSpace X] [Fintype S] in
/-- The names `η_0^n` have at most `2^n s_n(δ)` values if `η` has at most two on each ball. -/
lemma names_card (T : X → X) {η : X → Option S} {δ : ℝ} (d : 0 < δ) (c : X → Option S)
    (two : ∀ z y, dist y z < δ → η y = none ∨ η y = c z) (n : ℕ) :
    ∃ V : Finset (Fin n → Option S), (∀ y, block T η n y ∈ V) ∧ #V ≤ sep T δ n * 2^n := by
  obtain ⟨a,-,near⟩ := largest T d n
  refine ⟨univ.image fun z : Fin (sep T δ n) × (Fin n → Bool) =>
    fun t => if z.2 t then none else c (T^[t.val] (a z.1)),fun y => ?_,?_⟩
  · obtain ⟨i,hi⟩ := near y
    refine mem_image.mpr ⟨(i,fun t => decide (η (T^[t.val] y) = none)),mem_univ _,funext fun t => ?_⟩
    rcases two _ _ (hi t t.isLt) with e|e
    · simp [block, e]
    · by_cases z : η (T^[t.val] y) = none
      · simp [block, z]
      · simp [block, z, ← e]
  · refine card_image_le.trans ?_
    simp

/-- Step 2: `h_μ(T) ≤ h(T) + ln 2 + 1`. -/
theorem rough [IsProbabilityMeasure μ] (ht : MeasurePreserving T μ μ) :
    hmu μ T ≤ ENNReal.ofReal (log 2 + 1) + htop T := by
  refine iSup_le fun Y => iSup_le fun _ => iSup_le fun f => iSup_le fun hf => ?_
  obtain ⟨B,hB,sub,small⟩ := inner (μ := μ) hf
  let η : X → Option Y := fun x => if x ∈ B (f x) then some (f x) else none
  have ηs (x s) : η x = some s ↔ x ∈ B s := by
    unfold η
    constructor
    · intro e
      split_ifs at e with hx
      exact Option.some.inj e ▸ hx
    · intro hx
      obtain rfl : f x = s := sub s hx
      simp [hx]
  have ηn : η ⁻¹' {none} = (⋃ s, B s)ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion, ← ηs,
      Option.eq_none_iff_forall_ne_some, not_exists, ne_eq]
  have hη : Obs η := by
    rintro (_|s)
    · rw [ηn]; exact (MeasurableSet.iUnion fun s => (hB s).measurableSet).compl
    · rw [show η ⁻¹' {some s} = B s from Set.ext fun x => ηs x s]; exact (hB s).measurableSet
  obtain ⟨δ,d,far⟩ := gap hB fun s t ne => Set.disjoint_left.mpr fun x hs ht =>
    ne ((sub s hs).symm.trans (sub t ht))
  let c (z : X) : Option Y := if h : ∃ y, dist y z < δ ∧ η y ≠ none then η h.choose else none
  have two (z y : X) (hy : dist y z < δ) : η y = none ∨ η y = c z := by
    by_cases e : η y = none
    · exact .inl e
    have ex : ∃ y, dist y z < δ ∧ η y ≠ none := ⟨y,hy,e⟩
    right
    simp only [c, dite_eq_left ex]
    obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp e
    obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp ex.choose_spec.2
    rw [hs, ht]
    by_contra ne
    have := far s t (fun e => ne (congrArg some e)) y ((ηs _ _).mp hs) _ ((ηs _ _).mp ht)
    linarith [dist_triangle_right y ex.choose z, ex.choose_spec.1]
  -- the entropy of `η` is at most `ln 2 + h(T)`
  have rη : ENNReal.ofReal (hrate μ T η) ≤ ENNReal.ofReal (log 2) + growth T δ := by
    have lim := (ENNReal.continuous_ofReal.tendsto _).comp (hlimit ht hη)
    rw [← lim.limsup_eq, growth, ← limsup_const_add atTop _ _ (by isBoundedDefault)
      (by isBoundedDefault)]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨V,hV,cV⟩ := names_card T d c two n
    have n0 : (0:ℝ) < n := by exact_mod_cast hn
    have s0 : (0:ℝ) < sep T δ n := by exact_mod_cast sep_pos T d n
    have V0 : (0:ℝ) < #V := by
      exact_mod_cast card_pos.mpr ⟨_,hV (Classical.arbitrary X)⟩
    have b := (h_card (μ := μ) (obs_block ht.measurable hη n) V hV).trans
      (log_le_log V0 (by exact_mod_cast cV : (#V:ℝ) ≤ sep T δ n * 2^n))
    rw [log_mul s0.ne' (by positivity), log_pow] at b
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    rw [div_le_iff₀ n0, add_mul, Dynamics.Entropy.rate, div_mul_cancel₀ _ n0.ne']
    linarith
  -- comparison of `ξ` and `η`
  have cmp : hrate μ T f ≤ hrate μ T η + 1 := by
    have a := mul_le_mul_of_nonneg_left (Ergodic.Entropy.compare ht hf hη) l2.le
    rw [mul_add, ← hrate_eq, ← hrate_eq, mul_sub, mul_comm _ (Ergodic.Entropy.H _ _),
      mul_comm _ (Ergodic.Entropy.H μ η), ← h_eq, ← h_eq] at a
    have b := h_cond (μ := μ) hf hη fun x s e => sub s ((ηs x s).mp e)
    rw [p, ηn] at b
    linarith
  calc ENNReal.ofReal (hrate μ T f) ≤ ENNReal.ofReal (hrate μ T η) + 1 := by
        refine (ENNReal.ofReal_le_ofReal cmp).trans (ENNReal.ofReal_add_le.trans ?_)
        rw [ENNReal.ofReal_one]
    _ ≤ (ENNReal.ofReal (log 2) + growth T δ) + 1 := by gcongr
    _ ≤ (ENNReal.ofReal (log 2) + htop T) + 1 := by
        gcongr
        exact le_iSup (fun ε : Set.Ioi (0:ℝ) => growth T ε) ⟨δ,d⟩
    _ = _ := by rw [ENNReal.ofReal_add l2.le zero_le_one, ENNReal.ofReal_one]; ring

/-! ### Step 3 -/

/-- Step 3, part (a) (Goodwyn): `h_μ(T) ≤ h(T)`, by the rough bound for the powers of `T`. -/
theorem goodwyn [IsProbabilityMeasure μ] (ht : MeasurePreserving T μ μ) : hmu μ T ≤ htop T := by
  by_cases top : htop T = ⊤
  · rw [top]; exact le_top
  have le (m : ℕ) : hmu μ T ≤ ENNReal.ofReal (log 2 + 1) / (m+1 : ℕ) + htop T := by
    have m0 : ((m+1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast m.succ_ne_zero
    have mt : ((m+1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have a := (power_measure ht m.succ_pos).trans ((rough (ht.iterate (m+1))).trans
      (add_le_add_right (power_top T m.succ_pos) _))
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl m0) (.inl mt), ENNReal.add_div,
      mul_comm, ENNReal.mul_div_cancel_right m0 mt] at a
    exact a
  have lim : Tendsto (fun m : ℕ => ENNReal.ofReal (log 2 + 1) / (m+1 : ℕ) + htop T) atTop
      (𝓝 (0 + htop T)) :=
    (by simpa using ENNReal.Tendsto.const_div (ENNReal.tendsto_nat_nhds_top.comp
      (tendsto_add_atTop_nat 1)) (.inr (ENNReal.ofReal_ne_top (r := log 2 + 1))) :
      Tendsto (fun m : ℕ => ENNReal.ofReal (log 2 + 1) / (m+1 : ℕ)) atTop (𝓝 0)).add
      tendsto_const_nhds
  rw [zero_add] at lim
  exact ge_of_tendsto' lim le
end Arche.Lessons.EntropyPrinciple.UpperBound

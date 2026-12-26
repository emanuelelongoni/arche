import Arche.Lessons.Next.N12Chance.EveryWord
import Arche.Lessons.MeasureTheory.Generator
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.CDF

/-!
# Endless tosses carry every sequence of independent variables

The space `C` of endless tossing and its words come from `Arche.Lessons.Next.N12Chance.Endless`.
Tosses, rows, places in a row and variables are numbered from `0`. The value `true` is the digit `1`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Averages.ManyFromOne
open _root_.MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Arche.Lessons.Next.N12Chance.Endless
open Arche.Lessons.Next.N12Chance.EveryWord (measurableSet_start)

variable {P : Measure C}

/-! ## Step 1: independent rows -/

lemma measurable_toss (k : ℕ) : Measurable fun x : C => x k := by
  refine measurable_to_countable' fun b => ?_
  exact measurableSet_start (n := k + 1) {u | u (Fin.last k) = b}

/-- The first `n` tosses lie in given sets. There are `∏ #(E i)` such words, each of chance `2⁻ⁿ`. -/
lemma first_tosses (hP : Invariant P) (n : ℕ) (E : ℕ → Finset Bool) :
    P {x : C | ∀ i < n, x i ∈ E i} = ∏ i ∈ Finset.range n, ((E i).card * 2⁻¹ : ℝ≥0∞) := by
  have e : {x : C | ∀ i < n, x i ∈ E i} =
      {x | start n x ∈ Fintype.piFinset fun i : Fin n => E i} := by
    ext x
    simp only [mem_ofPred_eq, Fintype.mem_piFinset, start]
    exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩
  rw [e, measure_words, Finset.sum_congr rfl fun w _ => words_of_one_length hP w,
    Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, Nat.cast_prod,
    Fin.prod_univ_eq_prod_range (fun i => ((E i).card : ℝ≥0∞)) n]

/-- The same for any finite set of places. -/
lemma some_tosses (hP : Invariant P) (s : Finset ℕ) (E : ℕ → Finset Bool) :
    P {x : C | ∀ i ∈ s, x i ∈ E i} = ∏ i ∈ s, ((E i).card * 2⁻¹ : ℝ≥0∞) := by
  classical
  have sub : s ⊆ Finset.range (s.sup id + 1) := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have e : {x : C | ∀ i ∈ s, x i ∈ E i} =
      {x | ∀ i < s.sup id + 1, x i ∈ if i ∈ s then E i else Finset.univ} := by
    ext x
    simp only [mem_ofPred_eq]
    refine ⟨fun h i _ => ?_, fun h i hi => ?_⟩
    · by_cases c : i ∈ s <;> simp [c, h]
    · simpa [hi] using h i (Finset.mem_range.1 (sub hi))
  rw [e, first_tosses hP, ← Finset.prod_subset sub]
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · intro i _ hi
    simp [hi, ENNReal.mul_inv_cancel]

/-- The tosses are independent. -/
lemma tosses_indep (hP : Invariant P) : iIndepFun (fun k (x : C) => x k) P := by
  classical
  have := hP.1
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun s D _ => ?_
  have one (i : ℕ) : P ((fun x : C => x i) ⁻¹' D i) = ((D i).toFinset.card * 2⁻¹ : ℝ≥0∞) := by
    have := some_tosses hP {i} fun i => (D i).toFinset
    simpa [preimage] using this
  have e : (⋂ i ∈ s, (fun x : C => x i) ⁻¹' D i) = {x | ∀ i ∈ s, x i ∈ (D i).toFinset} := by
    ext; simp
  rw [e, some_tosses hP]
  exact Finset.prod_congr rfl fun i _ => (one i).symm

/-- The bijection from the pairs `(i, j)` to the places. -/
def place : ℕ × ℕ ≃ ℕ := Nat.pairEquiv

/-- The row `i` of the tosses. -/
def row (i : ℕ) (x : C) : ℕ → Bool := fun j => x (place (i, j))

lemma measurable_row (i : ℕ) : Measurable (row i) :=
  measurable_pi_iff.2 fun _ => measurable_toss _

/-- The rows are disjoint groups of the tosses, so they are independent. -/
lemma rows_indep (hP : Invariant P) : iIndepFun row P := by
  have := hP.1
  have pairs : iIndepFun (fun (p : ℕ × ℕ) (x : C) => x (place p)) P :=
    (tosses_indep hP).precomp place.injective
  have prob (p : ℕ × ℕ) : IsProbabilityMeasure (P.map fun x : C => x (place p)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_toss _).aemeasurable).2 inferInstance
  have one (i : ℕ) : iIndepFun (fun j (x : C) => x (place (i, j))) P :=
    pairs.precomp (g := fun j => (i, j)) fun _ _ h => (Prod.ext_iff.1 h).2
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_row]
  have joint := (iIndepFun_iff_map_fun_eq_infinitePi_map fun p => measurable_toss (place p)).1 pairs
  have cur := Measure.infinitePi_map_curry
    (fun (i j : ℕ) => P.map fun x : C => x (place (i, j)))
  have joint' : P.map (fun (x : C) (p : ℕ × ℕ) => x (place p)) =
    Measure.infinitePi fun p : ℕ × ℕ => P.map fun x : C => x (place (p.1, p.2)) := joint
  rw [← joint', Measure.map_map (MeasurableEquiv.measurable _)
    (measurable_pi_iff.2 fun p => measurable_toss _)] at cur
  refine Eq.trans ?_ (cur.trans ?_)
  · rfl
  · congr 1
    funext i
    exact ((iIndepFun_iff_map_fun_eq_infinitePi_map fun j => measurable_toss _).1 (one i)).symm

/-- The number with the binary digits `y`. -/
def number (y : ℕ → Bool) : ℝ := ∑' j, ((y j).toNat : ℝ) / 2 ^ (j + 1)

/-- The number `U_i` that belongs to the row `i`. -/
def U (i : ℕ) (x : C) : ℝ := number (row i x)

lemma tendsto_number (y : ℕ → Bool) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, ((y j).toNat : ℝ) / 2 ^ (j + 1)) atTop
      (𝓝 (number y)) := by
  refine (Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((summable_geometric_two).mul_left (1 / 2 : ℝ))).hasSum.tendsto_sum_nat
  have : ((y j).toNat : ℝ) ≤ 1 := by exact_mod_cast Bool.toNat_le (y j)
  calc ((y j).toNat : ℝ) / 2 ^ (j + 1) ≤ 1 / 2 ^ (j + 1) := by gcongr
    _ = _ := by rw [pow_succ, one_div_pow]; field_simp

lemma measurable_number : Measurable number :=
  measurable_of_tendsto_metrizable (fun _ => Finset.measurable_sum _ fun j _ =>
    ((measurable_of_finite fun b : Bool => (b.toNat : ℝ)).comp (measurable_pi_apply j)).div_const _)
    (tendsto_pi_nhds.2 tendsto_number)

lemma measurable_U (i : ℕ) : Measurable (U i) := measurable_number.comp (measurable_row i)

lemma U_indep (hP : Invariant P) : iIndepFun U P :=
  (rows_indep hP).comp (fun _ => number) fun _ => measurable_number

/-! ## Step 2: each number is uniform -/

/-- The integer `A` that the first `r` digits form. -/
def A (r : ℕ) (y : ℕ → Bool) : ℕ := value (start r y)

lemma A_succ (r : ℕ) (y : ℕ → Bool) : A (r + 1) y = 2 * A r y + (y r).toNat :=
  value_start_succ r y

lemma partial_sum (y : ℕ → Bool) (r : ℕ) :
    ∑ j ∈ Finset.range r, ((y j).toNat : ℝ) / 2 ^ (j + 1) = A r y / 2 ^ r := by
  induction r with
  | zero => simp [A, value]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, A_succ, pow_succ]
    push_cast
    field_simp

/-- `A / 2ʳ ≤ U ≤ (A + 1) / 2ʳ`. -/
lemma between (y : ℕ → Bool) (r : ℕ) :
    (A r y : ℝ) / 2 ^ r ≤ number y ∧ number y ≤ (A r y + 1) / 2 ^ r := by
  have lim := tendsto_number y
  simp_rw [partial_sum] at lim
  have step (n : ℕ) : (A (n + 1) y : ℝ) = 2 * A n y + (y n).toNat := by
    rw [A_succ]; push_cast; rfl
  have bit (n : ℕ) : ((y n).toNat : ℝ) ≤ 1 := by exact_mod_cast Bool.toNat_le (y n)
  constructor
  · refine Monotone.ge_of_tendsto (monotone_nat_of_le_succ fun n => ?_) lim r
    rw [step, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    nlinarith [(by positivity : (0 : ℝ) ≤ (y n).toNat * 2 ^ n)]
  · have z : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have lim' : Tendsto (fun n => ((A n y : ℝ) + 1) / 2 ^ n) atTop (𝓝 (number y)) := by
      simpa [add_div] using lim.add z
    refine Antitone.le_of_tendsto (antitone_nat_of_succ_le fun n => ?_) lim' r
    rw [step, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (bit n) (by positivity : (0 : ℝ) ≤ 2 ^ n)]

lemma number_mem (y : ℕ → Bool) : 0 ≤ number y ∧ number y ≤ 1 := by
  simpa [A, value] using between y 0

/-- Each beginning of the row `i` of length `r` has the chance `2⁻ʳ`. -/
lemma row_word (hP : Invariant P) (i r : ℕ) (w : Fin r → Bool) :
    P {x | start r (row i x) = w} = 2⁻¹ ^ r := by
  classical
  have inj : Function.Injective fun j : Fin r => place (i, j) := fun a b h => by
    simpa [Fin.ext_iff] using h
  let s : Finset ℕ := Finset.univ.image fun j : Fin r => place (i, j)
  let E : ℕ → Finset Bool := fun k =>
    if h : (place.symm k).2 < r then {w ⟨_, h⟩} else ∅
  have hE (j : Fin r) : E (place (i, j)) = {w j} := by simp [E]
  have e : {x : C | start r (row i x) = w} = {x | ∀ k ∈ s, x k ∈ E k} := by
    ext x
    simp only [mem_ofPred_eq, s, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, hE, Finset.mem_singleton]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  rw [e, some_tosses hP, Finset.prod_image inj.injOn]
  simp [hE]

/-- `P(A < a) = a / 2ʳ`, since each value of `A` has the chance `2⁻ʳ`. -/
lemma A_lt (hP : Invariant P) (i r a : ℕ) (ha : a ≤ 2 ^ r) :
    P {x | A r (row i x) < a} = a * 2⁻¹ ^ r := by
  classical
  let T : Finset (Fin r → Bool) := {w | value w < a}
  have inj : Function.Injective (value (n := r)) := fun u v h => by
    obtain ⟨x, rfl⟩ := exists_start u
    obtain ⟨y, rfl⟩ := exists_start v
    exact value_injective x y h
  have all : Finset.univ.image (value (n := r)) = Finset.range (2 ^ r) := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (value_lt w)
    · rw [Finset.card_image_of_injective _ inj]; simp
  have card : T.card = a := by
    rw [← Finset.card_image_of_injective T inj, ← Finset.card_range a]
    congr 1
    ext k
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨fun ⟨w, h, e⟩ => e ▸ h, fun h => ?_⟩
    obtain ⟨w, _, e⟩ := Finset.mem_image.1 (all ▸ Finset.mem_range.2 (h.trans_le ha))
    exact ⟨w, e ▸ h, e⟩
  have e : {x : C | A r (row i x) < a} = ⋃ w ∈ T, {x | start r (row i x) = w} := by
    ext x; simp [T, A]
  have meas (w : Fin r → Bool) : MeasurableSet {x : C | start r (row i x) = w} := by
    have : Measurable fun x : C => start r (row i x) :=
      measurable_pi_iff.2 fun j => measurable_toss _
    exact this (measurableSet_singleton w)
  rw [e, measure_biUnion_finset _ fun w _ => meas w,
    Finset.sum_congr rfl fun w _ => row_word hP i r w, Finset.sum_const, card, nsmul_eq_mul]
  intro u _ v _ ne
  exact Set.disjoint_left.2 fun x h h' => ne (h.symm.trans h')

/-- At most two sequences of digits have the value `u`. -/
lemma two_sequences (u : ℝ) {y z w : ℕ → Bool} (hy : number y = u) (hz : number z = u)
    (hw : number w = u) : y = z ∨ y = w ∨ z = w := by
  by_contra! h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h1
  obtain ⟨b, hb⟩ := Function.ne_iff.1 h2
  obtain ⟨c, hc⟩ := Function.ne_iff.1 h3
  -- a common length at which the three beginnings differ
  let r := a + b + c + 1
  have differ {p q : ℕ → Bool} {k : ℕ} (hk : k < r) (h : p k ≠ q k) : A r p ≠ A r q :=
    fun e => h (congrFun (value_injective (n := r) p q e) ⟨k, hk⟩)
  have k1 := differ (show a < r by omega) ha
  have k2 := differ (show b < r by omega) hb
  have k3 := differ (show c < r by omega) hc
  have near {p : ℕ → Bool} (hp : number p = u) :
      (A r p : ℝ) ≤ u * 2 ^ r ∧ u * 2 ^ r ≤ A r p + 1 := by
    have := between p r
    rw [hp, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)] at this
    exact this
  have close {p q : ℕ → Bool} (hp : number p = u) (hq : number q = u) : A r p ≤ A r q + 1 := by
    exact_mod_cast (near hp).1.trans (near hq).2
  have := close hy hz; have := close hz hy; have := close hy hw
  have := close hw hy; have := close hz hw; have := close hw hz
  omega

/-- The chance that the row `i` is one given sequence is `0`. -/
lemma row_eq (hP : Invariant P) (i : ℕ) (y : ℕ → Bool) : P {x | row i x = y} = 0 := by
  have h (t : ℕ) : P {x | row i x = y} ≤ 2⁻¹ ^ t := by
    rw [← row_word hP i t (start t y)]
    exact measure_mono fun x (hx : row i x = y) => by simp [hx]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)) h)
    bot_le

lemma U_eq (hP : Invariant P) (i : ℕ) (u : ℝ) : P {x | U i x = u} = 0 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, ∀ y, number y = u → y = a ∨ y = b := by
    by_cases h : ∃ a, number a = u
    · obtain ⟨a, ha⟩ := h
      by_cases h' : ∃ b, number b = u ∧ b ≠ a
      · obtain ⟨b, hb, ne⟩ := h'
        refine ⟨a, b, fun y hy => ?_⟩
        rcases two_sequences u hy ha hb with k | k | k
        · exact .inl k
        · exact .inr k
        · exact absurd k.symm ne
      · push Not at h'
        exact ⟨a, a, fun y hy => .inl (h' y hy)⟩
    · push Not at h
      exact ⟨fun _ => true, fun _ => true, fun y hy => absurd hy (h y)⟩
  exact measure_mono_null (t := {x | row i x = a} ∪ {x | row i x = b}) (fun x hx => hab _ hx)
    (measure_union_null (row_eq hP i a) (row_eq hP i b))

/-- First the fractions `u = a / 2ʳ`. -/
lemma U_dyadic (hP : Invariant P) (i r a : ℕ) (ha : a ≤ 2 ^ r) :
    P.real {x | U i x ≤ a / 2 ^ r} = a / 2 ^ r := by
  have h0 : (0 : ℝ) < 2 ^ r := by positivity
  have h1 : {x | A r (row i x) < a} ⊆ {x | U i x ≤ a / 2 ^ r} := fun x hx => by
    refine (between (row i x) r).2.trans ?_
    have : ((A r (row i x) : ℝ) + 1) ≤ a := by exact_mod_cast Nat.succ_le_of_lt hx
    gcongr
  have h2 : {x | U i x ≤ a / 2 ^ r} ⊆ {x | A r (row i x) < a} ∪ {x | U i x = a / 2 ^ r} := by
    intro x hx
    by_cases c : A r (row i x) < a
    · exact .inl c
    · refine .inr (le_antisymm hx (le_trans ?_ (between (row i x) r).1))
      have : (a : ℝ) ≤ A r (row i x) := by exact_mod_cast not_lt.1 c
      gcongr
  have e : P {x | U i x ≤ a / 2 ^ r} = P {x | A r (row i x) < a} := by
    refine le_antisymm ((measure_mono h2).trans ((measure_union_le _ _).trans ?_)) (measure_mono h1)
    rw [U_eq hP, add_zero]
  rw [Measure.real, e, A_lt hP i r a ha]
  simp [div_eq_mul_inv]

/-- Step 2. `P(U_i ≤ u) = u` for `0 ≤ u ≤ 1`. -/
lemma U_uniform (hP : Invariant P) (i : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    P.real {x | U i x ≤ u} = u := by
  have := hP.1
  have z : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have mono {v w : ℝ} (h : v ≤ w) : P.real {x | U i x ≤ v} ≤ P.real {x | U i x ≤ w} :=
    measureReal_mono fun x (hx : U i x ≤ v) => hx.trans h
  -- the fractions `v ≤ u ≤ w` with the denominator `2ʳ`
  have low (r : ℕ) : u - 1 / 2 ^ r ≤ P.real {x | U i x ≤ u} := by
    have p : (0 : ℝ) < 2 ^ r := by positivity
    have a : ⌊u * 2 ^ r⌋₊ ≤ 2 ^ r := Nat.floor_le_of_le (by push_cast; nlinarith)
    refine le_trans ?_ (mono (v := ⌊u * 2 ^ r⌋₊ / 2 ^ r) ?_)
    · rw [U_dyadic hP i r _ a, le_div_iff₀ p, sub_mul, one_div_mul_cancel p.ne']
      linarith [Nat.lt_floor_add_one (u * 2 ^ r)]
    · rw [div_le_iff₀ p]; exact Nat.floor_le (by positivity)
  have high (r : ℕ) : P.real {x | U i x ≤ u} ≤ u + 1 / 2 ^ r := by
    have p : (0 : ℝ) < 2 ^ r := by positivity
    have a : ⌈u * 2 ^ r⌉₊ ≤ 2 ^ r := Nat.ceil_le.2 (by push_cast; nlinarith)
    refine (mono (w := ⌈u * 2 ^ r⌉₊ / 2 ^ r) ?_).trans ?_
    · rw [le_div_iff₀ p]; exact Nat.le_ceil _
    · rw [U_dyadic hP i r _ a, div_le_iff₀ p, add_mul, one_div_mul_cancel p.ne']
      exact (Nat.ceil_lt_add_one (by positivity)).le
  refine le_antisymm (ge_of_tendsto' (x := atTop) ?_ high) (le_of_tendsto' (x := atTop) ?_ low)
  · simpa using z.const_add u
  · simpa using z.const_sub u

/-! ## Step 3: the wanted laws -/

variable (μ : Measure ℝ)

/-- `q(u)` is the smallest `t` with `F(t) ≥ u`, where `F(t) = μ((-∞, t])`. -/
def q (u : ℝ) : ℝ := sInf {t | u ≤ μ.real (Iic t)}

/-- The smallest `t` exists, and `q(u) ≤ t` if and only if `u ≤ F(t)`. -/
lemma q_spec [IsProbabilityMeasure μ] {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    IsLeast {t | u ≤ μ.real (Iic t)} (q μ u) ∧ ∀ t, q μ u ≤ t ↔ u ≤ μ.real (Iic t) := by
  let S := {t | u ≤ μ.real (Iic t)}
  have F (t : ℝ) : μ.real (Iic t) = cdf μ t := (cdf_eq_real μ t).symm
  have mono {s t : ℝ} (h : s ≤ t) : μ.real (Iic s) ≤ μ.real (Iic t) :=
    measureReal_mono (Iic_subset_Iic.2 h)
  have ne : S.Nonempty := by
    obtain ⟨t, ht⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds h1)).exists
    exact ⟨t, by rw [mem_ofPred_eq, F]; exact ht.le⟩
  have bdd : BddBelow S := by
    obtain ⟨t, ht⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds h0)).exists
    refine ⟨t, fun s (hs : u ≤ _) => le_of_not_gt fun c => ?_⟩
    have := hs.trans (mono c.le)
    rw [F] at this
    linarith
  -- by continuity from the right the infimum belongs to the set
  have mem : q μ u ∈ S := by
    have right : Tendsto (cdf μ) (𝓝[>] (q μ u)) (𝓝 (cdf μ (q μ u))) :=
      ((cdf μ).right_continuous (q μ u)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    rw [mem_ofPred_eq, F]
    refine ge_of_tendsto right (eventually_nhdsWithin_of_forall fun t ht => ?_)
    obtain ⟨s, hs, st⟩ := exists_lt_of_csInf_lt ne ht
    rw [← F]
    exact le_trans hs (mono st.le)
  exact ⟨⟨mem, fun t ht => csInf_le bdd ht⟩,
    fun t => ⟨fun h => le_trans mem (mono h), fun h => csInf_le bdd h⟩⟩

/-- `q` where it is defined, and `0` elsewhere. -/
def Q (u : ℝ) : ℝ := if 0 < u ∧ u < 1 then q μ u else 0

lemma measurable_Q [IsProbabilityMeasure μ] : Measurable (Q μ) := by
  -- `q` is monotone on the interval, so its part there is measurable
  have m : MonotoneOn (q μ) (Ioo 0 1) := fun u hu v hv h =>
    ((q_spec μ hu.1 hu.2).2 _).2 (h.trans (q_spec μ hv.1 hv.2).1.1)
  have k : Measurable ((Ioo (0 : ℝ) 1).domRestrict (q μ)) :=
    Monotone.measurable fun u v h => m u.2 v.2 h
  refine measurable_of_restrict_of_restrict_compl (s := Ioo (0 : ℝ) 1) measurableSet_Ioo ?_ ?_
  · convert k using 1
    funext u
    exact ite_eq_left (show 0 < (u : ℝ) ∧ (u : ℝ) < 1 from u.2)
  · convert measurable_const (a := (0 : ℝ)) using 1
    funext u
    exact ite_eq_right (show ¬ (0 < (u : ℝ) ∧ (u : ℝ) < 1) from u.2)

/-- The variable `X_i = q_i(U_i)`. -/
def X (μ : ℕ → Measure ℝ) (i : ℕ) (x : C) : ℝ := Q (μ i) (U i x)

/-- `P(X_i ≤ t) = P(U_i ≤ F_i(t)) = F_i(t)`. -/
lemma X_le (hP : Invariant P) (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : ℕ)
    (t : ℝ) : P.real {x | X μ i x ≤ t} = (μ i).real (Iic t) := by
  have null : ∀ᵐ x ∂P, U i x ≠ 0 ∧ U i x ≠ 1 := by
    refine Eventually.and ?_ ?_ <;>
    · rw [ae_iff]; simpa using U_eq hP i _
  have e : {x | X μ i x ≤ t} =ᵐ[P] {x | U i x ≤ (μ i).real (Iic t)} := by
    filter_upwards [null] with x hx
    have h0 : 0 < U i x := lt_of_le_of_ne (number_mem _).1 hx.1.symm
    have h1 : U i x < 1 := lt_of_le_of_ne (number_mem _).2 hx.2
    change X μ i x ≤ t ↔ U i x ≤ _
    rw [X, Q, ite_eq_left ⟨h0, h1⟩]
    exact (q_spec (μ i) h0 h1).2 t
  rw [measureReal_congr e, U_uniform hP i measureReal_nonneg measureReal_le_one]

lemma measurable_X (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : ℕ) :
    Measurable (X μ i) := (measurable_Q (μ i)).comp (measurable_U i)

/-- The half-lines and the whole line are closed under intersections and generate the Borel sets,
so the law of `X_i` is `μ_i`. -/
lemma X_law (hP : Invariant P) (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : ℕ) :
    P.map (X μ i) = μ i := by
  have := hP.1
  have : IsProbabilityMeasure (P.map (X μ i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_X μ i).aemeasurable).2 inferInstance
  refine Arche.Lessons.MeasureTheory.Generator.uniqueness (E := insert univ (range Iic)) ?_ (mem_insert _ _) ?_ _ _ ?_
  · rw [MeasurableSpace.generateFrom_insert_univ, ← borel_eq_generateFrom_Iic]
    exact BorelSpace.measurable_eq
  · rintro _ (rfl | ⟨s, rfl⟩) _ (rfl | ⟨t, rfl⟩)
    · simp
    · simp
    · simp
    · exact .inr ⟨min s t, Iic_inter_Iic.symm⟩
  · rintro _ (rfl | ⟨t, rfl⟩)
    · simp
    · rw [Measure.map_apply (measurable_X μ i) measurableSet_Iic]
      exact (measureReal_eq_measureReal_iff).1 (X_le hP μ i t)

/-- Certifies `prob.averages.many-from-one.proof`. Let `P` be the probability of endless tosses,
that is, the one that no turning over of a toss changes. For any laws `μ 0, μ 1, …` on the line
there are independent random variables on the space of endless tosses with these laws. -/
theorem many_from_one (P : Measure C) (hP : Invariant P) (μ : ℕ → Measure ℝ)
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) :
    ∃ X : ℕ → C → ℝ, (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧
      ∀ i (B : Set ℝ), MeasurableSet B → P {x | X i x ∈ B} = μ i B :=
  ⟨X μ, measurable_X μ, (U_indep hP).comp (fun i => Q (μ i)) fun i => measurable_Q (μ i),
    fun i B hB => by rw [← X_law hP μ i, Measure.map_apply (measurable_X μ i) hB]; rfl⟩

end Arche.Lessons.Next.N12Averages.ManyFromOne

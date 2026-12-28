import Mathlib.Topology.Order.IntermediateValue
import Arche.Lessons.MeasureTheory.Generator
import Arche.Lessons.Next.N14Return.Criterion

/-!
The map `x ↦ x - 1/(x-1) - 1/(x+1)`: every number has three preimages, whose sum is the number;
the map preserves length; every orbit comes to `[-2,2]`, and so almost every point of every Borel
set returns.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace Arche.Lessons.Next.N14Return.TwoPoles

/-- The map of the problem. -/
def T (x : ℝ) : ℝ := if x = 1 ∨ x = -1 then 0 else x - 1 / (x - 1) - 1 / (x + 1)

lemma T_of {x : ℝ} (h1 : x ≠ 1) (h2 : x ≠ -1) : T x = x - (x - 1)⁻¹ - (x + 1)⁻¹ := by
  rw [T, ite_eq_right (by tauto), one_div, one_div]

lemma T_meas : Measurable T := by
  have m : Measurable fun x : ℝ => x - 1 / (x - 1) - 1 / (x + 1) := by fun_prop
  refine Measurable.ite ?_ measurable_const m
  exact (measurableSet_singleton (1 : ℝ)).union (measurableSet_singleton (-1 : ℝ))

/-! ### Step 1: three preimages with the sum `c` -/

lemma inv_lt {u v : ℝ} (h : u < v) (s : 0 < u * v) : v⁻¹ < u⁻¹ := by
  have hu : u ≠ 0 := left_ne_zero_of_mul s.ne'
  have hv : v ≠ 0 := right_ne_zero_of_mul s.ne'
  have e : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by field_simp
  have : 0 < (v - u) / (u * v) := div_pos (sub_pos.2 h) s
  linarith

/-- On an interval without `±1` the three summands are strictly increasing. -/
lemma mono_on {I : Set ℝ} (h1 : ∀ x ∈ I, ∀ y ∈ I, 0 < (x - 1) * (y - 1))
    (h2 : ∀ x ∈ I, ∀ y ∈ I, 0 < (x + 1) * (y + 1)) : StrictMonoOn T I := by
  intro x hx y hy l
  have ne {z : ℝ} (hz : z ∈ I) : z ≠ 1 ∧ z ≠ -1 :=
    ⟨by rintro rfl; simpa using h1 _ hz _ hz, by rintro rfl; simpa using h2 _ hz _ hz⟩
  rw [T_of (ne hx).1 (ne hx).2, T_of (ne hy).1 (ne hy).2]
  have a := inv_lt (sub_lt_sub_right l 1) (h1 x hx y hy)
  have b := inv_lt (add_lt_add_left l 1) (h2 x hx y hy)
  linarith

lemma cont_on {I : Set ℝ} (h : ∀ x ∈ I, x ≠ 1 ∧ x ≠ -1) : ContinuousOn T I := by
  have c : ContinuousOn (fun x : ℝ => x - (x - 1)⁻¹ - (x + 1)⁻¹) I := fun x hx => by
    have a : x - 1 ≠ 0 := sub_ne_zero.2 (h x hx).1
    have b : x + 1 ≠ 0 := fun e => (h x hx).2 (by linarith)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  exact c.congr fun x hx => T_of (h x hx).1 (h x hx).2

/-- On the right of the pole `p` the function `(x - p)⁻¹` tends to `∞`, on the left to `-∞`. -/
lemma pole_right (p : ℝ) : Tendsto (fun x : ℝ => (x - p)⁻¹) (𝓝[>] p) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((continuous_sub_right p).tendsto' p 0 (sub_self p)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : p < x) using sub_pos.2 hx

lemma pole_left (p : ℝ) : Tendsto (fun x : ℝ => (x - p)⁻¹) (𝓝[<] p) atBot := by
  refine tendsto_inv_nhdsLT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((continuous_sub_right p).tendsto' p 0 (sub_self p)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < p) using sub_neg.2 hx

/-- Near `1` the other two summands have a limit, and so near `-1`. -/
lemma rest_one : Tendsto (fun x : ℝ => x - (x + 1)⁻¹) (𝓝 1) (𝓝 (1 - (1 + 1)⁻¹)) :=
  tendsto_id.sub ((tendsto_id.add_const 1).inv₀ (by norm_num))
lemma rest_neg : Tendsto (fun x : ℝ => x - (x - 1)⁻¹) (𝓝 (-1)) (𝓝 (-1 - (-1 - 1)⁻¹)) :=
  tendsto_id.sub ((tendsto_id.sub_const 1).inv₀ (by norm_num))

lemma ev_ne {p : ℝ} : ∀ᶠ x in 𝓝[≠] p, x ≠ 1 ∧ x ≠ -1 := by
  have h (q : ℝ) : ∀ᶠ x in 𝓝[≠] p, x ≠ q := by
    rcases eq_or_ne p q with rfl | h
    · exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
  exact (h 1).and (h (-1))

lemma one_right : Tendsto T (𝓝[>] 1) atBot := by
  have := (rest_one.mono_left (nhdsWithin_le_nhds (s := Ioi 1))).add_atBot
    (tendsto_neg_atTop_atBot.comp (pole_right 1))
  refine this.congr' ?_
  filter_upwards [(ev_ne (p := 1)).filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)] with x h
  rw [T_of h.1 h.2]; simp only [Function.comp]; ring

lemma one_left : Tendsto T (𝓝[<] 1) atTop := by
  have := (rest_one.mono_left (nhdsWithin_le_nhds (s := Iio 1))).add_atTop
    (tendsto_neg_atBot_atTop.comp (pole_left 1))
  refine this.congr' ?_
  filter_upwards [(ev_ne (p := 1)).filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx)] with x h
  rw [T_of h.1 h.2]; simp only [Function.comp]; ring

lemma neg_right : Tendsto T (𝓝[>] (-1)) atBot := by
  have := (rest_neg.mono_left (nhdsWithin_le_nhds (s := Ioi (-1)))).add_atBot
    (tendsto_neg_atTop_atBot.comp (pole_right (-1)))
  refine this.congr' ?_
  filter_upwards [(ev_ne (p := -1)).filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)] with x h
  rw [T_of h.1 h.2]; simp only [Function.comp, sub_neg_eq_add]; ring

lemma neg_left : Tendsto T (𝓝[<] (-1)) atTop := by
  have := (rest_neg.mono_left (nhdsWithin_le_nhds (s := Iio (-1)))).add_atTop
    (tendsto_neg_atBot_atTop.comp (pole_left (-1)))
  refine this.congr' ?_
  filter_upwards [(ev_ne (p := -1)).filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx)] with x h
  rw [T_of h.1 h.2]; simp only [Function.comp, sub_neg_eq_add]; ring

lemma at_top : Tendsto T atTop atTop := by
  have h (a : ℝ) : Tendsto (fun x : ℝ => (x + a)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ a tendsto_id)
  refine (tendsto_id.atTop_add ((h (-1)).add (h 1)).neg).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [T_of hx.ne' (by linarith)]; simp only [id, ← sub_eq_add_neg]; ring

lemma at_bot : Tendsto T atBot atBot := by
  have h (a : ℝ) : Tendsto (fun x : ℝ => (x + a)⁻¹) atBot (𝓝 0) :=
    tendsto_inv_atBot_zero.comp (tendsto_atBot_add_const_right _ a tendsto_id)
  refine (tendsto_id.atBot_add ((h (-1)).add (h 1)).neg).congr' ?_
  filter_upwards [eventually_lt_atBot (-1)] with x hx
  rw [T_of (by linarith) hx.ne]; simp only [id, ← sub_eq_add_neg]; ring

lemma mono₁ : StrictMonoOn T (Iio (-1)) :=
  mono_on (fun x (hx : x < -1) y (hy : y < -1) => mul_pos_of_neg_of_neg (by linarith) (by linarith))
    fun x (hx : x < -1) y (hy : y < -1) => mul_pos_of_neg_of_neg (by linarith) (by linarith)
lemma mono₂ : StrictMonoOn T (Ioo (-1) 1) :=
  mono_on (fun x hx y hy => mul_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hy.2]))
    fun x hx y hy => mul_pos (by linarith [hx.1]) (by linarith [hy.1])
lemma mono₃ : StrictMonoOn T (Ioi 1) :=
  mono_on (fun x (hx : 1 < x) y (hy : 1 < y) => mul_pos (by linarith) (by linarith))
    fun x (hx : 1 < x) y (hy : 1 < y) => mul_pos (by linarith) (by linarith)

/-- On each of the three intervals every value is taken. -/
lemma onto₁ (c : ℝ) : ∃ y ∈ Iio (-1 : ℝ), T y = c :=
  (cont_on fun x (hx : x < -1) => ⟨by linarith, hx.ne⟩).surjOn_of_tendsto ⟨-2, by norm_num⟩
    (tendsto_comp_val_Iio_atBot.2 at_bot) ((tendsto_comp_coe_Iio_atTop (.of_dense _)).2 neg_left) (mem_univ c)
lemma onto₂ (c : ℝ) : ∃ y ∈ Ioo (-1 : ℝ) 1, T y = c :=
  (cont_on fun x (hx : x ∈ Ioo (-1 : ℝ) 1) => ⟨hx.2.ne, hx.1.ne'⟩).surjOn_of_tendsto
    ⟨0, by norm_num⟩ ((tendsto_comp_coe_Ioo_atBot (by norm_num)).2 neg_right)
    ((tendsto_comp_coe_Ioo_atTop (by norm_num)).2 one_left) (mem_univ c)
lemma onto₃ (c : ℝ) : ∃ y ∈ Ioi (1 : ℝ), T y = c :=
  (cont_on fun x (hx : 1 < x) => ⟨hx.ne', by linarith⟩).surjOn_of_tendsto ⟨2, by norm_num⟩
    ((tendsto_comp_coe_Ioi_atBot (.of_dense _)).2 one_right) (tendsto_comp_val_Ioi_atTop.2 at_top) (mem_univ c)

/-- The preimages of `c` in the three intervals. -/
def y₁ (c : ℝ) : ℝ := (onto₁ c).choose
def y₂ (c : ℝ) : ℝ := (onto₂ c).choose
def y₃ (c : ℝ) : ℝ := (onto₃ c).choose
lemma in₁ (c : ℝ) : y₁ c ∈ (Iio (-1) : Set ℝ) := (onto₁ c).choose_spec.1
lemma val₁ (c : ℝ) : T (y₁ c) = c := (onto₁ c).choose_spec.2
lemma in₂ (c : ℝ) : y₂ c ∈ (Ioo (-1) 1 : Set ℝ) := (onto₂ c).choose_spec.1
lemma val₂ (c : ℝ) : T (y₂ c) = c := (onto₂ c).choose_spec.2
lemma in₃ (c : ℝ) : y₃ c ∈ (Ioi 1 : Set ℝ) := (onto₃ c).choose_spec.1
lemma val₃ (c : ℝ) : T (y₃ c) = c := (onto₃ c).choose_spec.2

/-- There are no other preimages. -/
lemma preimages {y c : ℝ} (h1 : y ≠ 1) (h2 : y ≠ -1) :
    T y = c ↔ y = y₁ c ∨ y = y₂ c ∨ y = y₃ c := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne h2 with a | a
    · exact Or.inl (mono₁.injOn a (in₁ c) (h.trans (val₁ c).symm))
    rcases lt_or_gt_of_ne h1 with b | b
    · exact Or.inr (Or.inl (mono₂.injOn ⟨a, b⟩ (in₂ c) (h.trans (val₂ c).symm)))
    · exact Or.inr (Or.inr (mono₃.injOn b (in₃ c) (h.trans (val₃ c).symm)))
  · rintro (rfl | rfl | rfl)
    exacts [val₁ c, val₂ c, val₃ c]

/-- For `y ≠ ±1` the equation `T(y) = c` is `y³ - cy² - 3y + c = 0`. -/
lemma cubic {y c : ℝ} (h1 : y ≠ 1) (h2 : y ≠ -1) :
    T y = c ↔ y ^ 3 - c * y ^ 2 - 3 * y + c = 0 := by
  have a : y - 1 ≠ 0 := sub_ne_zero.2 h1
  have b : y + 1 ≠ 0 := fun e => h2 (by linarith)
  have e : (T y - c) * ((y - 1) * (y + 1)) = y ^ 3 - c * y ^ 2 - 3 * y + c := by
    rw [T_of h1 h2]; field_simp; ring
  rw [← e, mul_eq_zero, or_iff_left (mul_ne_zero a b), sub_eq_zero]

/-- Three different roots of the polynomial have the sum `c`. -/
lemma sum_roots (c : ℝ) : y₁ c + y₂ c + y₃ c = c := by
  have h1 : y₁ c < -1 := in₁ c
  have h2 := in₂ c
  have h3 : 1 < y₃ c := in₃ c
  have r1 := (cubic (by linarith) h1.ne).1 (val₁ c)
  have r2 := (cubic h2.2.ne h2.1.ne').1 (val₂ c)
  have r3 := (cubic h3.ne' (by linarith)).1 (val₃ c)
  set a := y₁ c
  set b := y₂ c
  set d := y₃ c
  have ab : a ^ 2 + a * b + b ^ 2 - c * (a + b) - 3 = 0 := by
    refine (mul_eq_zero.1 (?_ : (a - b) * _ = 0)).resolve_left (by linarith [h2.1])
    linear_combination r1 - r2
  have bd : b ^ 2 + b * d + d ^ 2 - c * (b + d) - 3 = 0 := by
    refine (mul_eq_zero.1 (?_ : (b - d) * _ = 0)).resolve_left (by linarith [h2.2])
    linear_combination r2 - r3
  have : a + b + d - c = 0 := by
    refine (mul_eq_zero.1 (?_ : (a - d) * _ = 0)).resolve_left (by linarith)
    linear_combination ab - bd
  linarith

/-- So these are the three roots. -/
lemma factor (c y : ℝ) :
    y ^ 3 - c * y ^ 2 - 3 * y + c = (y - y₁ c) * (y - y₂ c) * (y - y₃ c) := by
  have h1 : y₁ c < -1 := in₁ c
  have h2 := in₂ c
  have r1 := (cubic (by linarith) h1.ne).1 (val₁ c)
  have r2 := (cubic h2.2.ne h2.1.ne').1 (val₂ c)
  have s := sum_roots c
  set a := y₁ c
  set b := y₂ c
  have e : y₃ c = c - a - b := by linarith
  have ab : a ^ 2 + a * b + b ^ 2 - c * (a + b) - 3 = 0 := by
    refine (mul_eq_zero.1 (?_ : (a - b) * _ = 0)).resolve_left (by linarith [h2.1])
    linear_combination r1 - r2
  rw [e]
  linear_combination (y - a) * ab + r1

/-! ### Step 2: length is preserved -/

/-- The inverse of a strictly increasing function is strictly increasing. -/
lemma inverse {I : Set ℝ} (m : StrictMonoOn T I) {g : ℝ → ℝ} (h : ∀ c, g c ∈ I)
    (v : ∀ c, T (g c) = c) : StrictMono g := fun a b l => by
  rwa [← m.lt_iff_lt (h a) (h b), v, v]

/-- In one of the intervals the preimage of `[a,b]` is an interval. -/
lemma part {I : Set ℝ} (m : StrictMonoOn T I) {g : ℝ → ℝ} (h : ∀ c, g c ∈ I)
    (v : ∀ c, T (g c) = c) {y : ℝ} (hy : y ∈ I) (a b : ℝ) :
    y ∈ Icc (g a) (g b) ↔ T y ∈ Icc a b := by
  rw [mem_Icc, mem_Icc, ← m.le_iff_le (h a) hy, ← m.le_iff_le hy (h b), v, v]

/-- Up to the points `±1` the preimage of `[a,b]` is the union of three intervals. -/
lemma pre (a b : ℝ) : T ⁻¹' Icc a b \ {1, -1} =
    Icc (y₁ a) (y₁ b) ∪ (Icc (y₂ a) (y₂ b) ∪ Icc (y₃ a) (y₃ b)) := by
  ext y
  have b1 : y₁ b < -1 := in₁ b
  have a2 := (in₂ a).1
  have b2 := (in₂ b).2
  have a3 : 1 < y₃ a := in₃ a
  simp only [Set.mem_sdiff, mem_preimage, mem_insert_iff, mem_singleton_iff, mem_union, not_or]
  constructor
  · rintro ⟨h, h1, h2⟩
    rcases lt_or_gt_of_ne h2 with l | l
    · exact Or.inl ((part mono₁ in₁ val₁ l a b).2 h)
    rcases lt_or_gt_of_ne h1 with k | k
    · exact Or.inr (Or.inl ((part mono₂ in₂ val₂ ⟨l, k⟩ a b).2 h))
    · exact Or.inr (Or.inr ((part mono₃ in₃ val₃ k a b).2 h))
  · rintro (h | h | h)
    · have l : y < -1 := h.2.trans_lt b1
      exact ⟨(part mono₁ in₁ val₁ l a b).1 h, by linarith, l.ne⟩
    · have l : y ∈ Ioo (-1 : ℝ) 1 := ⟨a2.trans_le h.1, h.2.trans_lt b2⟩
      exact ⟨(part mono₂ in₂ val₂ l a b).1 h, l.2.ne, l.1.ne'⟩
    · have l : 1 < y := a3.trans_le h.1
      exact ⟨(part mono₃ in₃ val₃ l a b).1 h, l.ne', by linarith⟩

/-- The three lengths have the sum `b - a`. -/
lemma interval (a b : ℝ) : volume (T ⁻¹' Icc a b) = volume (Icc a b) := by
  rcases lt_or_ge b a with h | h
  · simp [Icc_eq_empty h.not_ge]
  have b1 : y₁ b < -1 := in₁ b
  have a2 := (in₂ a).1
  have b2 := (in₂ b).2
  have a3 : 1 < y₃ a := in₃ a
  have m1 := (inverse mono₁ in₁ val₁).monotone h
  have m2 := (inverse mono₂ in₂ val₂).monotone h
  have m3 := (inverse mono₃ in₃ val₃).monotone h
  have null : volume ({1, -1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  rw [← measure_sdiff_null null, pre, measure_union ?_ (measurableSet_Icc.union measurableSet_Icc),
    measure_union ?_ measurableSet_Icc, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_add (sub_nonneg.2 m2) (sub_nonneg.2 m3),
    ← ENNReal.ofReal_add (sub_nonneg.2 m1) (by linarith)]
  · congr 1
    linarith [sum_roots a, sum_roots b]
  · refine disjoint_left.2 fun y k l => ?_
    linarith [k.2, l.1]
  · refine disjoint_left.2 fun y k l => ?_
    rcases l with l | l <;> linarith [k.2, l.1]

/-- From closed intervals to Borel sets: a measure `ν` on the line that gives each closed interval
its length is the length. Cut to `[-M,M]` both are finite and agree on closed intervals and on the
whole line. -/
lemma from_intervals {ν : Measure ℝ} (val : ∀ a b : ℝ, ν (Icc a b) = volume (Icc a b)) :
    ν = volume := by
  refine (Measure.ext_iff_of_iUnion_eq_univ (s := fun M : ℕ => Icc (-(M : ℝ)) M) ?_).2 fun M => ?_
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨M, hM⟩ := exists_nat_ge |x|
    exact ⟨M, abs_le.1 hM⟩
  have f1 : IsFiniteMeasure (ν.restrict (Icc (-(M : ℝ)) M)) :=
    ⟨by rw [Measure.restrict_apply_univ, val]; exact measure_Icc_lt_top⟩
  let E : Set (Set ℝ) := insert univ {s | ∃ a b, s = Icc a b}
  have gen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom E := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Icc ℝ]
      exact MeasurableSpace.generateFrom_mono fun _ ⟨a, b, _, e⟩ => Or.inr ⟨a, b, e.symm⟩
    · rintro _ (rfl | ⟨a, b, rfl⟩)
      exacts [.univ, measurableSet_Icc]
  refine MeasureTheory.Generator.uniqueness gen (Or.inl rfl) ?_ _ _ ?_
  · rintro _ (rfl | ⟨a, b, rfl⟩) _ (rfl | ⟨c, d, rfl⟩)
    · exact Or.inl (univ_inter _)
    · exact Or.inr ⟨c, d, univ_inter _⟩
    · exact Or.inr ⟨a, b, inter_univ _⟩
    · exact Or.inr ⟨_, _, Icc_inter_Icc⟩
  · rintro _ (rfl | ⟨a, b, rfl⟩)
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, val]
    · rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
        Icc_inter_Icc, val]

lemma preserves : MeasurePreserving T volume volume :=
  ⟨T_meas, from_intervals fun a b => by rw [Measure.map_apply T_meas measurableSet_Icc, interval]⟩

/-! ### Step 3: every orbit visits `[-2,2]` -/

/-- Outside `[-2,2]` the map keeps the sign, and `|x| - |T(x)| = 2|x|/(x²-1) > 2/|x|`. -/
lemma fall {x : ℝ} (h : 2 < |x|) :
    0 < x * T x ∧ |x| - |T x| = 2 * |x| / (x ^ 2 - 1) ∧ 2 / |x| < |x| - |T x| := by
  have sq : 4 < x ^ 2 := by rw [← sq_abs]; nlinarith
  have h1 : x ≠ 1 := by rintro rfl; norm_num at sq
  have h2 : x ≠ -1 := by rintro rfl; norm_num at sq
  have a : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have b : x + 1 ≠ 0 := fun e => h2 (by linarith)
  have q : 0 < x ^ 2 - 1 := by linarith
  have e : T x = x * (1 - 2 / (x ^ 2 - 1)) := by
    have := q.ne'
    rw [T_of h1 h2]
    have f : (x - 1)⁻¹ + (x + 1)⁻¹ = x * (2 / (x ^ 2 - 1)) := by field_simp; ring
    linear_combination -f
  -- the bracket lies between `1/3` and `1`
  have low : 1 / 3 < 1 - 2 / (x ^ 2 - 1) := by
    have : 2 / (x ^ 2 - 1) < 2 / 3 := div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have eq : |x| - |T x| = 2 * |x| / (x ^ 2 - 1) := by
    rw [e, abs_mul, abs_of_pos (a := 1 - _) (by linarith)]; ring
  refine ⟨?_, eq, ?_⟩
  · rw [e, ← mul_assoc]
    exact mul_pos (by nlinarith) (by linarith)
  · have p : 0 < |x| := by linarith
    rw [eq, div_lt_div_iff₀ p q]
    nlinarith [sq_abs x]

lemma comes (x : ℝ) : ∃ n : ℕ, T^[n] x ∈ Icc (-2 : ℝ) 2 := by
  by_contra! no
  have out (n : ℕ) : 2 < |T^[n] x| := not_le.1 fun k => no n (abs_le.1 k)
  have pos : 0 < |x| := two_pos.trans (out 0)
  -- each step takes away more than `2/|x|`, where `x` is the start
  have down (n : ℕ) : |T^[n] x| ≤ |x| - n * (2 / |x|) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have le : |T^[n] x| ≤ |x| := ih.trans (sub_le_self _ (by positivity))
      have big : 2 / |x| ≤ 2 / |T^[n] x| :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith [out n]) le
      have := (fall (out n)).2.2
      rw [Function.iterate_succ_apply']
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (|x| * |x|)
  have : |x| ≤ n * (2 / |x|) := by
    rw [← mul_div_assoc, le_div_iff₀ pos]; linarith [mul_self_nonneg |x|]
  linarith [out n, down n]

/-- x.ana.recurrence.two-poles.solution. (a) Every `c` has exactly three preimages under `T` apart
from `±1`, one in each of `(-∞,-1)`, `(-1,1)` and `(1,∞)`; they are the three roots of
`y³ - cy² - 3y + c`, and their sum is `c`. (b) `T` preserves length. (c) Outside `[-2,2]` the
absolute value falls in each step, every orbit visits `[-2,2]`, and almost every point of a Borel
set `B` returns to `B` infinitely often. -/
theorem twoPoles :
    (∀ c : ℝ, ∃ a b d : ℝ, a < -1 ∧ (-1 < b ∧ b < 1) ∧ 1 < d ∧
      {y | y ≠ 1 ∧ y ≠ -1 ∧ T y = c} = {a, b, d} ∧
      (∀ y, y ^ 3 - c * y ^ 2 - 3 * y + c = (y - a) * (y - b) * (y - d)) ∧ a + b + d = c) ∧
    MeasurePreserving T volume volume ∧
    (∀ x : ℝ, 2 < |x| → |T x| < |x|) ∧
    (∀ x : ℝ, ∃ n : ℕ, T^[n] x ∈ Icc (-2 : ℝ) 2) ∧
    ∀ B : Set ℝ, MeasurableSet B → ∀ᵐ x, x ∈ B → ∀ n : ℕ, ∃ k > n, T^[k] x ∈ B := by
  refine ⟨fun c => ⟨y₁ c, y₂ c, y₃ c, in₁ c, in₂ c, in₃ c, ?_, factor c, sum_roots c⟩, preserves,
    fun x hx => ?_, comes, ?_⟩
  · ext y
    constructor
    · rintro ⟨h1, h2, h⟩
      exact (preimages h1 h2).1 h
    · have k1 : y₁ c < -1 := in₁ c
      have k2 := in₂ c
      have k3 : 1 < y₃ c := in₃ c
      rintro (rfl | rfl | rfl)
      · exact ⟨by linarith, k1.ne, val₁ c⟩
      · exact ⟨k2.2.ne, k2.1.ne', val₂ c⟩
      · exact ⟨k3.ne', by linarith, val₃ c⟩
  · have := (fall hx).2.2
    have : 0 < 2 / |x| := by positivity
    linarith
  · -- Step 4: the window `[-2,2]` has the length `4`.
    refine Criterion.criterion preserves ⟨Icc (-2) 2, measurableSet_Icc, ?_, .of_forall comes⟩
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top

end Arche.Lessons.Next.N14Return.TwoPoles

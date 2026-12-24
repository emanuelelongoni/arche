import Arche.Lessons.Amenable.KestenNorm
import Arche.Lessons.Geometric.Amenable

namespace Arche.Lessons.Amenable.Kesten

open KestenNorm MeasureTheory Filter Topology
open Geometric.FreeNotAmenable (Amen loss)
open scoped Classical InnerProductSpace ENNReal

noncomputable section

variable {G : Type*} [Group G] {S : Finset G}

/-! Step 2: amenable groups. -/

/-- The function with the value 1 on `F` and 0 elsewhere. -/
def ind (F : Finset G) : E G :=
  mk (fun g => if g ∈ F then 1 else 0)
    (summable_of_ne_finset_zero (s := F) fun g hg => by simp [hg])

omit [Group G] in
lemma norm_ind (F : Finset G) : ‖ind F‖ ^ 2 = F.card := by
  have := hasSum_sum_of_ne_finset_zero (L := .unconditional G) (f := fun g => ind F g ^ 2) (s := F)
    fun g hg => by simp [ind, hg]
  have e : ∑ g ∈ F, ind F g ^ 2 = F.card := by
    rw [Finset.sum_congr rfl fun g hg => show ind F g ^ 2 = 1 by simp [ind, hg]]; simp
  exact (sum_sq (ind F)).unique (e ▸ this)

lemma inner_ind (F : Finset G) (s : G) :
    ⟪shift s (ind F), ind F⟫_ℝ = F.card - loss F s := by
  have := hasSum_sum_of_ne_finset_zero (L := .unconditional G) (f := fun g => shift s (ind F) g * ind F g) (s := F)
    fun g hg => by simp [ind, hg]
  have e : ∑ g ∈ F, shift s (ind F) g * ind F g = F.card - loss F s := by
    rw [Finset.sum_congr rfl fun g hg => show shift s (ind F) g * ind F g =
      if s * g ∈ F then 1 else 0 by simp [ind, hg], ← Finset.sum_filter]
    have := Finset.card_filter_add_card_filter_not (s := F) (fun x => s * x ∈ F)
    unfold loss
    rw [← this]; simp
  exact (hasSum_prod _ _).unique (e ▸ this)

lemma inner_M (f h : E G) :
    ⟪M S f, h⟫_ℝ = 1 / (S.card : ℝ) * ∑ s ∈ S, ⟪shift s f, h⟫_ℝ := by
  rw [M_eq, real_inner_smul_left, sum_inner]

/-- Step 2. -/
lemma norm_of_amenable (hne : S.Nonempty) (am : Amen G) : ‖M S‖ = 1 := by
  apply le_antisymm (M_norm S)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨F, hF, h⟩ := am S ε hε
  have hc : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hd : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have low : (1 - ε) * F.card ≤ ⟪M S (ind F), ind F⟫_ℝ := by
    rw [inner_M, one_div_mul_eq_div, le_div_iff₀ hd]
    calc (1 - ε) * F.card * S.card = ∑ _s ∈ S, (1 - ε) * F.card := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun s hs => by rw [inner_ind]; linarith [h s hs]
  have up : ⟪M S (ind F), ind F⟫_ℝ ≤ ‖M S‖ * F.card := by
    calc _ ≤ ‖M S (ind F)‖ * ‖ind F‖ := real_inner_le_norm _ _
      _ ≤ (‖M S‖ * ‖ind F‖) * ‖ind F‖ := by gcongr; exact (M S).le_opNorm _
      _ = _ := by rw [mul_assoc, ← pow_two, norm_ind]
  have := le_of_mul_le_mul_right (low.trans up) hc
  linarith

/-! Step 3: an almost invariant function. -/

/-- The function `|f|`. -/
def absE (f : E G) : E G := mk (fun g => |f g|) (by simpa using (sum_sq f).summable)

omit [Group G] in
lemma norm_absE (f : E G) : ‖absE f‖ = ‖f‖ := by
  have h : HasSum (fun g => absE f g ^ 2) (‖f‖ ^ 2) := by simpa [absE] using sum_sq f
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((sum_sq _).unique h)

lemma absE_inner (f : E G) : |⟪M S f, f⟫_ℝ| ≤ ⟪M S (absE f), absE f⟫_ℝ := by
  rw [inner_M, inner_M, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (S.card : ℝ))]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  have a := hasSum_prod (shift s f) f
  have b := hasSum_prod (shift s (absE f)) (absE f)
  have e (g) : |shift s f g * f g| = shift s (absE f) g * absE f g := by simp [absE, abs_mul]
  exact abs_le.mpr ⟨by
    have := hasSum_le (fun g => (neg_abs_le (shift s f g * f g)).trans' (by rw [e])) b.neg a
    exact this, hasSum_le (fun g => (le_abs_self _).trans (e g).le) a b⟩

/-- For small `ε` there is a function `f ≥ 0` of norm 1 that hardly changes under the shifts. -/
lemma almost_fixed (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hne : S.Nonempty) (h1 : ‖M S‖ = 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ f : E G, (∀ g, 0 ≤ f g) ∧ ‖f‖ = 1 ∧
      ∑ s ∈ S, ‖shift s f - f‖ ^ 2 ≤ 2 * S.card * ε := by
  have hd : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have sup := (M S).norm_eq_iSup_rayleighQuotient fun f h => M_symm hS f h
  rw [h1] at sup
  obtain ⟨f, hf⟩ : ∃ f, 1 - ε < |(M S).rayleighQuotient f| := by
    by_contra! h
    have := ciSup_le h
    linarith
  by_cases hf0 : f = 0
  · -- the quotient of the zero function is 0, so `ε > 1`, and any function of norm 1 will do
    subst hf0
    rw [ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero] at hf
    have n1 : ‖ind ({1} : Finset G)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_ind]; simp
    refine ⟨ind {1}, fun g => by simp only [ind, mk_apply]; split <;> norm_num, n1, ?_⟩
    · calc _ ≤ ∑ _s ∈ S, (2 : ℝ) := Finset.sum_le_sum fun s _ => by
            rw [norm_sub_sq_real, norm_shift, n1, inner_ind]
            have : loss ({1} : Finset G) s ≤ 1 := by
              unfold loss; exact (Finset.card_filter_le _ _).trans (by simp)
            have : (loss ({1} : Finset G) s : ℝ) ≤ 1 := by exact_mod_cast this
            simp; linarith
        _ = 2 * S.card * 1 := by simp; ring
        _ ≤ _ := by gcongr; linarith
  have hN : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  let u : E G := (‖f‖⁻¹ : ℝ) • absE f
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_absE, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
  have hq : 1 - ε ≤ ⟪M S u, u⟫_ℝ := by
    have e : (M S).rayleighQuotient f = ⟪M S f, f⟫_ℝ / ‖f‖ ^ 2 := by
      simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf]
    rw [e, abs_div, abs_of_nonneg (sq_nonneg ‖f‖)] at hf
    refine hf.le.trans ?_
    simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]
    rw [div_eq_inv_mul, pow_two, mul_inv, mul_assoc]
    gcongr
    exact absE_inner f
  refine ⟨u, fun g => ?_, hu, ?_⟩
  · show 0 ≤ ‖f‖⁻¹ * |f g|
    positivity
  · have e : ∑ s ∈ S, ‖shift s u - u‖ ^ 2 = 2 * S.card * (1 - ⟪M S u, u⟫_ℝ) := by
      rw [inner_M]
      simp only [norm_sub_sq_real, norm_shift, hu, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      simp
      field_simp
      ring
    rw [e]
    gcongr
    linarith

/-- Step 3: an almost invariant function `h ≥ 0` with sum 1. -/
lemma almost_invariant (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hne : S.Nonempty) (h1 : ‖M S‖ = 1) {η : ℝ}
    (hη : 0 < η) : ∃ h : G → ℝ, (∀ g, 0 ≤ h g) ∧ HasSum h 1 ∧
      (∀ s, Summable fun g => |h (s * g) - h g|) ∧
      ∑ s ∈ S, ∑' g, |h (s * g) - h g| ≤ η := by
  have hd : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  obtain ⟨f, f0, f1, hf⟩ := almost_fixed hS hne h1
    (ε := (η / (2 * S.card)) ^ 2 / (2 * S.card)) (by positivity)
  have small (s) (hs : s ∈ S) : ‖shift s f - f‖ ≤ η / (2 * S.card) := by
    apply le_of_sq_le_sq _ (by positivity)
    have := Finset.single_le_sum (f := fun s => ‖shift s f - f‖ ^ 2) (fun _ _ => sq_nonneg _) hs
    refine (this.trans hf).trans (le_of_eq ?_)
    field_simp
  have pr (s) := hasSum_prod (absE (shift s f - f)) (shift s f + f)
  have e (s g) : absE (shift s f - f) g * (shift s f + f) g = |f (s * g) ^ 2 - f g ^ 2| := by
    show |f (s * g) - f g| * (f (s * g) + f g) = _
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (f0 (s * g)) (f0 g)), mul_comm]
  simp only [e] at pr
  refine ⟨fun g => f g ^ 2, fun g => sq_nonneg _, by simpa [f1] using sum_sq f,
    fun s => (pr s).summable, ?_⟩
  calc _ ≤ ∑ _s ∈ S, η / S.card := Finset.sum_le_sum fun s hs => by
        rw [(pr s).tsum_eq]
        refine (real_inner_le_norm _ _).trans ?_
        rw [norm_absE]
        have : ‖shift s f + f‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_shift, f1]; norm_num)
        calc _ ≤ η / (2 * S.card) * 2 := by gcongr; exact small s hs
          _ = _ := by field_simp
    _ = η := by simp; field_simp

/-! Step 4: an almost invariant set. -/

/-- The length of the set of the heights `t > 0` below `x` and not below `y`, or conversely. -/
lemma heights (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∫⁻ t in Set.Ioi (0 : ℝ), (if (t < x ↔ t < y) then 0 else 1 : ℝ≥0∞) =
      ENNReal.ofReal |x - y| := by
  have e : ∀ t ∈ Set.Ioi (0 : ℝ), (if (t < x ↔ t < y) then 0 else 1 : ℝ≥0∞) =
      (Set.Ico (min x y) (max x y)).indicator 1 t := by
    intro t _
    by_cases a : t < x <;> by_cases b : t < y <;> simp [a, b, Set.indicator]
  rw [setLIntegral_congr_fun measurableSet_Ioi e, setLIntegral_indicator measurableSet_Ico]
  simp only [Pi.one_apply, lintegral_const, one_mul, Measure.restrict_apply_univ]
  rw [← max_sub_min_eq_abs']
  apply le_antisymm
  · exact (measure_mono Set.inter_subset_left).trans (by rw [Real.volume_Ico])
  · rw [← Real.volume_Ioo]
    exact measure_mono fun t ht => ⟨⟨ht.1.le, ht.2⟩, (le_min hx hy).trans_lt ht.1⟩

lemma heights_measurable (x y : ℝ) :
    Measurable fun t : ℝ => (if (t < x ↔ t < y) then 0 else 1 : ℝ≥0∞) := by
  have : {t : ℝ | t < x ↔ t < y} = (symmDiff (Set.Iio x) (Set.Iio y))ᶜ := by
    ext t; simp
  exact Measurable.ite (this ▸ (measurableSet_Iio.symmDiff measurableSet_Iio).compl)
    measurable_const measurable_const

/-- Step 4: cut the function at a good height. -/
lemma level [Countable G] {η : ℝ} (hη : 0 < η) {h : G → ℝ} (h0 : ∀ g, 0 ≤ h g) (h1 : HasSum h 1)
    (hs : ∀ s, Summable fun g => |h (s * g) - h g|)
    (hsum : ∑ s ∈ S, ∑' g, |h (s * g) - h g| ≤ η / 2) :
    ∃ F : Finset G, F.Nonempty ∧ ∀ s ∈ S, (loss F s : ℝ) ≤ η * F.card := by
  by_contra! bad
  let χ : ℝ → ℝ → ℝ → ℝ≥0∞ := fun x y t => if (t < x ↔ t < y) then 0 else 1
  -- at each height the changes are large
  have point : ∀ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal η * ∑' g, χ (h g) 0 t ≤
      ∑ s ∈ S, ∑' g, χ (h (s * g)) (h g) t := by
    intro t ht
    have ht : 0 < t := ht
    have fin : {g | t < h g}.Finite := by
      have := h1.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds ht)
      refine (eventually_cofinite.mp this).subset fun g hg => ?_
      exact not_lt.mpr (le_of_lt hg)
    let F := fin.toFinset
    have mem (g) : g ∈ F ↔ t < h g := by simp [F]
    have size : ∑' g, χ (h g) 0 t = F.card := by
      have out : ∀ g ∉ F, χ (h g) 0 t = 0 := fun g hg => by
        rw [mem] at hg; simp [χ, hg, ht.le]
      have ins : ∀ g ∈ F, χ (h g) 0 t = 1 := fun g hg => by
        rw [mem] at hg; simp [χ, hg, ht.le]
      rw [tsum_eq_sum out, Finset.sum_congr rfl ins]
      simp
    obtain hF | hF := F.eq_empty_or_nonempty
    · rw [size, hF]; simp
    obtain ⟨s, hs, hl⟩ := bad F hF
    calc _ ≤ (loss F s : ℝ≥0∞) := by
          rw [size, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hη.le,
            ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hl.le
      _ = ∑ g ∈ F.filter fun x => s * x ∉ F, χ (h (s * g)) (h g) t := by
          have ins : ∀ g ∈ F.filter (fun x => s * x ∉ F), χ (h (s * g)) (h g) t = 1 := by
            intro g hg
            obtain ⟨a, b⟩ := Finset.mem_filter.mp hg
            rw [mem] at a b
            simp [χ, a, b]
          rw [Finset.sum_congr rfl ins]
          simp [loss]
      _ ≤ ∑' g, χ (h (s * g)) (h g) t := _root_.sum_le_tsum _
      _ ≤ _ := Finset.single_le_sum (f := fun s => ∑' g, χ (h (s * g)) (h g) t)
          (fun _ _ => zero_le) hs
  -- integrate over all heights
  have total := setLIntegral_mono' (μ := volume) measurableSet_Ioi point
  rw [lintegral_const_mul _ (Measurable.tsum fun g => heights_measurable _ _),
    lintegral_tsum fun g => (heights_measurable _ _).aemeasurable,
    lintegral_finsetSum _ fun s _ => Measurable.tsum fun g => heights_measurable _ _,
    Finset.sum_congr rfl fun s _ => lintegral_tsum fun g => (heights_measurable _ _).aemeasurable]
    at total
  simp only [heights _ _ (h0 _) le_rfl, heights _ _ (h0 _) (h0 _), sub_zero,
    abs_of_nonneg (h0 _)] at total
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 h1.summable, h1.tsum_eq,
    Finset.sum_congr rfl fun s _ => (ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _)
      (hs s)).symm, ← ENNReal.ofReal_sum_of_nonneg fun s _ => tsum_nonneg fun _ => abs_nonneg _,
    ← ENNReal.ofReal_mul hη.le, mul_one] at total
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    (total.trans (ENNReal.ofReal_le_ofReal hsum))
  linarith

/-- Step 4: a good set for `S` is good for the products of elements of `S`. -/
lemma products (F : Finset G) {η : ℝ} (h : ∀ s ∈ S, (loss F s : ℝ) ≤ η * F.card)
    (w : List G) (hw : ∀ x ∈ w, x ∈ S) : (loss F w.prod : ℝ) ≤ w.length * (η * F.card) := by
  induction w with
  | nil => simp [loss]
  | cons s w ih =>
    have a : (loss F (s * w.prod) : ℝ) ≤ loss F s + loss F w.prod := by
      exact_mod_cast Geometric.Amenable.subadd F s w.prod
    have b := h s (hw s (by simp))
    have c := ih fun x hx => hw x (by simp [hx])
    rw [List.prod_cons, List.length_cons]
    push_cast
    linarith

lemma amenable_of_norm (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hne : S.Nonempty)
    (gen : Subgroup.closure (S : Set G) = ⊤) (h1 : ‖M S‖ = 1) : Amen G := by
  have word (k : G) : ∃ w : List G, (∀ x ∈ w, x ∈ S) ∧ w.prod = k := by
    have hk : k ∈ Subgroup.closure (S : Set G) := gen ▸ Subgroup.mem_top k
    induction hk using Subgroup.closure_induction with
    | mem x hx => exact ⟨[x], by simpa using hx, by simp⟩
    | one => exact ⟨[], by simp, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨v ++ w, fun x hx => (List.mem_append.mp hx).elim (hv x) (hw x), by simp⟩
    | inv x _ hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      refine ⟨(v.map (·⁻¹)).reverse, fun x hx => ?_, (List.prod_inv_reverse v).symm⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
      exact hS y (hv y hy)
  choose w hw e using word
  have : Countable G := by
    have : Function.Surjective fun v : List S => (v.map Subtype.val).prod := fun k =>
      ⟨(w k).attach.map fun x => ⟨x.1, hw k _ x.2⟩, by simp [List.map_map, Function.comp_def, e]⟩
    exact this.countable
  intro K ε hε
  let m := K.sup (fun k => (w k).length) + 1
  have hm : (0 : ℝ) < m := by positivity
  obtain ⟨h, h0, hs, hd, hb⟩ := almost_invariant hS hne h1 (η := ε / m / 2) (by positivity)
  obtain ⟨F, hF, hl⟩ := level (by positivity) h0 hs hd hb
  refine ⟨F, hF, fun k hk => ?_⟩
  have := products F hl (w k) (hw k)
  rw [e] at this
  refine this.trans ?_
  have len : ((w k).length : ℝ) ≤ m := by
    exact_mod_cast (Finset.le_sup (f := fun k => (w k).length) hk).trans (Nat.le_succ _)
  calc _ ≤ (m : ℝ) * (ε / m * F.card) := by gcongr
    _ = _ := by field_simp

/-- grp.amenable.kesten.proof. `M` is the average of the shifts by a finite symmetric generating
set, `‖M‖` is the least number with `‖M f‖ ≤ ‖M‖ ‖f‖`, and `ret S n` is the probability that a
product of `n` independent random elements of `S` is 1. The set is not empty, so that `1/d` has a
meaning. -/
theorem kesten (S : Finset G) (hne : S.Nonempty) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (gen : Subgroup.closure (S : Set G) = ⊤) :
    ((∀ f g, M S f g = 1 / (S.card : ℝ) * ∑ s ∈ S, f (s * g)) ∧
      IsLeast {c | 0 ≤ c ∧ ∀ f, ‖M S f‖ ≤ c * ‖f‖} ‖M S‖ ∧
      ∀ n, ret S n = (Nat.card {v : Fin n → S // (List.ofFn fun i => (v i : G)).prod = 1} : ℝ) /
        (S.card : ℝ) ^ n) ∧
    (IsLUB {x | ∃ n : ℕ, 1 ≤ n ∧ x = ret S (2 * n) ^ (1 / (2 * n : ℝ))} ‖M S‖ ∧
      Tendsto (fun n : ℕ => ret S (2 * n) ^ (1 / (2 * n : ℝ))) atTop (𝓝 ‖M S‖) ∧ ‖M S‖ ≤ 1) ∧
    (Amen G ↔ ‖M S‖ = 1) :=
  ⟨⟨M_apply S, ⟨⟨norm_nonneg _, (M S).le_opNorm⟩, fun _ h =>
      ContinuousLinearMap.opNorm_le_bound _ h.1 h.2⟩, fun _ => rfl⟩,
    ⟨ret_sup hS, ret_tendsto hS, M_norm S⟩, norm_of_amenable hne, amenable_of_norm hS hne gen⟩

end

end Arche.Lessons.Amenable.Kesten

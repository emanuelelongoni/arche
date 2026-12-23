import Arche.Lessons.SobolevSpaces.HilbertTransformWeak

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace
noncomputable section
namespace Arche.Lessons.SobolevSpaces.HilbertTransform
open HilbertTransformDef HilbertTransformL2 HilbertTransformWeak

/-! ### Step 6: the extension to integrable functions -/

/-- The space of functions that are integrable and square integrable. -/
def Both (φ : ℝ → ℂ) : Prop := MemLp φ 1 volume ∧ MemLp φ 2 volume

lemma Both.add {φ ψ : ℝ → ℂ} (h : Both φ) (h' : Both ψ) : Both (φ + ψ) := ⟨h.1.add h'.1, h.2.add h'.2⟩
lemma Both.sub {φ ψ : ℝ → ℂ} (h : Both φ) (h' : Both ψ) : Both (φ - ψ) := ⟨h.1.sub h'.1, h.2.sub h'.2⟩

lemma weak_both {φ : ℝ → ℂ} (h : Both φ) {δ : ℝ} (hδ : 0 < δ) :
    volume {x | δ < ‖HT φ x‖} ≤ ENNReal.ofReal (13 / δ) * eLpNorm φ 1 volume := by
  rw [HT_eq h.2]; exact part_b h.1 h.2 hδ

/-- `u` is the value of the extension at the integrable function `f`: the weak bound holds for
all differences. -/
def IsExt (f u : ℝ → ℂ) : Prop := AEStronglyMeasurable u volume ∧
  ∀ φ, Both φ → ∀ δ : ℝ, 0 < δ →
    volume {x | δ < ‖HT φ x - u x‖} ≤ ENNReal.ofReal (13 / δ) * eLpNorm (φ - f) 1 volume

/-- Integrable functions are limits of functions in both spaces. -/
lemma approx {f : ℝ → ℂ} (hf : MemLp f 1 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ, Both φ ∧ eLpNorm (φ - f) 1 volume ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hc, hs, hg⟩ := hf.exist_eLpNorm_sub_le (by simp) le_rfl hε
  have t : IsTest g := ⟨hs, hc⟩
  exact ⟨g, ⟨t.memLp 1, t.memLp 2⟩, by rwa [eLpNorm_sub_comm]⟩

/-- The measure of a lower limit of sets is at most the lower limit of the measures. -/
lemma lower_limit (S : ℕ → Set ℝ) :
    volume {x | ∀ᶠ j in atTop, x ∈ S j} ≤ liminf (fun j => volume (S j)) atTop := by
  have e : {x | ∀ᶠ j in atTop, x ∈ S j} = ⋃ n, ⋂ j, ⋂ (_ : n ≤ j), S j := by
    ext x; simp [eventually_atTop]
  have m : Monotone fun n => ⋂ j, ⋂ (_ : n ≤ j), S j := fun n k h x hx => by
    simp only [mem_iInter] at hx ⊢
    exact fun j hj => hx j (h.trans hj)
  rw [e, m.measure_iUnion, liminf_eq_iSup_iInf_of_nat]
  exact iSup_mono fun n => le_iInf₂ fun j hj => measure_mono (iInter₂_subset j hj)

/-- Step 6: the transforms of a sequence that converges in `L^1` converge in measure. -/
lemma exists_ext {f : ℝ → ℂ} (hf : MemLp f 1 volume) : ∃ u, IsExt f u := by
  -- a sequence that converges fast
  let r : ℕ → ℝ := fun j => (1 / 2) ^ j
  have r0 (j) : 0 < r j := by positivity
  choose ψ hψ dψ using fun j => approx hf (show 0 < r j * r j by have := r0 j; positivity)
  have step (j) : volume {x | r j < ‖HT (ψ (j+1)) x - HT (ψ j) x‖} ≤ ENNReal.ofReal (26 * r j) := by
    have e : eLpNorm (ψ (j+1) - ψ j) 1 volume ≤ ENNReal.ofReal (2 * (r j * r j)) := by
      rw [show ψ (j+1) - ψ j = (ψ (j+1) - f) - (ψ j - f) by abel, two_mul,
        ENNReal.ofReal_add (by have := r0 j; positivity) (by have := r0 j; positivity)]
      refine (eLpNorm_sub_le le_rfl).trans (add_le_add ((dψ (j+1)).trans (ENNReal.ofReal_le_ofReal ?_)) (dψ j))
      have : r (j+1) ≤ r j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)
      have := r0 (j+1); gcongr
    calc _ ≤ volume {x | r j < ‖HT (ψ (j+1) - ψ j) x‖} := measure_mono_ae (by
          filter_upwards [HT_sub (hψ (j+1)).2 (hψ j).2] with x hx h
          rw [hx]; exact h)
      _ ≤ ENNReal.ofReal (13 / r j) * ENNReal.ofReal (2 * (r j * r j)) :=
          (weak_both ((hψ _).sub (hψ _)) (r0 j)).trans (by gcongr)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by have := r0 j; positivity)]
          congr 1; have := (r0 j).ne'; field_simp; norm_num
  -- almost everywhere the values form a Cauchy sequence
  have sum : ∑' j, volume {x | r j < ‖HT (ψ (j+1)) x - HT (ψ j) x‖} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum step)
    have s : Summable fun j => 26 * r j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 26
    exact s.tsum_ofReal_ne_top
  have conv : ∀ᵐ x, ∃ l, Tendsto (fun j => HT (ψ j) x) atTop (𝓝 l) := by
    filter_upwards [ae_eventually_notMem sum] with x hx
    refine cauchySeq_tendsto_of_complete ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp hx
    rw [← cauchySeq_shift N]
    refine cauchySeq_of_le_geometric (1/2) (r N) (by norm_num) fun n => ?_
    have := not_lt.mp (hN (n + N) (Nat.le_add_left _ _))
    rw [dist_comm, dist_eq_norm, show n + 1 + N = n + N + 1 by ring]
    exact this.trans_eq (by simp only [r]; rw [pow_add]; ring)
  obtain ⟨u, mu, lu⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun j => HT_meas (ψ j)) conv
  refine ⟨u, mu.aestronglyMeasurable, fun φ hφ δ hδ => ?_⟩
  -- a level set of the limit lies in the lower limit of the level sets
  have lim1 : Tendsto (fun j => eLpNorm (φ - ψ j) 1 volume) atTop (𝓝 (eLpNorm (φ - f) 1 volume)) := by
    have z : Tendsto (fun j => ENNReal.ofReal (r j * r j)) atTop (𝓝 0) := by
      have p : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp (p.mul p)
    have up := (tendsto_const_nhds (x := eLpNorm (φ - f) 1 volume)).add z
    have lo := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm (φ - f) 1 volume)) z (.inr (by simp))
    rw [add_zero] at up
    rw [tsub_zero] at lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo up (fun j => ?_) fun j => ?_
    · rw [tsub_le_iff_right, show φ - f = (φ - ψ j) + (ψ j - f) by abel]
      exact (eLpNorm_add_le le_rfl).trans (by gcongr; exact dψ j)
    · rw [show φ - ψ j = (φ - f) - (ψ j - f) by abel]
      exact (eLpNorm_sub_le le_rfl).trans (by gcongr; exact dψ j)
  have sets : volume {x | δ < ‖HT φ x - u x‖} ≤
      liminf (fun j => volume {x | δ < ‖HT φ x - HT (ψ j) x‖}) atTop := by
    refine le_trans (measure_mono_ae ?_) (lower_limit _)
    filter_upwards [lu] with x hx h
    have t := (tendsto_const_nhds (x := HT φ x)).sub hx
    exact t.norm.eventually (lt_mem_nhds h)
  have each (j) : volume {x | δ < ‖HT φ x - HT (ψ j) x‖} ≤
      ENNReal.ofReal (13 / δ) * eLpNorm (φ - ψ j) 1 volume := by
    refine le_trans (measure_mono_ae ?_) (weak_both (hφ.sub (hψ j)) hδ)
    filter_upwards [HT_sub hφ.2 (hψ j).2] with x hx h
    rw [hx]; exact h
  exact sets.trans ((liminf_le_liminf (.of_forall each)).trans_eq
    (ENNReal.Tendsto.const_mul lim1 (.inr ENNReal.ofReal_ne_top)).liminf_eq)

/-- Step 6: the extension is determined, it is additive, and it agrees with `H` on functions
in both spaces. -/
lemma ext_add {f g u v w : ℝ → ℂ} (hf : MemLp f 1 volume) (hg : MemLp g 1 volume)
    (hu : IsExt f u) (hv : IsExt g v) (hw : IsExt (f + g) w) : w =ᵐ[volume] u + v := by
  have key (δ : ℝ) (hδ : 0 < δ) : volume {x | 3 * δ < ‖w x - (u x + v x)‖} = 0 := by
    have bound (ε : ℝ) (hε : 0 < ε) : volume {x | 3 * δ < ‖w x - (u x + v x)‖} ≤
        ENNReal.ofReal (13 / δ) * ENNReal.ofReal (4 * ε) := by
      obtain ⟨φ, hφ, dφ⟩ := approx hf hε
      obtain ⟨ψ, hψ, dψ⟩ := approx hg hε
      have ds : eLpNorm (φ + ψ - (f + g)) 1 volume ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := by
        rw [show φ + ψ - (f + g) = (φ - f) + (ψ - g) by abel]
        exact (eLpNorm_add_le le_rfl).trans (add_le_add dφ dψ)
      calc _ ≤ volume ({x | δ < ‖HT (φ + ψ) x - w x‖} ∪ ({x | δ < ‖HT φ x - u x‖} ∪
            {x | δ < ‖HT ψ x - v x‖})) := measure_mono_ae (by
              filter_upwards [HT_add hφ.2 hψ.2] with x hx h
              by_contra hn
              have hn := not_or.mp hn
              have hn' := not_or.mp hn.2
              have i1 : ‖HT (φ + ψ) x - w x‖ ≤ δ := not_lt.mp hn.1
              have i2 : ‖HT φ x - u x‖ ≤ δ := not_lt.mp hn'.1
              have i3 : ‖HT ψ x - v x‖ ≤ δ := not_lt.mp hn'.2
              have h : 3 * δ < ‖w x - (u x + v x)‖ := h
              have e : w x - (u x + v x) =
                  (HT φ x - u x) + (HT ψ x - v x) - (HT (φ + ψ) x - w x) := by
                rw [hx, Pi.add_apply]; ring
              rw [e] at h
              linarith [norm_sub_le ((HT φ x - u x) + (HT ψ x - v x)) (HT (φ + ψ) x - w x),
                norm_add_le (HT φ x - u x) (HT ψ x - v x)])
        _ ≤ ENNReal.ofReal (13 / δ) * (ENNReal.ofReal ε + ENNReal.ofReal ε) +
            (ENNReal.ofReal (13 / δ) * ENNReal.ofReal ε + ENNReal.ofReal (13 / δ) * ENNReal.ofReal ε) := by
          refine (measure_union_le _ _).trans (add_le_add ?_ ((measure_union_le _ _).trans (add_le_add ?_ ?_)))
          · exact (hw.2 _ (hφ.add hψ) δ hδ).trans (by gcongr)
          · exact (hu.2 _ hφ δ hδ).trans (by gcongr)
          · exact (hv.2 _ hψ δ hδ).trans (by gcongr)
        _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat]; ring
    have lim : Tendsto (fun ε : ℝ => ENNReal.ofReal (13 / δ) * ENNReal.ofReal (4 * ε)) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous fun ε : ℝ => ENNReal.ofReal (13 / δ) * ENNReal.ofReal (4 * ε) :=
        (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
          (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id))
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    exact le_antisymm (ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)) zero_le
  have all : ∀ᵐ x, ∀ n : ℕ, ¬ 3 * (1 / ((n:ℝ) + 1)) < ‖w x - (u x + v x)‖ :=
    ae_all_iff.mpr fun n => measure_eq_zero_iff_ae_notMem.mp (key _ Nat.one_div_pos_of_nat)
  filter_upwards [all] with x hx
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3
  rw [mul_zero] at lim
  have := ge_of_tendsto' lim fun n => not_lt.mp (hx n)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

lemma ext_self {φ : ℝ → ℂ} (h : Both φ) : IsExt φ (HT φ) :=
  ⟨HT_meas φ, fun ψ hψ δ hδ => by
    refine le_trans (measure_mono_ae ?_) (weak_both (hψ.sub h) hδ)
    filter_upwards [HT_sub hψ.2 h.2] with x hx k
    rw [hx]; exact k⟩

lemma ext_unique {f u v : ℝ → ℂ} (hf : MemLp f 1 volume) (hu : IsExt f u) (hv : IsExt f v) :
    v =ᵐ[volume] u := by
  have z : Both 0 := ⟨.zero, .zero⟩
  have := ext_add hf z.1 hu (ext_self z) (by rwa [add_zero])
  have k := ext_add z.1 z.1 (ext_self z) (ext_self z) (by rw [add_zero]; exact ext_self z)
  filter_upwards [this, k] with x h1 h2
  rw [h1, Pi.add_apply]
  rw [Pi.add_apply] at h2
  have : HT 0 x = 0 := by simpa using h2
  rw [this, add_zero]

/-- The extension of `H` to `L^1`. -/
def H1 (f : ℝ → ℂ) : ℝ → ℂ :=
  open scoped Classical in if h : MemLp f 1 volume then (exists_ext h).choose else 0

lemma H1_ext {f : ℝ → ℂ} (h : MemLp f 1 volume) : IsExt f (H1 f) := by
  unfold H1; rw [dite_eq_left h]; exact (exists_ext h).choose_spec

/-- Step 6: `H` is defined on `L^1 + L^2`. -/
def T (f : ℝ → ℂ) : ℝ → ℂ :=
  open scoped Classical in if h : Marcinkiewicz.InSum volume 2 f then
    H1 h.choose + HT h.choose_spec.choose else 0

/-- The value on `L^1 + L^2` does not depend on the decomposition. -/
lemma T_eq {f g h : ℝ → ℂ} (hg : MemLp g 1 volume) (hh : MemLp h 2 volume) (e : f = g + h) :
    T f =ᵐ[volume] H1 g + HT h := by
  have s : Marcinkiewicz.InSum volume 2 f := ⟨g, h, hg, hh, e⟩
  have hT : T f = H1 s.choose + HT s.choose_spec.choose := dite_eq_left s
  obtain ⟨hg', hh', e'⟩ := s.choose_spec.choose_spec
  set g' := s.choose
  set h' := s.choose_spec.choose
  -- the difference lies in both spaces
  have d : g' - g = h - h' := by
    have : g + h = g' + h' := e.symm.trans e'
    rw [sub_eq_sub_iff_add_eq_add, ← this, add_comm]
  have b : Both (g' - g) := ⟨hg'.sub hg, by rw [d]; exact hh.sub hh'⟩
  have a1 := ext_add hg b.1 (H1_ext hg) (ext_self b) (by rw [add_sub_cancel]; exact H1_ext hg')
  have a2 := HT_sub hh hh'
  rw [hT]
  filter_upwards [a1, a2] with x h1 h2
  rw [Pi.add_apply, Pi.add_apply, h1, Pi.add_apply, d, h2, Pi.sub_apply]; ring

lemma T_two {f : ℝ → ℂ} (hf : MemLp f 2 volume) : T f =ᵐ[volume] HT f := by
  have z : Both 0 := ⟨.zero, .zero⟩
  have k := ext_add z.1 z.1 (H1_ext z.1) (H1_ext z.1) (by rw [add_zero]; exact H1_ext z.1)
  filter_upwards [T_eq (g := 0) .zero hf (zero_add f).symm, k] with x h1 h2
  have : H1 0 x = 0 := by simpa using h2
  rw [h1, Pi.add_apply, this, zero_add]

lemma T_one {f : ℝ → ℂ} (hf : MemLp f 1 volume) : IsExt f (T f) := by
  have z : Both 0 := ⟨.zero, .zero⟩
  have k := HT_add z.2 z.2
  rw [add_zero] at k
  have e : T f =ᵐ[volume] H1 f := by
    filter_upwards [T_eq hf .zero (add_zero f).symm, k] with x h1 h2
    have : HT 0 x = 0 := by simpa using h2
    rw [h1, Pi.add_apply, this, add_zero]
  refine ⟨(H1_ext hf).1.congr e.symm, fun φ hφ δ hδ => ?_⟩
  refine le_trans (measure_mono_ae ?_) ((H1_ext hf).2 φ hφ δ hδ)
  filter_upwards [e] with x hx h
  rw [← hx]; exact h

/-- Step 6: the extension satisfies the same weak bound. -/
lemma T_weak {f : ℝ → ℂ} (hf : MemLp f 1 volume) {t : ℝ} (ht : 0 < t) :
    volume {x | t < ‖T f x‖} ≤ ENNReal.ofReal (13 / t) * eLpNorm f 1 volume := by
  have z : Both 0 := ⟨.zero, .zero⟩
  have k := HT_add z.2 z.2
  rw [add_zero] at k
  have := (T_one hf).2 0 z t ht
  rw [zero_sub, eLpNorm_neg] at this
  refine le_trans (measure_mono_ae ?_) this
  filter_upwards [k] with x h2 h
  have : HT 0 x = 0 := by simpa using h2
  rw [this, zero_sub, norm_neg]; exact h

/-- Step 6: Marcinkiewicz's theorem for `1 < p < 2`, for functions that are square integrable. -/
lemma lower {p : ℝ} (hp : 1 < p) (hp' : p < 2) : ∃ C : ℝ≥0, ∀ f : ℝ → ℂ, MemLp f 2 volume →
    MemLp f (.ofReal p) volume → eLpNorm (HT f) (.ofReal p) volume ≤ C * eLpNorm f (.ofReal p) volume := by
  obtain ⟨fin, h⟩ := Marcinkiewicz.interpolation (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (T := T) (r := 2) (A := 13) (B := 1)
    (fun f hf => by
      obtain ⟨g, h, hg, hh, e⟩ := hf
      exact ((H1_ext hg).1.add (HT_meas h)).congr (T_eq hg hh e).symm)
    (fun f f' hf hf' => by
      obtain ⟨g, h, hg, hh, e⟩ := hf
      obtain ⟨g', h', hg', hh', e'⟩ := hf'
      have a := ext_add hg hg' (H1_ext hg) (H1_ext hg') (H1_ext (hg.add hg'))
      filter_upwards [T_eq hg hh e, T_eq hg' hh' e', a, HT_add hh hh',
        T_eq (f := f + f') (hg.add hg') (hh.add hh') (by rw [e, e']; abel)] with x h1 h2 h3 h4 h5
      have : T (f + f') x = T f x + T f' x := by
        rw [h5, h1, h2, Pi.add_apply, h3, h4]; simp only [Pi.add_apply]; ring
      rw [this]; exact norm_add_le _ _)
    (fun f hf t ht => by simpa using T_weak hf ht)
    (fun _ f hf t ht => by
      have := cheb (HT_meas f) ht
      rw [HT_norm hf] at this
      refine le_trans (measure_mono_ae ?_) (this.trans_eq (by simp))
      filter_upwards [T_two hf] with x hx h
      rw [← hx]; exact h)
    (fun h => absurd h (by simp)) hp
    (by rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (by simp)]; simpa using hp')
  refine ⟨(Marcinkiewicz.const 13 1 p 2).toNNReal, fun f h2 hf => ?_⟩
  rw [ENNReal.coe_toNNReal fin.ne, ← eLpNorm_congr_ae (T_two h2)]
  exact h f hf

/-! ### Step 6: duality for `p > 2` -/

/-- By (a) the operator is skew: `H` is an isometry with `H² = -1`. -/
lemma skew (u v : L2) : ⟪v, H u⟫_ℂ = - ⟪H v, u⟫_ℂ := by
  let I : L2 →ₗᵢ[ℂ] L2 := ⟨H.toLinearMap, H_norm⟩
  have := I.inner_map_map v (H u)
  rw [← this]
  change ⟪H v, H (H u)⟫_ℂ = _
  rw [H_sq, inner_neg_right]

/-- The equation `∫ Hf · h = -∫ f · conj (H (conj h))`, with conjugates. -/
lemma skew_int {f h : ℝ → ℂ} (hf : MemLp f 2 volume) (hh : MemLp h 2 volume) :
    ∫ x, HT f x * h x = - ∫ x, f x * conj (HT (fun x => conj (h x)) x) := by
  have hh' : MemLp (fun x => conj (h x)) 2 volume := hh.star
  have := skew (hf.toLp f) (hh'.toLp _)
  rw [L2.inner_def, L2.inner_def] at this
  rw [HT_eq hf, HT_eq hh']
  refine Eq.trans (integral_congr_ae ?_) (this.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hh'.coeFn_toLp] with x h1
    rw [h1, RCLike.inner_apply, starRingEnd_self_apply]
  · filter_upwards [hf.coeFn_toLp] with x h1
    rw [h1, RCLike.inner_apply]

/-- Step 6: the bound for `p > 2`, by duality with `p' < 2`. -/
lemma upper {p : ℝ} (hp : 2 < p) : ∃ C : ℝ≥0, ∀ f : ℝ → ℂ, MemLp f 2 volume →
    MemLp f (.ofReal p) volume → eLpNorm (HT f) (.ofReal p) volume ≤ C * eLpNorm f (.ofReal p) volume := by
  let q := p / (p - 1)
  have p1 : 0 < p - 1 := by linarith
  have q1 : 1 < q := by rw [lt_div_iff₀ p1]; linarith
  have q2 : q < 2 := by rw [div_lt_iff₀ p1]; linarith
  have conj' : ENNReal.HolderConjugate (.ofReal p) (.ofReal q) := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos (by linarith),
      ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_one]
    congr 1; simp only [q]; field_simp; ring
  obtain ⟨C, hC⟩ := lower q1 q2
  refine ⟨C, fun f h2 hf => ?_⟩
  set N := (eLpNorm f (.ofReal p) volume).toReal
  have eN : eLpNorm f (.ofReal p) volume = ENNReal.ofReal N :=
    (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm
  have := RieszThorin.test_image (q := .ofReal p) (q' := .ofReal q) (K := C * N) (HT_meas f)
    (by positivity) (fun E _ hE => by
      have : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE⟩
      exact ((HT_memLp h2).restrict E).integrable (by norm_num)) (fun h hh hh1 => by
      have mh := RieszThorin.fin_memLp hh
      have mc (r : ℝ≥0∞) : MemLp (fun x => conj (h x)) r volume := (mh r).star
      rw [skew_int h2 (mh 2), norm_neg, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm,
        ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← eN]
      have mm : AEStronglyMeasurable (fun x => conj (HT (fun x => conj (h x)) x)) volume :=
        (HT_meas _).star
      calc _ ≤ ∫⁻ x, ‖(f • fun x => conj (HT (fun x => conj (h x)) x)) x‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ ≤ eLpNorm (f • fun x => conj (HT (fun x => conj (h x)) x)) 1 volume := lintegral_eNorm_le_eLpNorm_one
        _ ≤ eLpNorm f (.ofReal p) volume *
            eLpNorm (fun x => conj (HT (fun x => conj (h x)) x)) (.ofReal q) volume :=
          eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable mm
        _ = eLpNorm f (.ofReal p) volume * eLpNorm (HT (fun x => conj (h x))) (.ofReal q) volume := by
          congr 1
          exact eLpNorm_congr_norm_ae mm (HT_meas _) (.of_forall fun x => RCLike.norm_conj _)
        _ ≤ eLpNorm f (.ofReal p) volume * (C * 1) := by
          gcongr
          refine (hC _ (mc 2) (mc _)).trans ?_
          gcongr
          exact (eLpNorm_congr_norm_ae (mc (.ofReal q)).aestronglyMeasurable (mh (.ofReal q)).aestronglyMeasurable
            (.of_forall fun x => RCLike.norm_conj _)).trans_le hh1
        _ = _ := by rw [mul_one, mul_comm])
  rw [eN]
  exact this.trans_eq (by rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal])

/-- Part (c). -/
theorem part_c {p : ℝ} (hp : 1 < p) : ∃ C : ℝ≥0, ∀ f : ℝ → ℂ, IsTest f →
    eLpNorm (hilbert f) (.ofReal p) volume ≤ C * eLpNorm f (.ofReal p) volume := by
  have red (C : ℝ≥0) (h : ∀ f : ℝ → ℂ, MemLp f 2 volume → MemLp f (.ofReal p) volume →
      eLpNorm (HT f) (.ofReal p) volume ≤ C * eLpNorm f (.ofReal p) volume) (f : ℝ → ℂ) (hf : IsTest f) :
      eLpNorm (hilbert f) (.ofReal p) volume ≤ C * eLpNorm f (.ofReal p) volume := by
    rw [← eLpNorm_congr_ae (HT_test hf)]
    exact h f (hf.memLp 2) (hf.memLp _)
  rcases lt_trichotomy p 2 with h | rfl | h
  · obtain ⟨C, hC⟩ := lower hp h; exact ⟨C, red C hC⟩
  · exact ⟨1, red 1 fun f h2 _ => by simpa using (HT_norm h2).le⟩
  · obtain ⟨C, hC⟩ := upper h; exact ⟨C, red C hC⟩

/-- ana.sobolev.hilbert-transform.proof. All three parts, for complex test functions: the
operator `T` is the extension of the Hilbert transform to `L^2`. -/
theorem hilbert_transform :
    (∀ f, IsTest f → ∀ x, ∃ l, Tendsto (cutIntegral f x) (𝓝[>] 0) (𝓝 l) ∧ hilbert f x = 1 / π * l) ∧
    ∃ T : L2 →L[ℂ] L2,
      -- (a)
      (∀ (f : ℝ → ℂ) (hf : IsTest f), T ((hf.memLp 2).toLp f) =ᵐ[volume] hilbert f ∧
        ∃ h : MemLp (hilbert f) 2 volume,
        (𝓕 (h.toLp (hilbert f)) : L2) =ᵐ[volume] fun ξ => -Complex.I * (Real.sign ξ : ℂ) * 𝓕 f ξ) ∧
      (∀ S : L2 →L[ℂ] L2, (∀ (f : ℝ → ℂ) (hf : IsTest f),
        S ((hf.memLp 2).toLp f) =ᵐ[volume] hilbert f) → S = T) ∧
      (∀ u, ‖T u‖ = ‖u‖) ∧ (∀ u, T (T u) = -u) ∧
      -- (b)
      (∀ (f : ℝ → ℂ) (_ : MemLp f 1 volume) (h2 : MemLp f 2 volume) (t : ℝ), 0 < t →
        volume {x | t < ‖T (h2.toLp f) x‖} ≤ ENNReal.ofReal (13 / t) * eLpNorm f 1 volume) ∧
      -- (c)
      ∀ p : ℝ, 1 < p → ∃ C : ℝ≥0, ∀ f : ℝ → ℂ, IsTest f →
        eLpNorm (hilbert f) (.ofReal p) volume ≤ C * eLpNorm f (.ofReal p) volume := by
  refine ⟨fun f hf x => ⟨_, hilbert_limit hf x, rfl⟩, H, fun f hf => ⟨H_test hf, part_a.1 f hf⟩,
    H_unique, H_norm, H_sq, fun f h1 h2 t ht => part_b h1 h2 ht, fun p hp => part_c hp⟩

end Arche.Lessons.SobolevSpaces.HilbertTransform

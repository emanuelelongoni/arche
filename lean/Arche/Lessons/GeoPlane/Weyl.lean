import Arche.Lessons.GeoPlane.Squares
import Arche.Lessons.GeoPlane.Waves

/-! Weyl's law for a bounded plane open set. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Weyl
open MeasureTheory Filter Set Shared Tones Real
open scoped Topology ENNReal RealInnerProductSpace

/-- `N(t)`, the number of tones up to `t`. -/
def N (l : ℕ → ℝ) (t : ℝ) : ℝ := ({k | l k ≤ t}.ncard : ℝ)

section
variable {l : ℕ → ℝ} (fin : ∀ t, {k | l k ≤ t}.Finite) (pos : ∀ k, 0 < l k)
include fin

lemma fin_lt (t : ℝ) : {k | l k < t}.Finite := 
  (fin t).subset fun k (h : l k < t) => (h.le : l k ≤ t)

/-- `R(t) = ∑_{l_k < t} (t - l_k)`. -/
def R (t : ℝ) : ℝ := ∑ k ∈ (fin_lt fin t).toFinset, (t - l k)

/-- `ε N(λ) ≤ R(λ + ε) - R(λ)`, as `N` does not decrease. -/
lemma R_step {t ε : ℝ} (hε : 0 < ε) : ε * N l t ≤ R fin (t+ε) - R fin t := by
  have h1 : R fin t = ∑ k ∈ (fin t).toFinset, (t - l k) := by
    refine Finset.sum_subset (fun k hk => ?_) fun k hk nk => ?_
    · simp only [Finite.mem_toFinset, mem_ofPred_eq] at *; exact hk.le
    · simp only [Finite.mem_toFinset, mem_ofPred_eq, not_lt] at *; linarith
  have h2 : ∑ k ∈ (fin t).toFinset, (t + ε - l k) ≤ R fin (t+ε) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k hk _ => ?_
    · simp only [Finite.mem_toFinset, mem_ofPred_eq] at *; linarith
    · simp only [Finite.mem_toFinset, mem_ofPred_eq] at *; linarith
  have h3 : ∑ k ∈ (fin t).toFinset, (t + ε - l k) = ∑ k ∈ (fin t).toFinset, (t - l k) + ε * N l t := by
    rw [N, ncard_eq_toFinset_card _ (fin t), mul_comm, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  linarith

include pos
/-- `R(λ) = ∫₀^λ N(t) dt`. -/
lemma R_int (t : ℝ) : IntegrableOn (N l) (Ioo 0 t) ∧ R fin t = ∫ s in Ioo 0 t, N l s := by
  have e : ∀ s ∈ Ioo 0 t, N l s = ∑ k ∈ (fin_lt fin t).toFinset, (Ico (l k) t).indicator (fun _ => (1:ℝ)) s := by
    intro s hs
    rw [N, ncard_eq_toFinset_card _ (fin s)]
    simp only [indicator_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext k
    simp only [Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_filter, mem_Ico]
    exact ⟨fun h => ⟨h.trans_lt hs.2, h, hs.2⟩, fun h => h.2.1⟩
  have i : ∀ k ∈ (fin_lt fin t).toFinset,
      IntegrableOn ((Ico (l k) t).indicator fun _ => (1:ℝ)) (Ioo 0 t) := fun k _ =>
    (integrable_const _).indicator measurableSet_Ico
  refine ⟨(integrable_finsetSum _ i).congr ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [e s hs]
  · rw [setIntegral_congr_fun measurableSet_Ioo e, integral_finsetSum _ i]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : l k < t := by simpa using hk
    have sub : Ico (l k) t ⊆ Ioo 0 t := fun s hs => ⟨(pos k).trans_le hs.1, hs.2⟩
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr sub]
    simp [hk.le]

/-- A lower bound for `N` gives one for `R`. -/
lemma R_lower {c : ℝ} {s : ℝ} (hs : 0 ≤ s) (h : ∀ t, s ≤ t → c * t ≤ N l t)
    {t : ℝ} (ht : s ≤ t) :
    c * (t^2 - s^2) / 2 ≤ R fin t := by
  obtain ⟨i, e⟩ := R_int fin pos t
  rw [e]
  have sub : Ioo s t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hs
  have a : ∫ x in Ioo s t, c * x = c * (t^2 - s^2) / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_const_mul, integral_id]; ring
  rw [← a]
  refine (setIntegral_mono_on ?_ (i.mono_set sub) measurableSet_Ioo fun x hx => h x hx.1.le).trans
    (setIntegral_mono_set i (Eventually.of_forall fun x => Nat.cast_nonneg _) sub.eventuallySubset)
  exact ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- Step 3. From the two bounds to the limit. -/
theorem limit {a : ℝ} (ha : 0 < a) (lo : ∀ c < a, ∀ᶠ t in atTop, c * t ≤ N l t)
    (up : ∀ t, 0 < t → R fin t ≤ a/2 * t^2) : Tendsto (fun t => N l t / t) atTop (𝓝 a) := by
  have lower : ∀ c < a, ∀ᶠ t in atTop, c < N l t / t := fun c hc => by
    filter_upwards [lo ((c+a)/2) (by linarith), eventually_gt_atTop 0] with t h t0
    rw [lt_div_iff₀ t0]; nlinarith
  -- the quotient `R(t)/t²` tends to `a/2`
  have Rlim : Tendsto (fun t => R fin t / t^2) atTop (𝓝 (a/2)) := by
    rw [tendsto_order]
    constructor
    · intro c hc
      let d := max 0 (c + a/2)
      have da : d < a := max_lt ha (by linarith)
      have dc : c < d/2 := by
        have : c + a/2 ≤ d := le_max_right _ _
        linarith
      obtain ⟨s, hs⟩ := ((lo d da).and (eventually_ge_atTop 0)).exists_forall_of_atTop
      have s0 : 0 ≤ s := (hs s le_rfl).2
      have z : Tendsto (fun t : ℝ => d/2 - d*s^2/2/t^2) atTop (𝓝 (d/2)) := by
        simpa using tendsto_const_nhds (x := d/2) |>.sub
          ((tendsto_const_nhds (x := d*s^2/2)).div_atTop (tendsto_pow_atTop (two_ne_zero)))
      filter_upwards [z.eventually_const_lt dc, eventually_ge_atTop s, eventually_gt_atTop 0] with t h1 h2 h3
      refine h1.trans_le ?_
      rw [le_div_iff₀ (by positivity)]
      have := R_lower fin pos s0 (fun t ht => (hs t ht).1) h2
      refine le_trans (le_of_eq ?_) this
      field_simp
    · intro c hc
      filter_upwards [eventually_gt_atTop 0] with t ht
      refine lt_of_le_of_lt ?_ hc
      rw [div_le_iff₀ (by positivity)]; exact up t ht
  have upper : ∀ c > a, ∀ᶠ t in atTop, N l t / t < c := fun c hc => by
    let ε := (c-a)/a
    have ε0 : 0 < ε := div_pos (by linarith) ha
    have sc : Tendsto (fun t : ℝ => (1+ε)*t) atTop atTop := tendsto_id.const_mul_atTop (by linarith)
    have L : Tendsto (fun t => ((1+ε)^2 * (R fin ((1+ε)*t) / ((1+ε)*t)^2) - R fin t / t^2)/ε) atTop
        (𝓝 (((1+ε)^2*(a/2) - a/2)/ε)) :=
      (((Rlim.comp sc).const_mul _).sub Rlim).div_const ε
    have v : ((1+ε)^2*(a/2) - a/2)/ε = a*(2+ε)/2 := by field_simp; ring
    have w : a*(2+ε)/2 < c := by
      have : a*ε = c - a := by simp only [ε]; field_simp
      nlinarith
    rw [v] at L
    filter_upwards [L.eventually_lt_const w, eventually_gt_atTop 0] with t h t0
    refine lt_of_le_of_lt ?_ h
    have := R_step fin (t := t) (ε := ε*t) (by positivity)
    rw [show t + ε*t = (1+ε)*t by ring] at this
    have q : (1+ε)^2 * (R fin ((1+ε)*t) / ((1+ε)*t)^2) = R fin ((1+ε)*t) / t^2 := by
      have : (1+ε) ≠ 0 := by positivity
      field_simp
    rw [q, le_div_iff₀ ε0, ← sub_div, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    field_simp
  exact tendsto_order.mpr ⟨lower, upper⟩
end

/-- **geo.drums.weyl.proof**. Let `Ω` be open, bounded and not empty, with the tones `l`. (a) The
inequality of Berezin, Li and Yau. (b) Weyl's law. -/
theorem weyl {Ω : Set E} (b : Bornology.IsBounded Ω) (o : IsOpen Ω) (ne : Ω.Nonempty)
    {e : HilbertBasis ℕ ℝ (L2 Ω)} {g : ℕ → G2 Ω} {l : ℕ → ℝ} (T : IsTones Ω e g l) :
    (∀ t, 0 < t → ∃ fin : {k | l k < t}.Finite,
      ∑ k ∈ fin.toFinset, (t - l k) ≤ volume.real Ω / (8*π) * t^2) ∧
    Tendsto (fun t => ({k | l k ≤ t}.ncard : ℝ) / t) atTop (𝓝 (volume.real Ω / (4*π))) := by
  have A : 0 < volume.real Ω := ENNReal.toReal_pos (o.measure_pos volume ne).ne' b.measure_lt_top.ne
  refine ⟨fun t ht => ⟨fin_lt (finite_le T) t, Waves.berezin b T ht _⟩, ?_⟩
  refine limit (finite_le T) T.pos (by positivity) (fun c hc => Squares.lower b o T hc) fun t ht => ?_
  refine (Waves.berezin b T ht _).trans (le_of_eq ?_)
  ring

/-- So two domains with the same tones have the same area. -/
theorem same_area {Ω Ω' : Set E} (b : Bornology.IsBounded Ω) (o : IsOpen Ω) (ne : Ω.Nonempty)
    (b' : Bornology.IsBounded Ω') (o' : IsOpen Ω') (ne' : Ω'.Nonempty)
    {e : HilbertBasis ℕ ℝ (L2 Ω)} {g : ℕ → G2 Ω} {e' : HilbertBasis ℕ ℝ (L2 Ω')} {g' : ℕ → G2 Ω'}
    {l : ℕ → ℝ} (T : IsTones Ω e g l) (T' : IsTones Ω' e' g' l) : volume.real Ω = volume.real Ω' := by
  have h := tendsto_nhds_unique (weyl b o ne T).2 (weyl b' o' ne' T').2
  have := pi_pos
  field_simp at h
  exact h

end Arche.Lessons.GeoPlane.Weyl

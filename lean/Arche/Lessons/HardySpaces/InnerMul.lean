import Arche.Lessons.HardySpaces.Outer
import Arche.Lessons.HardySpaces.HTwo
import Mathlib.MeasureTheory.Function.L2Space

/-! # Boundary functions in `L²`, and multiplication by an inner function

`HTwo.L` is the Hilbert space `H²` as a space of coefficient sequences, and `HTwo.fn x` is the
function that belongs to `x`. -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.InnerMul
noncomputable section
open Boundary Blaschke BlaschkeProduct HTwo Approach

variable {θ f : ℂ → ℂ} {x y : L}

/-- The boundary function of an element of `H²`. -/
def bs (x : L) : Circle → ℂ := (exists_bdry two_ne_zero (memH_fn x)).choose

lemma bs_bdry (x : L) : IsBdry (fn x) (bs x) := (exists_bdry two_ne_zero (memH_fn x)).choose_spec

lemma bs_mem (x : L) : MemLp (bs x) 2 m :=
  (((Boundary.boundary 2 two_ne_zero).1 _ (memH_fn x)).2 _ (bs_bdry x)).1.1

lemma bs_norm (x : L) : eLpNorm (bs x) 2 m = ‖x‖ₑ :=
  (((Boundary.boundary 2 two_ne_zero).1 _ (memH_fn x)).2 _ (bs_bdry x)).1.2.1.trans (hnorm_fn x)

lemma bs_congr {g : Circle → ℂ} (h : ∀ z ∈ D, fn x z = f z) (b : IsBdry f g) : bs x =ᵐ[m] g := by
  refine bdry_unique (bs_bdry x) (b.mono fun ζ h1 => h1.congr' (near.mono fun r hr => ?_))
  exact (h _ (rcirc hr ζ)).symm

/-- `f ↦ f^*` is an isometry of `H²` into `L²`. -/
def J : L →ₗᵢ[ℂ] Lp ℂ 2 m where
  toFun x := (bs_mem x).toLp (bs x)
  map_add' x y := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (bs_congr (f := fun z => fn x z + fn y z) (fun z hz => fn_add x y hz) ?_)
    filter_upwards [bs_bdry x, bs_bdry y] with ζ h1 h2
    exact h1.add h2
  map_smul' c x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (bs_congr (f := fun z => c * fn x z) (fun z hz => fn_smul c x hz) ?_)
    filter_upwards [bs_bdry x] with ζ h1
    exact h1.const_mul c
  norm_map' x := by
    change ‖(bs_mem x).toLp (bs x)‖ = ‖x‖
    rw [Lp.norm_toLp, bs_norm, toReal_eNorm]

/-- `⟨f, g⟩ = ∫ f^* conj(g^*) dm`. (Mathlib's inner product is linear in the second argument.) -/
lemma inner_bs (x y : L) : inner ℂ x y = ∫ ζ, bs y ζ * conj (bs x ζ) ∂m := by
  rw [← J.inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(bs_mem x).coeFn_toLp, (bs_mem y).coeFn_toLp] with ζ h1 h2
  change inner ℂ (((bs_mem x).toLp (bs x)) ζ) (((bs_mem y).toLp (bs y)) ζ) = _
  rw [h1, h2, RCLike.inner_apply]

lemma eq_zero_of_bs (h : ∀ᵐ ζ ∂m, bs x ζ = 0) : x = 0 := by
  have := bs_norm x
  rw [eLpNorm_congr_ae (show bs x =ᵐ[m] fun _ => 0 from h)] at this
  simpa using this.symm

/-! ### Inner functions -/

lemma const_of_max (hf : DifferentiableOn ℂ f D) (h1 : ∀ z ∈ D, ‖f z‖ ≤ 1) {w : ℂ} (hw : w ∈ D)
    (h2 : 1 ≤ ‖f w‖) : ‖f w‖ = 1 ∧ ∀ z ∈ D, f z = f w := by
  have e := le_antisymm (h1 w hw) h2
  exact ⟨e, Complex.eqOn_of_isPreconnected_of_isMaxOn_norm Zeros.connD openD hf hw fun z hz => by
    simpa [e] using h1 z hz⟩

/-- A function in `H²` with `|f^*| = 1` a.e. is inner, and `|f| ≤ 1`. -/
lemma inner_of (hf : MemH 2 f) {g : Circle → ℂ} (b : IsBdry f g) (h : ∀ᵐ ζ ∂m, ‖g ζ‖ = 1) :
    Inner f ∧ ∀ z ∈ D, ‖f z‖ ≤ 1 := by
  have B := ((Boundary.boundary 2 two_ne_zero).1 _ hf).2 _ b
  have e := (B.2.2 one_le_two).1
  have mt : AEStronglyMeasurable g m := B.1.1.aestronglyMeasurable
  have n1 : eLpNorm g ∞ m ≤ 1 := by
    rw [eLpNorm_exponent_top mt]
    refine essSup_le_of_ae_le _ (h.mono fun ζ h => ?_)
    change ‖g ζ‖ₑ ≤ 1
    rw [← ofReal_norm, h, ENNReal.ofReal_one]
  have ne : hnorm ∞ f ≤ 1 := by
    refine iSup₂_le fun r hr => ?_
    rw [show dil f r = dil (PI g) r from funext fun ζ => e _ (rcirc hr ζ)]
    exact (contraction le_top (mlp (n1.trans_lt ENNReal.one_lt_top)) hr).trans n1
  refine ⟨⟨⟨hf.1, ne.trans_lt ENNReal.one_lt_top⟩, ?_⟩, fun z hz => ?_⟩
  · filter_upwards [b, h] with ζ h1 h2 using ⟨g ζ, h2, h1⟩
  · rw [hnorm_top hf.1.continuousOn] at ne
    have := (le_iSup₂ (f := fun z (_ : z ∈ D) => ‖f z‖ₑ) z hz).trans ne
    rw [← ofReal_norm] at this
    exact ENNReal.ofReal_le_one.mp this

lemma inner_bdry (h : Inner θ) : ∃ t, IsBdry θ t ∧ ∀ᵐ ζ ∂m, ‖t ζ‖ = 1 := by
  obtain ⟨t, b⟩ := bdry_of_ae (h.2.mono fun ζ ⟨w, _, hw⟩ => ⟨w, hw⟩)
  refine ⟨t, b, ?_⟩
  filter_upwards [h.2, b] with ζ ⟨w, h1, h2⟩ h3
  rw [tendsto_nhds_unique h3 h2, h1]

lemma inner_le (h : Inner θ) : ∀ z ∈ D, ‖θ z‖ ≤ 1 := by
  obtain ⟨t, b, n⟩ := inner_bdry h
  exact (inner_of (memH_mono le_top h.1) b n).2

/-- Division by the outer function with the same absolute values on the circle. -/
lemma divide_outer {p : ℝ≥0∞} (hp : p ≠ 0) (hf : MemH p f) (nz : ∃ z ∈ D, f z ≠ 0)
    {fs : Circle → ℂ} (bf : IsBdry f fs) :
    ∃ θ F, Inner θ ∧ OuterFor (fun ζ => Real.log ‖fs ζ‖) F ∧ MemH p F ∧ (∀ z ∈ D, F z ≠ 0) ∧
      (∃ Fs, IsBdry F Fs ∧ ∀ᵐ ζ ∂m, ‖Fs ζ‖ = ‖fs ζ‖) ∧ ∀ z ∈ D, f z = θ z * F z := by
  obtain ⟨ne, ik, le⟩ := Outer.part_a hp hf nz bf
  have mfs := (((Boundary.boundary p hp).1 _ hf).2 _ bf).1.1
  let k := fun ζ => Real.log ‖fs ζ‖
  let F := HardySpaces.outer 1 k
  have oF : OuterFor k F := ⟨ik, 1, norm_one, fun _ _ => rfl⟩
  have nF : ∀ z ∈ D, ‖F z‖ = Real.exp (PI k z) := fun z hz => by
    rw [Outer.norm_outer ik hz, norm_one, one_mul]
  have HF : MemH p F := by
    refine ((Outer.outer.2.1 k F oF).2 p hp).mpr (mfs.norm.ae_eq ?_)
    filter_upwards [ne] with ζ h
    exact (Real.exp_log (norm_pos_iff.mpr h)).symm
  have Fne : ∀ z ∈ D, F z ≠ 0 := fun z hz =>
    norm_ne_zero_iff.mp (by rw [nF z hz]; exact (Real.exp_pos _).ne')
  obtain ⟨Fs, bF, eF⟩ := (Outer.outer.2.1 k F oF).1
  have e : ∀ᵐ ζ ∂m, ‖Fs ζ‖ = ‖fs ζ‖ := by
    filter_upwards [eF, ne] with ζ h3 h4
    rw [h3]; exact Real.exp_log (norm_pos_iff.mpr h4)
  refine ⟨fun z => f z / F z, F, ?_, oF, HF, Fne, ⟨Fs, bF, e⟩,
    fun z hz => (div_mul_cancel₀ _ (Fne z hz)).symm⟩
  refine ⟨memH_bdd (hf.1.div HF.1 Fne) (c := 1) (fun z hz => ?_) ∞, ?_⟩
  · change ‖f z / F z‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.mpr (Fne z hz)), nF z hz]; exact le z hz
  · filter_upwards [bf, bF, e, ne] with ζ h1 h2 h3 h4
    have : Fs ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [h3]; exact norm_ne_zero_iff.mpr h4)
    exact ⟨fs ζ / Fs ζ, by rw [norm_div, h3, div_self (norm_ne_zero_iff.mpr h4)], h1.div h2 this⟩

lemma mul_mem (h : Inner θ) (hf : MemH 2 f) : MemH 2 fun z => θ z * f z := by
  refine ⟨h.1.1.mul hf.1, (iSup₂_mono fun r hr => ?_).trans_lt hf.2⟩
  have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := dil f r) (c := 1)
    (f := dil (fun z => θ z * f z) r) (μ := m)
    (cont_dil (h.1.1.mul hf.1).continuousOn hr).aestronglyMeasurable (ae_of_all _ fun ζ => ?_) 2
  · simpa using this
  · simp only [dil]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (inner_le h _ (rcirc hr ζ)) (norm_nonneg _)

/-- Multiplication by an inner function, an isometry of `H²`: see `fn_mul`. -/
def mul (θ : ℂ → ℂ) (h : Inner θ) : L →ₗᵢ[ℂ] L where
  toFun x := toL _ (mul_mem h (memH_fn x))
  map_add' x y := ext_fn fun z hz => by
    rw [fn_add _ _ hz, fn_toL _ hz, fn_toL _ hz, fn_toL _ hz, fn_add _ _ hz, mul_add]
  map_smul' c x := ext_fn fun z hz => by
    rw [RingHom.id_apply, fn_smul _ _ hz, fn_toL _ hz, fn_toL _ hz, fn_smul _ _ hz]; ring
  norm_map' x := by
    obtain ⟨t, b, n⟩ := inner_bdry h
    have M := mul_mem h (memH_fn x)
    have e : ‖toL _ M‖ₑ = ‖x‖ₑ := by
      rw [← bs_norm (toL _ M), ← bs_norm x]
      have : bs (toL _ M) =ᵐ[m] fun ζ => t ζ * bs x ζ := by
        refine bs_congr (fun z hz => fn_toL M hz) ?_
        filter_upwards [b, bs_bdry x] with ζ h1 h2 using h1.mul h2
      refine eLpNorm_congr_norm_ae (bs_mem _).aestronglyMeasurable (bs_mem x).aestronglyMeasurable ?_
      filter_upwards [this, n] with ζ h1 h2
      rw [h1, norm_mul, h2, one_mul]
    change ‖toL _ M‖ = ‖x‖
    rw [← toReal_eNorm, e, toReal_eNorm]

lemma fn_mul (h : Inner θ) (x : L) {z : ℂ} (hz : z ∈ D) : fn (mul θ h x) z = θ z * fn x z :=
  fn_toL (mul_mem h (memH_fn x)) hz

lemma bs_mul (h : Inner θ) (x : L) {t : Circle → ℂ} (b : IsBdry θ t) :
    bs (mul θ h x) =ᵐ[m] fun ζ => t ζ * bs x ζ := by
  refine bs_congr (fun z hz => fn_mul h x hz) ?_
  filter_upwards [b, bs_bdry x] with ζ h1 h2 using h1.mul h2

lemma closed_range (h : Inner θ) : IsClosed (LinearMap.range (mul θ h).toLinearMap : Set L) := by
  have := (mul θ h).isometry.isClosedEmbedding.isClosed_range
  have e : (LinearMap.range (mul θ h).toLinearMap : Set L) = range (mul θ h) := by ext; simp
  rw [e]; exact this

/-! ### The shift -/

lemma rad_id (n : ℕ) (ζ : Circle) : Rad (fun z => z ^ n) ζ ((ζ : ℂ) ^ n) := by
  have : Continuous fun r : ℝ => ((r : ℂ) * ζ) ^ n := by fun_prop
  simpa [Rad, dil] using (this.tendsto 1).mono_left nhdsWithin_le_nhds

lemma inner_id : Inner fun z => z := by
  refine ⟨memH_bdd differentiableOn_id (c := 1) (fun z hz => (mem_D.mp hz).le) ∞, ae_of_all _ fun ζ => ?_⟩
  exact ⟨ζ, by simp, by simpa using rad_id 1 ζ⟩

lemma inner_one : Inner fun _ => 1 :=
  ⟨memH_bdd (by fun_prop) (c := 1) (fun z _ => by simp) ∞, ae_of_all _ fun _ =>
    ⟨1, by simp, tendsto_const_nhds⟩⟩

/-- The shift `f ↦ z f`. -/
def S : L →ₗᵢ[ℂ] L := mul (fun z => z) inner_id

lemma fn_S (x : L) {z : ℂ} (hz : z ∈ D) : fn (S x) z = z * fn x z := fn_mul inner_id x hz

/-- The powers of the shift. -/
def Sn (n : ℕ) (x : L) : L := S^[n] x

lemma Sn_succ (n : ℕ) (x : L) : Sn (n + 1) x = S (Sn n x) := Function.iterate_succ_apply' _ _ _

lemma fn_Sn (n : ℕ) (x : L) {z : ℂ} (hz : z ∈ D) : fn (Sn n x) z = z ^ n * fn x z := by
  induction n with
  | zero => simp [Sn]
  | succ n ih => rw [Sn_succ, fn_S _ hz, ih]; ring

lemma bs_Sn (n : ℕ) (x : L) : bs (Sn n x) =ᵐ[m] fun ζ => (ζ : ℂ) ^ n * bs x ζ := by
  refine bs_congr (fun z hz => fn_Sn n x hz) ?_
  filter_upwards [bs_bdry x] with ζ h1 using (rad_id n ζ).mul h1

lemma S_zero (x : L) : S x 0 = 0 := by
  have h := co_unique (fn_hol (bdd (S x))) (a := S x) fun z hz => fn_sum (bdd (S x)) hz
  have := (hasSum_co (fn_hol (bdd (S x))) (z := 0) (by simp [D]))
  rw [fn_S _ (by simp [D]), zero_mul] at this
  have h2 := this.unique (hasSum_single 0 fun n hn => by simp [hn])
  rw [h] at h2
  simpa using h2.symm

lemma S_succ (x : L) (n : ℕ) : S x (n + 1) = x n := by
  let a : ℕ → ℂ := fun n => if n = 0 then 0 else x (n - 1)
  have h : ∀ z ∈ D, HasSum (fun n => a n * z ^ n) (fn (S x) z) := fun z hz => by
    rw [fn_S _ hz, ← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, a, ite_true, zero_mul, sub_zero]
    refine ((fn_sum (bdd x) hz).mul_left z).congr_fun fun n => ?_
    simp [pow_succ]; ring
  have h1 := co_unique (fn_hol (bdd (S x))) h
  rw [co_fn (bdd (S x))] at h1
  simpa [a] using congrFun h1 (n + 1)

/-- `z^n` as an element of `H²`, with coefficient `c`. -/
lemma fn_single (n : ℕ) (c : ℂ) {z : ℂ} : fn (lp.single 2 n c : L) z = c * z ^ n := by
  rw [fn, tsum_eq_single n]
  · simp
  · intro k hk; simp [lp.single_apply, hk]

end
end Arche.Lessons.HardySpaces.InnerMul

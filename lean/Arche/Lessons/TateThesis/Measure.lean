import Arche.Lessons.Adeles.Ideles
import Arche.Lessons.TateThesis.CosetSum
import Arche.Lessons.TateThesis.Fundamental

/-!
# Integration over the ideles

Steps 3 and 4 of nt.tate.measure.proof: a Borel set with one element of each coset of `K^×` in
`J^1`, and the absolute convergence of the zeta integral.
-/

open Set Filter Topology MeasureTheory IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped Classical RestrictedProduct NumberField.AdeleRing nonZeroDivisors SchwartzMap Pointwise
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.Adeles.ClassNumber Arche.Lessons.TateThesis.Shared
open Arche.Lessons.TateThesis.Finite Arche.Lessons.TateThesis.Infinite
open Arche.Lessons.TateThesis.Transform Arche.Lessons.TateThesis.FiniteIdeles
open Arche.Lessons.TateThesis.IdeleMeasure Arche.Lessons.TateThesis.NormOne
open Arche.Lessons.TateThesis.CosetSum Arche.Lessons.TateThesis.Fundamental
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.Measure

variable {K : Type*} [Field K] [NumberField K]

/-! ### Step 3. A fundamental set -/

/-- The embedding of `K^×` in `J^1`. -/
def pJ : Kˣ →* J1 K := principal.codRestrict (J1 K) Arche.Lessons.Adeles.ProductFormula.principal_mem_J1

lemma pJ_injective : Function.Injective (pJ (K := K)) := fun x y h => by
  have h1 : (principal x : 𝔸[K]ˣ) = principal y := congrArg Subtype.val h
  have h2 : algebraMap K 𝔸[K] x = algebraMap K 𝔸[K] y := congrArg Units.val h1
  have h3 (z : K) : inf (algebraMap K 𝔸[K] z).1 = mixedEmbedding K z :=
    (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K).symm
  refine Units.ext (mixedEmbedding_injective K ?_)
  rw [← h3, ← h3, h2]

instance : Countable Kˣ := by
  have := countable_K (K := K)
  exact Units.val_injective.countable

/-- `K^×` is discrete in `J^1`: a neighbourhood of `1` contains no other element of it. -/
lemma exists_nhds : ∃ N ∈ 𝓝 (1 : J1 K), ∀ x : Kˣ, pJ x ∈ N → x = 1 := by
  have hd := (Arche.Lessons.Adeles.Ideles.ideles (K := K)).1.2.2
  have h1 : ({1} : Set (Arche.Lessons.Adeles.Ideles.principalJ1 K)) ∈ 𝓝 1 :=
    (isOpen_discrete _).mem_nhds rfl
  rw [nhds_subtype_eq_comap] at h1
  obtain ⟨N, hN, h⟩ := h1
  refine ⟨N, hN, fun x hx => pJ_injective ?_⟩
  have h2 : (⟨pJ x, ⟨x, rfl⟩⟩ : Arche.Lessons.Adeles.Ideles.principalJ1 K) ∈ ({1} : Set _) := h hx
  rw [map_one]
  exact congrArg Subtype.val h2

/-- Step 3. There is a Borel set with exactly one element of each coset, with finite measure. -/
theorem exists_F (K : Type*) [Field K] [NumberField K] :
    ∃ F : Set (J1 K), IsFund pJ F ∧ db K F ≠ ⊤ := by
  obtain ⟨N, hN, h1⟩ := exists_nhds (K := K)
  obtain ⟨V', hV', h2⟩ := exists_nhds_split_inv hN
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : J1 K)
  let V : Set (J1 K) := interior (V' ∩ C)
  have hV1 : (1 : J1 K) ∈ V := mem_interior_iff_mem_nhds.2 (inter_mem hV' hC1)
  have hVV : ∀ v ∈ V, ∀ w ∈ V, v / w ∈ N := fun v hv w hw =>
    h2 v (interior_subset hv).1 w (interior_subset hw).1
  have hVC : V ⊆ C := fun v hv => (interior_subset hv).2
  obtain ⟨E, hE, hEJ, hcov⟩ := (Arche.Lessons.Adeles.Ideles.ideles (K := K)).2.1
  have hE' : IsCompact ((↑) ⁻¹' E : Set (J1 K)) :=
    Arche.Lessons.Adeles.Ideles.isClosed_J1.isClosedEmbedding_subtypeVal.isCompact_preimage hE
  have op (g : J1 K) : IsOpen {a | g⁻¹ * a ∈ V} := isOpen_interior.preimage (continuous_const_mul _)
  obtain ⟨t, ht⟩ := hE'.elim_finite_subcover (fun g : J1 K => {a | g⁻¹ * a ∈ V}) op
    fun a _ => mem_iUnion.2 ⟨a, by change a⁻¹ * a ∈ V; rwa [inv_mul_cancel]⟩
  let g (i : ℕ) : J1 K := t.toList.getD i 1
  let W (i : ℕ) : Set (J1 K) := {a | (g i)⁻¹ * a ∈ V}
  have hF := exists_fund (p := pJ (K := K)) (n := t.toList.length) W (fun i => op _) ?_ ?_
  · refine ⟨_, hF, ((measure_biUnion_finset_le _ _).trans_lt ?_).ne⟩
    refine ENNReal.sum_lt_top.2 fun i _ => (measure_mono sdiff_subset).trans_lt ?_
    change db K ((fun a => (g i)⁻¹ * a) ⁻¹' V) < ⊤
    rw [measure_preimage_mul]
    exact (measure_mono hVC).trans_lt hC.measure_lt_top
  · intro i a x y hx hy
    have h := hVV _ hx _ hy
    have e : (g i)⁻¹ * (pJ x * a) / ((g i)⁻¹ * (pJ y * a)) = pJ (x * y⁻¹) := by
      rw [mul_div_mul_left_eq_div, mul_div_mul_right_eq_div, map_mul, map_inv, div_eq_mul_inv]
    rw [e] at h
    exact mul_inv_eq_one.1 (h1 _ h)
  · intro a
    obtain ⟨x, e, he, hxe⟩ := hcov a.1 a.2
    have h3 : (⟨e, hEJ he⟩ : J1 K) = pJ x⁻¹ * a := by
      refine Subtype.ext ?_
      change e = principal x⁻¹ * a.1
      rw [hxe, map_inv, inv_mul_cancel_left]
    obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.1 (ht (show (⟨e, hEJ he⟩ : J1 K) ∈ _ from he))
    obtain ⟨i, hi, hib⟩ := List.getElem_of_mem (Finset.mem_toList.2 hb)
    refine ⟨i, hi, x⁻¹, ?_⟩
    change (t.toList.getD i 1)⁻¹ * (pJ x⁻¹ * a) ∈ V
    rw [← h3, List.getD_eq_getElem _ _ hi, hib]
    exact hb'

/-- The fundamental set. -/
def FF (K : Type*) [Field K] [NumberField K] : Set (J1 K) := (exists_F K).choose

lemma isFund_FF : IsFund pJ (FF K) := (exists_F K).choose_spec.1

/-- The volume `κ` of `J^1 / K^×`. -/
def kappa (K : Type*) [Field K] [NumberField K] : ℝ := (db K).real (FF K)

lemma FF_ne_top : db K (FF K) ≠ ⊤ := (exists_F K).choose_spec.2

lemma FF_ne_zero : db K (FF K) ≠ 0 :=
  isFund_FF.measure_ne_zero (isOpen_univ.measure_pos _ univ_nonempty).ne'

lemma kappa_pos : 0 < kappa K := ENNReal.toReal_pos FF_ne_zero FF_ne_top

/-- Every such set has the measure `κ`. -/
lemma measure_fund {F : Set (J1 K)} (h : IsFund pJ F) : db K F = ENNReal.ofReal (kappa K) := by
  rw [h.measure_eq isFund_FF, kappa, Measure.real, ENNReal.ofReal_toReal FF_ne_top]

/-! ### Step 4. Convergence -/

lemma norm_le_pow (x : mixedSpace K) : mixedEmbedding.norm x ≤ ‖x‖ ^ deg K := by
  rw [mixedEmbedding.norm_apply, deg, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (normAtPlace_nonneg _ _) _) fun v _ => ?_
  refine pow_le_pow_left₀ (normAtPlace_nonneg _ _) ?_ _
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w x) (Finset.mem_univ v)

lemma rpow_le_one_add {y : ℝ} (hy : 0 ≤ y) {r : ℝ} (hr : 0 ≤ r) : y ^ r ≤ 1 + y ^ ⌈r⌉₊ := by
  rcases le_total y 1 with h | h
  · exact (Real.rpow_le_one hy h hr).trans (by linarith [pow_nonneg hy ⌈r⌉₊])
  · have := Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil r)
    rw [Real.rpow_natCast] at this
    linarith

/-- The integral over `K_∞^×` converges, since `f_∞` decays faster than every power. -/
lemma integrable_inf (g : 𝓢(mixedSpace K, ℂ)) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun c : Ei K => g c.1 * (nE c : ℂ) ^ s) (muE K) := by
  have cont : Continuous fun c : Ei K => g c.1 * (nE c : ℂ) ^ s := by
    refine (g.continuous.comp Units.continuous_val).mul ?_
    exact (Complex.continuous_ofReal.comp continuous_nE).cpow continuous_const
      fun c => Complex.ofReal_mem_slitPlane.2 (nE_pos c)
  refine ⟨cont.aestronglyMeasurable, ?_⟩
  let H : mixedSpace K → ENNReal := fun x =>
    ENNReal.ofReal (‖g x‖ * mixedEmbedding.norm x ^ s.re)
  have mH : Measurable H := ((g.continuous.norm.measurable).mul
    ((mixedEmbedding.continuous_norm K).measurable.pow_const _)).ennreal_ofReal
  have e : ∫⁻ c : Ei K, ‖g c.1 * (nE c : ℂ) ^ s‖ₑ ∂muE K = ∫⁻ c : Ei K, H c.1 ∂muE K := by
    refine lintegral_congr fun c => ?_
    rw [← ofReal_norm, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (nE_pos c)]
    rfl
  let m := ⌈s.re - 1⌉₊
  have i : Integrable (fun x => ‖x‖ ^ 0 * ‖g x‖ + ‖x‖ ^ (deg K * m) * ‖g x‖) (mu K) :=
    (g.integrable_pow_mul (mu K) 0).add (g.integrable_pow_mul (mu K) (deg K * m))
  rw [hasFiniteIntegral_iff_eNorm, e, lintegral_muE H mH]
  refine (lintegral_mono fun x => ?_).trans_lt i.lintegral_lt_top
  have h0 := mixedEmbedding.norm_nonneg x
  rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg h0 _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases h0.eq_or_lt with h | h
  · rw [← h, inv_zero, mul_zero]; positivity
  · have h1 : mixedEmbedding.norm x ^ s.re * (mixedEmbedding.norm x)⁻¹ =
        mixedEmbedding.norm x ^ (s.re - 1) := by
      rw [Real.rpow_sub_one h.ne', div_eq_mul_inv]
    have h2 : mixedEmbedding.norm x ^ (s.re - 1) ≤ 1 + ‖x‖ ^ (deg K * m) := by
      refine (rpow_le_one_add h0 (by linarith)).trans ?_
      rw [pow_mul]
      gcongr
      exact norm_le_pow x
    rw [mul_assoc, h1, pow_zero, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (g x))]

/-- The part at the finite places: the substitution `a = b a'` with `Î = b Ô`. -/
lemma integral_cut_hat (I : Frac K) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun b : Jf K => (if b.1 ∈ hat I then 1 else 0) * (nF b : ℂ) ^ s) (muF K) ∧
      ∫ b : Jf K, (if b.1 ∈ hat I then 1 else 0) * (nF b : ℂ) ^ s ∂muF K =
        ((N I)⁻¹ : ℝ) ^ s * dedekindZeta K s := by
  obtain ⟨b₀, rfl⟩ := idl_onto I
  obtain ⟨h1, h2⟩ := integral_cut (K := K) hs
  have e : (fun b : Jf K => (if b.1 ∈ hat (idl b₀) then 1 else 0) * (nF b : ℂ) ^ s) =
      fun b => ((nF b₀ : ℂ) ^ s) * cut s (b₀⁻¹ * b) := by
    funext b
    have h3 : (b₀⁻¹ * b).1 ∈ hat (1 : Frac K) ↔ b.1 ∈ hat (idl b₀) := by
      rw [mem_hat_iff_le, mem_hat_iff_le, map_mul, map_inv, le_iff_ord, le_iff_ord]
      refine forall_congr' fun v => ?_
      rw [ord_mul, ord_inv, ord_one]; constructor <;> intro h <;> linarith
    have h4 : (nF b : ℂ) ^ s = (nF b₀ : ℂ) ^ s * (nF (b₀⁻¹ * b) : ℂ) ^ s := by
      rw [← Complex.ofReal_mul_cpow (nF_pos _).le, ← Complex.ofReal_mul,
        ← map_mul, mul_inv_cancel_left]
    rw [cut, h4]
    simp only [h3]
    ring
  rw [e, N_idl, inv_inv]
  refine ⟨(h1.comp_mul_left b₀⁻¹).const_mul _, ?_⟩
  rw [integral_const_mul, integral_mul_left_eq_self (cut s), h2]

lemma IsLC.bounded {φ : 𝔸ᶠ[K] → ℂ} (h : IsLC φ) : ∃ C, ∀ x, ‖φ x‖ ≤ C := by
  refine induction_LC (P := fun φ => ∃ C, ∀ x, ‖φ x‖ ≤ C) ⟨0, fun x => by simp⟩
    (fun c I => ⟨1, fun x => ?_⟩) ?_ ?_ h
  · unfold ind; split_ifs <;> simp
  · rintro φ ψ - - ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  · rintro a φ - ⟨C, hC⟩
    exact ⟨‖a‖ * C, fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)⟩

lemma IsLC.continuous {φ : 𝔸ᶠ[K] → ℂ} (h : IsLC φ) : Continuous φ := by
  obtain ⟨I, J, h⟩ := h
  exact continuous_of_cosets (hat I) (isOpen_hat I) φ fun x u hu => by
    rw [add_comm]; exact h.const x u hu

lemma integrable_fin {φ : 𝔸ᶠ[K] → ℂ} (h : IsLC φ) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun b : Jf K => φ b.1 * (nF b : ℂ) ^ s) (muF K) := by
  obtain ⟨C, hC⟩ := IsLC.bounded h
  have cφ := IsLC.continuous h
  obtain ⟨I, J, hφ⟩ := h
  have cont : Continuous fun b : Jf K => φ b.1 * (nF b : ℂ) ^ s :=
    (cφ.comp Units.continuous_val).mul ((Complex.continuous_ofReal.comp continuous_nF).cpow
      continuous_const fun c => Complex.ofReal_mem_slitPlane.2 (nF_pos c))
  refine ((integral_cut_hat J hs).1.norm.const_mul C).mono' cont.aestronglyMeasurable
    (Eventually.of_forall fun b => ?_)
  rw [norm_mul, norm_mul]
  by_cases hb : b.1 ∈ hat J
  · rw [ite_eq_left hb, norm_one, one_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · rw [hφ.zero _ hb, ite_eq_right hb]; simp

/-- Integrals of products over `J = K_∞^× × J_f`. -/
lemma integral_split {u : Ei K → ℂ} {w : Jf K → ℂ} (hu : Integrable u (muE K))
    (hw : Integrable w (muF K)) :
    Integrable (fun a => u (infU a) * w (finU a)) (muJ K) ∧
      ∫ a, u (infU a) * w (finU a) ∂muJ K = (∫ c, u c ∂muE K) * ∫ b, w b ∂muF K := by
  have m : MeasurableEmbedding fun p => (split K).symm p :=
    (split K).symm.toHomeomorph.measurableEmbedding
  have e : (fun a => u (infU a) * w (finU a)) ∘ (fun p => (split K).symm p) =
      fun p => u p.1 * w p.2 := funext fun p => by
    have h := (split K).apply_symm_apply p
    exact congrArg (fun q : Ei K × Jf K => u q.1 * w q.2) h
  constructor
  · refine (m.integrable_map_iff (μ := (muE K).prod (muF K))).2 ?_
    rw [e]; exact hu.mul_prod hw
  · refine (m.integral_map (μ := (muE K).prod (muF K)) _).trans ?_
    rw [← integral_prod_mul]
    exact congrArg (fun k => ∫ p, k p ∂(muE K).prod (muF K)) e

/-- The integrand of the zeta integral. -/
def zint (f : 𝔸[K] → ℂ) (s : ℂ) (a : 𝔸[K]ˣ) : ℂ := f a.1 * (ideleAbs a : ℂ) ^ s

lemma zint_tensor (g : 𝓢(mixedSpace K, ℂ)) (φ : 𝔸ᶠ[K] → ℂ) (s : ℂ) (a : 𝔸[K]ˣ) :
    zint (tensor g φ) s a =
      (g (infU a).1 * (nE (infU a) : ℂ) ^ s) * (φ (finU a).1 * (nF (finU a) : ℂ) ^ s) := by
  rw [zint, ideleAbs_split, Complex.ofReal_mul,
    Complex.ofReal_mul_cpow (nE_pos _).le]
  change (g (inf a.1.1) * φ a.1.2) * _ = (g (inf a.1.1) * _) * (φ a.1.2 * _)
  ring

/-- Step 4. The zeta integral converges absolutely for `Re s > 1`. -/
theorem integrable_zint {f : 𝔸[K] → ℂ} (hf : f ∈ S K) {s : ℂ} (hs : 1 < s.re) :
    Integrable (zint f s) (muJ K) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, φ, h, rfl⟩ := hf
    rw [show zint (tensor g φ) s = _ from funext (zint_tensor g φ s)]
    exact (integral_split (u := fun c => g c.1 * (nE c : ℂ) ^ s)
      (w := fun b => φ b.1 * (nF b : ℂ) ^ s) (integrable_inf g hs) (integrable_fin h hs)).1
  | zero =>
    have : zint (0 : 𝔸[K] → ℂ) s = fun _ => 0 := funext fun a => zero_mul _
    rw [this]; exact integrable_zero _ _ _
  | add f g _ _ h1 h2 =>
    refine (h1.add h2).congr (Eventually.of_forall fun a => ?_)
    simp only [zint, Pi.add_apply, add_mul]
  | smul c f _ h =>
    refine (h.const_mul c).congr (Eventually.of_forall fun a => ?_)
    simp only [zint, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The idele `ι(t)`. -/
def iota (t : ℝ) : 𝔸[K]ˣ := iJ (Real.log t)

/-- nt.tate.measure.proof. (a) The measure on `J_f`, and the product with `d^× x` is invariant.
(b) The splitting `a = b ι(t)`, the measure `db` with `d^× a = db dt / t`, and the inversion.
(c) A Borel set with one element of each coset exists, and all such sets have the same measure,
which is positive and finite. (d) The zeta integral converges absolutely for `Re s > 1`. -/
theorem measure (K : Type*) [Field K] [NumberField K] :
    ((∃! μ : Measure (Jf K), (∀ b : Jf K, μ.map (b * ·) = μ) ∧ μ (U K) = 1) ∧
      ∃ μ : Measure (Jf K), μ (U K) = 1 ∧ (∀ b : Jf K, μ.map (b * ·) = μ) ∧
        (muJ K).map (split K) = (muE K).prod μ ∧ ∀ a : 𝔸[K]ˣ, (muJ K).map (a * ·) = muJ K) ∧
    ((∀ t > 0, inf (iota t : 𝔸[K]ˣ).1.1 = t ^ (1 / (deg K : ℝ)) • (1 : mixedSpace K) ∧
        finU (iota t : 𝔸[K]ˣ) = 1) ∧
      (∀ a : 𝔸[K]ˣ, (∃! p : J1 K × Ioi (0 : ℝ), a = p.1.1 * iota p.2.1) ∧
        ∀ p : J1 K × Ioi (0 : ℝ), a = p.1.1 * iota p.2.1 → p.2.1 = ideleAbs a) ∧
      (∀ b : J1 K, (db K).map (b * ·) = db K) ∧
      ((db K).prod dtt).map (fun p => p.1.1 * iota p.2) = muJ K ∧
      (db K).map (·⁻¹) = db K) ∧
    ((∃ F : Set (J1 K), IsFund pJ F) ∧ 0 < kappa K ∧
      ∀ F : Set (J1 K), IsFund pJ F → db K F = ENNReal.ofReal (kappa K)) ∧
    ∀ f ∈ S K, ∀ s : ℂ, 1 < s.re →
      Integrable (fun a : 𝔸[K]ˣ => f a.1 * (ideleAbs a : ℂ) ^ s) (muJ K) := by
  have m1 : Measurable fun p => (split K).symm p := (split K).symm.continuous.measurable
  have m2 : Measurable fun a => split K a := (split K).continuous.measurable
  refine ⟨⟨existsUnique_muF, muF K, muF_U, fun b => map_mul_left_eq_self _ b, ?_,
    fun a => map_mul_left_eq_self _ a⟩, ⟨fun t ht => ⟨iJ_log ht, Units.ext rfl⟩, fun a => ?_,
    fun b => map_mul_left_eq_self _ b, map_db', inv_db⟩,
    ⟨⟨FF K, isFund_FF⟩, kappa_pos, fun F h => measure_fund h⟩, fun f hf s hs => integrable_zint hf hs⟩
  · refine (Measure.map_map m2 m1).trans ?_
    convert Measure.map_id
    ext1 p; exact (split K).apply_symm_apply p
  · have h1 : ∀ p : J1 K × Ioi (0 : ℝ), a = p.1.1 * iota p.2.1 → p.2.1 = ideleAbs a := by
      rintro p rfl
      rw [map_mul, mem_J1.1 p.1.2, one_mul, iota, ideleAbs_iJ, Real.exp_log p.2.2]
    refine ⟨?_, h1⟩
    obtain ⟨⟨b, r⟩, hb, hu⟩ := existsUnique_split a
    refine ⟨(b, ⟨Real.exp r, Real.exp_pos r⟩), ?_, fun p hp => ?_⟩
    · change a = b.1 * iJ (Real.log (Real.exp r)); rw [Real.log_exp]; exact hb
    · have h2 := hu (p.1, Real.log p.2.1) hp
      refine Prod.ext (congrArg (fun q : J1 K × ℝ => q.1) h2) (Subtype.ext ?_)
      have h3 : Real.log p.2.1 = r := congrArg Prod.snd h2
      change p.2.1 = Real.exp r
      rw [← h3, Real.exp_log p.2.2]

end Arche.Lessons.TateThesis.Measure

import Arche.Lessons.HardySpaces.EvenPowers
import TauCeti.MeasureTheory.Integral.RieszThorin
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# The conjugate function: the theorem of M. Riesz

The first step is in `EvenPowers.lean`. The interpolation theorem of Riesz and Thorin, the density of
the trigonometric polynomials in `L^p`, and the formula for the norm of `L^p` as a supremum over
functions with finitely many values are taken from the libraries: the proof cites them.
-/

open MeasureTheory Filter Topology Set Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.Conjugate
noncomputable section

open EvenPowers (V tp s J tp_single J_single tp_apply J_apply tp_cont tp_memLp mean_tp mean_le)

variable {p q : ℝ≥0∞} {A : ℝ≥0}

/-- The inequality of part (a). -/
def Bd (p : ℝ≥0∞) (A : ℝ≥0) : Prop := ∀ c : V, eLpNorm (tp (J c)) p m ≤ A * eLpNorm (tp c) p m

/-- The trigonometric polynomials in `L^p`. -/
def E (p : ℝ≥0∞) : V →ₗ[ℂ] Lp ℂ p m where
  toFun c := (tp_memLp c p).toLp
  map_add' c d := by rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (by rw [map_add])
  map_smul' a c := by rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; exact MemLp.toLp_congr _ _ (by rw [map_smul])

lemma E_coe (c : V) : E p c =ᵐ[m] tp c := (tp_memLp c p).coeFn_toLp

/-- The trigonometric polynomials are dense in `L^p`. -/
lemma dense_E [Fact (1 ≤ p)] (hp : p ≠ ∞) : DenseRange (E p) := by
  let Φ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ _ mpCircle
  intro x
  have h : Φ x ∈ closure (Submodule.span ℂ (range (AddCircle.fourierLp (T := 2 * π) p)) : Set _) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourierLp_closure_eq_top hp]
    trivial
  have sub : Submodule.span ℂ (range (AddCircle.fourierLp (T := 2 * π) p)) ≤
      LinearMap.range (Φ.toLinearMap ∘ₗ E p) := by
    rw [Submodule.span_le]
    rintro _ ⟨n,rfl⟩
    refine ⟨Finsupp.single n 1, ?_⟩
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (E p (Finsupp.single n 1)) mpCircle
    have h2 := mpCircle.quasiMeasurePreserving.ae_eq_comp (E_coe (p := p) (Finsupp.single n 1))
    refine h1.trans (h2.trans ?_)
    filter_upwards [AddCircle.coeFn_fourierLp (T := 2 * π) p n] with t ht
    rw [ht, Function.comp_apply, tp_single, one_mul, Series.fourier_e]
  rw [Metric.mem_closure_iff] at h ⊢
  intro ε hε
  obtain ⟨y,hy,d⟩ := h ε hε
  obtain ⟨c,rfl⟩ := sub hy
  exact ⟨E p c, ⟨c,rfl⟩, by simpa [Φ.dist_map] using d⟩

lemma dense (h1 : 1 ≤ p) (hp : p ≠ ∞) {g : Circle → ℂ} (hg : MemLp g p m) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ c, eLpNorm (g - tp c) p m ≤ ε := by
  have : Fact (1 ≤ p) := ⟨h1⟩
  obtain ⟨_,⟨c,rfl⟩,hc⟩ := EMetric.mem_closure_iff.mp (dense_E hp hg.toLp) ε hε.bot_lt
  refine ⟨c, ?_⟩
  rw [E, LinearMap.coe_mk, AddHom.coe_mk, Lp.edist_toLp_toLp] at hc
  exact hc.le

/-! ### Step 2 -/

/-- The continuous extension of `u ↦ ũ` to `L^q`. -/
def ext (q : ℝ≥0∞) [Fact (1 ≤ q)] : Lp ℂ q m →L[ℂ] Lp ℂ q m := (E q ∘ₗ J).extendOfNorm (E q)

section Extension
variable [Fact (1 ≤ q)]

omit [Fact (1 ≤ q)] in
lemma bd_norm (h : Bd q A) (c : V) : ‖(E q ∘ₗ J) c‖ ≤ A * ‖E q c‖ := by
  have fin : (A : ℝ≥0∞) * eLpNorm (tp c) q m ≠ ∞ := ENNReal.mul_ne_top (by simp) (tp_memLp c q).eLpNorm_ne_top
  simp only [LinearMap.comp_apply, E, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
  simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono fin (h c)

lemma ext_E (hq : q ≠ ∞) (h : Bd q A) (c : V) : ext q (E q c) = E q (J c) :=
  LinearMap.extendOfNorm_eq (dense_E hq) ⟨A, bd_norm h⟩ c

lemma ext_le (hq : q ≠ ∞) (h : Bd q A) (x : Lp ℂ q m) :
    eLpNorm (ext q x) q m ≤ A * eLpNorm x q m := by
  have := LinearMap.norm_extendOfNorm_apply_le (dense_E hq) A (bd_norm h) x
  rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul A.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal this

lemma ext_near (hq : q ≠ ∞) (h : Bd q A) {g : Circle → ℂ} (hg : MemLp g q m) (c : V) :
    eLpNorm (⇑(ext q hg.toLp) - tp (J c)) q m ≤ A * eLpNorm (g - tp c) q m := by
  have := ext_le hq h (hg.toLp - E q c : Lp ℂ q m)
  rw [map_sub, ext_E hq h] at this
  have e1 : ⇑(ext q hg.toLp - E q (J c)) =ᵐ[m] ⇑(ext q hg.toLp) - tp (J c) :=
    (Lp.coeFn_sub _ _).trans ((ae_eq_refl _).sub (E_coe _))
  have e2 : ⇑(hg.toLp - E q c) =ᵐ[m] g - tp c :=
    (Lp.coeFn_sub _ _).trans (hg.coeFn_toLp.sub (E_coe _))
  rwa [eLpNorm_congr_ae e1, eLpNorm_congr_ae e2] at this

end Extension

/-- The extensions to two spaces agree on the smaller one. -/
lemma ext_agree {r : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ r)] (qr : q ≤ r) (hr : r ≠ ∞) {A B : ℝ≥0}
    (hA : Bd q A) (hB : Bd r B) {g : Circle → ℂ} (hg : MemLp g r m) :
    ext q (hg.mono_exponent qr).toLp =ᵐ[m] ext r hg.toLp := by
  have hq : q ≠ ∞ := ne_top_of_le_ne_top hr qr
  have key : ∀ ε : ℝ≥0∞, ε ≠ 0 →
      eLpNorm (⇑(ext q (hg.mono_exponent qr).toLp) - ⇑(ext r hg.toLp)) q m ≤ (A + B) * ε := by
    intro ε hε
    obtain ⟨c,hc⟩ := dense (Fact.out : 1 ≤ r) hr hg hε
    have h1 := (ext_near hq hA (hg.mono_exponent qr) c).trans
      (mul_le_mul_right ((eLpNorm_le_eLpNorm_of_exponent_le qr).trans hc) _)
    have h2 := (eLpNorm_le_eLpNorm_of_exponent_le qr).trans
      ((ext_near hr hB hg c).trans (mul_le_mul_right hc _))
    have e : (⇑(ext q (hg.mono_exponent qr).toLp) - ⇑(ext r hg.toLp) : Circle → ℂ) =
        (⇑(ext q (hg.mono_exponent qr).toLp) - tp (J c)) - (⇑(ext r hg.toLp) - tp (J c)) := by
      rw [sub_sub_sub_cancel_right]
    rw [e, add_mul]
    exact (eLpNorm_sub_le (Fact.out : 1 ≤ q)).trans (add_le_add h1 h2)
  have z : eLpNorm (⇑(ext q (hg.mono_exponent qr).toLp) - ⇑(ext r hg.toLp) : Circle → ℂ) q m = 0 := by
    refine le_antisymm ?_ bot_le
    have lim : Tendsto (fun ε : ℝ≥0∞ => ((A : ℝ≥0∞) + B) * ε) (𝓝[>] 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := (A : ℝ≥0∞) + B) (tendsto_id (x := 𝓝 (0 : ℝ≥0∞)))
        (Or.inr (by simp))
      simpa using this.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε (ne_of_gt hε))
  have := (eLpNorm_eq_zero_iff
    (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne').mp z
  filter_upwards [this] with ζ h
  exact sub_eq_zero.mp h

lemma simple_mem (g : SimpleFunc Circle ℂ) (q : ℝ≥0∞) : MemLp g q m :=
  SimpleFunc.memLp_of_isFiniteMeasure g q m

/-- The extension on functions with finitely many values. -/
def T (q : ℝ≥0∞) [Fact (1 ≤ q)] : SimpleFunc Circle ℂ →ₗ[ℂ] (Circle →ₘ[m] ℂ) where
  toFun g := (ext q (simple_mem g q).toLp : Circle →ₘ[m] ℂ)
  map_add' f g := by
    have : (simple_mem (f + g) q).toLp = (simple_mem f q).toLp + (simple_mem g q).toLp := rfl
    rw [this, map_add]; rfl
  map_smul' a f := by
    have : (simple_mem (a • f) q).toLp = a • (simple_mem f q).toLp := rfl
    rw [this, map_smul]; rfl

/-- Between two exponents the theorem of Riesz and Thorin gives the bound. -/
lemma between {a b x : ℝ} (ha : 1 ≤ a) (ax : a < x) (xb : x < b) {A B : ℝ≥0}
    (hA : Bd (ENNReal.ofReal a) A) (hB : Bd (ENNReal.ofReal b) B) :
    ∃ M, Bd (ENNReal.ofReal x) M := by
  have a0 : 0 < a := by linarith
  have x0 : 0 < x := by linarith
  have b0 : 0 < b := by linarith
  have f1 : Fact (1 ≤ ENNReal.ofReal a) := ⟨by simpa using ENNReal.ofReal_le_ofReal ha⟩
  have f2 : Fact (1 ≤ ENNReal.ofReal b) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (ha.trans (ax.trans xb).le)⟩
  let θ := (a⁻¹ - x⁻¹) / (a⁻¹ - b⁻¹)
  have i1 : x⁻¹ < a⁻¹ := (inv_lt_inv₀ x0 a0).mpr ax
  have i2 : b⁻¹ < x⁻¹ := (inv_lt_inv₀ b0 x0).mpr xb
  have d : 0 < a⁻¹ - b⁻¹ := by linarith
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith) d, (div_lt_one d).mpr (by linarith)⟩
  have hx : (ENNReal.ofReal x)⁻¹ = ENNReal.ofReal (1 - θ) * (ENNReal.ofReal a)⁻¹ +
      ENNReal.ofReal θ * (ENNReal.ofReal b)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos x0, ← ENNReal.ofReal_inv_of_pos a0, ← ENNReal.ofReal_inv_of_pos b0,
      ← ENNReal.ofReal_mul (by linarith [hθ.2]), ← ENNReal.ofReal_mul hθ.1.le,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith [hθ.2]) (inv_nonneg.mpr a0.le))
        (mul_nonneg hθ.1.le (inv_nonneg.mpr b0.le))]
    congr 1
    have : θ * (a⁻¹ - b⁻¹) = a⁻¹ - x⁻¹ := div_mul_cancel₀ _ d.ne'
    linear_combination this
  have h0 (f : SimpleFunc Circle ℂ) : eLpNorm (T (ENNReal.ofReal a) f) (ENNReal.ofReal a) m ≤
      A * eLpNorm f (ENNReal.ofReal a) m := by
    refine (ext_le ENNReal.ofReal_ne_top hA _).trans_eq ?_
    rw [eLpNorm_congr_ae (simple_mem f _).coeFn_toLp]
  have h1 (f : SimpleFunc Circle ℂ) : eLpNorm (T (ENNReal.ofReal a) f) (ENNReal.ofReal b) m ≤
      B * eLpNorm f (ENNReal.ofReal b) m := by
    refine (eLpNorm_congr_ae (ext_agree (ENNReal.ofReal_le_ofReal (ax.trans xb).le)
      ENNReal.ofReal_ne_top hA hB (simple_mem f _))).trans_le ?_
    refine (ext_le ENNReal.ofReal_ne_top hB _).trans_eq ?_
    rw [eLpNorm_congr_ae (simple_mem f _).coeFn_toLp]
  refine ⟨A ^ (1 - θ) * B ^ θ, fun c => ?_⟩
  have := (ext (ENNReal.ofReal a)).continuous.eLpNorm_apply_le_of_forall_simpleFunc
    (q := ENNReal.ofReal x) (p := ENNReal.ofReal x) ENNReal.ofReal_ne_top
    (fun g hg => TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm (T := T (ENNReal.ofReal a)) f1.out f2.out hθ
      hx hx h0 h1 g) (E _ c)
  rw [ext_E ENNReal.ofReal_ne_top hA, eLpNorm_congr_ae (E_coe _), eLpNorm_congr_ae (E_coe _)] at this
  exact this

/-- Step 2. -/
lemma two_le {x : ℝ} (hx : 2 ≤ x) : ∃ M, Bd (ENNReal.ofReal x) M := by
  let k := ⌊x / 2⌋₊
  have k1 : 1 ≤ k := Nat.le_floor (by simpa using by linarith)
  have l : (k : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
  have u : x / 2 < k + 1 := Nat.lt_floor_add_one _
  have even (j : ℕ) (hj : j ≠ 0) : Bd (ENNReal.ofReal (2 * j)) (4 * 2 ^ j) := by
    have e : ENNReal.ofReal (2 * j) = (2 * j : ℕ) := by
      rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    rw [e]
    exact EvenPowers.even_exponent hj
  rcases l.eq_or_lt with e | lt
  · exact ⟨_, by
      have := even k (by omega)
      rwa [e, mul_div_cancel₀ _ two_ne_zero] at this⟩
  · have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
    refine between (a := 2 * k) (b := 2 * (k + 1 : ℕ)) (by linarith) (by linarith)
      (by push_cast; linarith) (even k (by omega)) (even (k + 1) (by omega))

/-! ### Step 3 -/

/-- `∫ ũ v dm = - ∫ u ṽ dm`. -/
lemma antisymm (c d : V) : ∫ ζ, tp (J c) ζ * tp d ζ ∂m = -∫ ζ, tp c ζ * tp (J d) ζ ∂m := by
  have i (a b : V) : Integrable (fun ζ => tp a ζ * tp b ζ) m := cont_int ((tp_cont a).mul (tp_cont b))
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, Pi.add_apply, add_mul]
    rw [integral_add (i _ _) (i _ _), integral_add (i _ _) (i _ _), hf, hg]; ring
  | single n a =>
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add, Pi.add_apply, mul_add]
      rw [integral_add (i _ _) (i _ _), integral_add (i _ _) (i _ _), hf, hg]; ring
    | single l b =>
      simp only [J_single, tp_single]
      have e (x y : ℂ) : ∫ ζ : Circle, x * (ζ : ℂ) ^ n * (y * (ζ : ℂ) ^ l) ∂m =
          x * y * if n + l = 0 then 1 else 0 := by
        rw [← Series.mono, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
        simp only [zpow_add₀ (Circle.coe_ne_zero ζ)]
        ring
      rw [e, e]
      split_ifs with h
      · have : s n + s l = 0 := by
          obtain rfl : l = -n := by omega
          rcases lt_trichotomy n 0 with h | rfl | h
          · simp [s, h, h.not_gt]
          · simp [s]
          · simp [s, h, h.not_gt]
        linear_combination a * b * this
      · simp

/-- Step 3. -/
lemma dual [p.HolderConjugate q] (hp : p ≠ ∞) (h1 : 1 ≤ q) (hq : q ≠ ∞) (h : Bd q A) : Bd p A := by
  have : q.HolderConjugate p := inferInstance
  intro c
  refine (tp_memLp (J c) p).eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q' := q) hp
    fun g hg => ?_
  let x := eLpNorm (tp (J c)) p m
  let y := eLpNorm (tp c) p m
  let w := eLpNorm g q m
  have fx : x ≠ ∞ := (tp_memLp _ _).eLpNorm_ne_top
  have fy : y ≠ ∞ := (tp_memLp _ _).eLpNorm_ne_top
  have fw : w ≠ ∞ := hg.eLpNorm_ne_top
  have key : ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ∞ →
      ‖∫ ζ, tp (J c) ζ * g ζ ∂m‖ₑ ≤ x * ε + y * (A * (w + ε)) := by
    intro ε hε ht
    obtain ⟨d,hd⟩ := dense h1 hq hg hε
    have mem : MemLp (⇑g - tp d) q m := hg.sub (tp_memLp d q)
    have i1 : Integrable (fun ζ => tp (J c) ζ * (⇑g - tp d) ζ) m :=
      MemLp.integrable_mul (p := p) (q := q) (tp_memLp (J c) p) mem
    have i2 : Integrable (fun ζ => tp (J c) ζ * tp d ζ) m := cont_int ((tp_cont _).mul (tp_cont _))
    have e : ∫ ζ, tp (J c) ζ * g ζ ∂m =
        ∫ ζ, tp (J c) ζ * (g - tp d) ζ ∂m - ∫ ζ, tp c ζ * tp (J d) ζ ∂m := by
      rw [sub_eq_add_neg, ← antisymm, ← integral_add i1 i2]
      refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      simp only [Pi.sub_apply]; ring
    have b1 : ‖∫ ζ, tp (J c) ζ * (g - tp d) ζ ∂m‖ₑ ≤ x * ε :=
      (TauCeti.enorm_integral_smul_le (p := p) (q := q) (a := tp (J c)) (f := ⇑g - tp d)).trans
        (mul_le_mul_right hd _)
    have b2 : ‖∫ ζ, tp c ζ * tp (J d) ζ ∂m‖ₑ ≤ y * (A * (w + ε)) := by
      refine (TauCeti.enorm_integral_smul_le (p := p) (q := q) (a := tp c) (f := tp (J d))).trans
        (mul_le_mul_right ((h d).trans (mul_le_mul_right ?_ _)) _)
      have : tp d = g - (g - tp d) := by simp
      rw [this]
      exact (eLpNorm_sub_le h1).trans (add_le_add_right hd _)
    rw [e]
    exact eNorm_sub_le.trans (add_le_add b1 b2)
  have lim : Tendsto (fun ε : ℝ≥0∞ => x * ε + y * (A * (w + ε))) (𝓝[>] 0) (𝓝 (x * 0 + y * (A * (w + 0)))) := by
    have i : Tendsto (fun ε : ℝ≥0∞ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact (ENNReal.Tendsto.const_mul i (Or.inr fx)).add (ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add i) (Or.inr (by simp))) (Or.inr fy))
  have := ge_of_tendsto lim (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ≥0∞)] with ε hε
    exact key ε hε.1.ne' (hε.2.trans ENNReal.one_lt_top).ne)
  refine this.trans_eq ?_
  simp only [mul_zero, zero_add, add_zero]
  ring

/-- Part (a) in terms of the coefficients. -/
lemma all (h1 : 1 < p) (hp : p ≠ ∞) : ∃ M, Bd p M := by
  have e : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp
  have x1 : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr h1
  rcases le_or_gt 2 p.toReal with h | h
  · simpa only [e] using two_le h
  · have c : p.toReal.HolderConjugate p.toReal.conjExponent := .conjExponent x1
    have c' := c.ennrealOfReal
    rw [e] at c'
    have q2 : 2 ≤ p.toReal.conjExponent := by
      rw [Real.conjExponent, le_div_iff₀ (by linarith)]; linarith
    obtain ⟨M,hM⟩ := two_le q2
    exact ⟨M, dual hp (by simpa using ENNReal.ofReal_le_ofReal (one_le_two.trans q2))
      ENNReal.ofReal_ne_top hM⟩

/-! ### Step 4 -/

/-- `P u = ½ (u + i ũ + c₀)`. -/
def Pr (c : V) : V := (1 / 2 : ℂ) • (c + I • J c + Finsupp.single 0 (c 0))

lemma Pr_apply (c : V) (n : ℤ) : Pr c n = if 0 ≤ n then c n else 0 := by
  simp only [Pr, smul_apply, add_apply, smul_eq_mul, J_apply]
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [Finsupp.single_eq_of_ne h.ne]
    simp only [s, h, h.not_gt, h.not_ge, ite_true, ite_false]
    linear_combination (c n / 2) * I_mul_I
  · simp [s]; ring
  · rw [Finsupp.single_eq_of_ne h.ne']
    simp only [s, h, h.le, ite_true]
    linear_combination (-c n / 2) * I_mul_I

lemma Pr_le (h1 : 1 ≤ p) (h : Bd p A) (c : V) :
    eLpNorm (tp (Pr c)) p m ≤ ((2 + A) / 2 : ℝ≥0) * eLpNorm (tp c) p m := by
  have p0 : p ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have e : tp (Pr c) = (1 / 2 : ℂ) • (tp c + I • tp (J c) + fun _ => c 0) := by
    funext ζ
    simp only [Pr, map_smul, map_add, Pi.smul_apply, Pi.add_apply, tp_single, zpow_zero, mul_one]
  have i1 : ‖I‖ₑ = 1 := by rw [← ofReal_norm, norm_I, ENNReal.ofReal_one]
  have i2 : ‖(1 / 2 : ℂ)‖ₑ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; congr 1; simp
  have t1 : eLpNorm (tp c + I • tp (J c) + fun _ => c 0) p m ≤ (2 + A : ℝ≥0) * eLpNorm (tp c) p m := by
    refine (eLpNorm_add_le h1).trans ((add_le_add (eLpNorm_add_le h1) le_rfl).trans ?_)
    rw [eLpNorm_const_smul, i1, one_mul]
    have c0 : eLpNorm (fun _ : Circle => c 0) p m ≤ eLpNorm (tp c) p m := by
      rw [eLpNorm_const _ p0 (NeZero.ne m)]
      simpa using mean_le c h1
    refine (add_le_add (add_le_add le_rfl (h c)) c0).trans_eq ?_
    push_cast; ring
  rw [e, eLpNorm_const_smul, i2]
  refine (mul_le_mul_right t1 _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.coe_mul]
  congr 2
  ring

/-- Multiplication by `ζ^k`. -/
def sh (k : ℤ) (c : V) : V := c.equivMapDomain (Equiv.addRight k)

lemma sh_apply (k : ℤ) (c : V) (n : ℤ) : sh k c n = c (n - k) := by
  simp [sh, Finsupp.equivMapDomain_apply, sub_eq_add_neg]

lemma tp_sh (k : ℤ) (c : V) (ζ : Circle) : tp (sh k c) ζ = (ζ : ℂ) ^ k * tp c ζ := by
  induction c using Finsupp.induction_linear with
  | zero => have : sh k 0 = 0 := by ext; simp [sh_apply]
            simp [this]
  | add f g hf hg =>
    have : sh k (f + g) = sh k f + sh k g := by ext; simp [sh_apply]
    rw [this, map_add, map_add, Pi.add_apply, Pi.add_apply, hf, hg, mul_add]
  | single n a =>
    have : sh k (Finsupp.single n a) = Finsupp.single (n + k) a := by
      ext l
      have : (l - k = n) = (l = n + k) := propext (by omega)
      simp only [sh_apply, Finsupp.single_apply, this]
    rw [this, tp_single, tp_single, zpow_add₀ (Circle.coe_ne_zero ζ)]
    ring

lemma sh_norm (k : ℤ) (c : V) : eLpNorm (tp (sh k c)) p m = eLpNorm (tp c) p m :=
  eLpNorm_congr_norm_ae (tp_cont _).aestronglyMeasurable (tp_cont _).aestronglyMeasurable
    (ae_of_all _ fun ζ => by rw [tp_sh]; simp)

/-- `S_N u`, by the formula of the fourth step. -/
def cut (N : ℕ) (c : V) : V := sh (-N) (Pr (sh N c)) - sh (N + 1) (Pr (sh (-N - 1) c))

lemma cut_apply (N : ℕ) (c : V) (n : ℤ) : cut N c n = if n ∈ Finset.Icc (-N : ℤ) N then c n else 0 := by
  have e1 : n - -(N : ℤ) - N = n := by ring
  have e2 : n - ((N : ℤ) + 1) - (-N - 1) = n := by ring
  simp only [cut, sub_apply, sh_apply, Pr_apply, e1, e2, Finset.mem_Icc]
  split_ifs <;> first | omega | simp

lemma cut_le (h1 : 1 ≤ p) (h : Bd p A) (N : ℕ) (c : V) :
    eLpNorm (tp (cut N c)) p m ≤ (2 + A : ℝ≥0) * eLpNorm (tp c) p m := by
  rw [cut, map_sub]
  refine (eLpNorm_sub_le h1).trans ?_
  rw [sh_norm, sh_norm]
  refine (add_le_add (Pr_le h1 h _) (Pr_le h1 h _)).trans_eq ?_
  rw [sh_norm, sh_norm, ← add_mul, ← ENNReal.coe_add]
  congr 2
  ring

/-- The partial sum `S_N g`. -/
def Sum (N : ℕ) (g : Circle → ℂ) (ζ : Circle) : ℂ :=
  ∑ n ∈ Finset.Icc (-N : ℤ) N, coeff g n * (ζ : ℂ) ^ n

lemma coeff_tp (c : V) (n : ℤ) : coeff (tp c) n = c n := by
  have := mean_tp (sh (-n) c)
  rw [sh_apply, zero_sub, neg_neg] at this
  rw [← this, coeff]
  exact integral_congr_ae (ae_of_all _ fun ζ => by simp only [tp_sh]; ring)

lemma Sum_tp (N : ℕ) (c : V) : Sum N (tp c) = tp (cut N c) := by
  funext ζ
  rw [tp_apply, Finsupp.sum_of_support_subset (s := Finset.Icc (-N : ℤ) N)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [coeff_tp, cut_apply, ite_eq_left hn]
  · intro n hn
    by_contra h
    exact Finsupp.mem_support_iff.mp hn (by rw [cut_apply, ite_eq_right h])
  · simp

lemma coeff_sub {g k : Circle → ℂ} (hg : Integrable g m) (hk : Integrable k m) (n : ℤ) :
    coeff (g - k) n = coeff g n - coeff k n := by
  have i {f : Circle → ℂ} (hf : Integrable f m) : Integrable (fun ζ : Circle => f ζ * (ζ : ℂ) ^ (-n)) m :=
    hf.mul_bdd (c := 1) (Series.cont_zpow (-n)).aestronglyMeasurable
      (ae_of_all _ fun ζ => (Series.norm_zpow ζ _).le)
  rw [coeff, coeff, coeff, ← integral_sub (i hg) (i hk)]
  exact integral_congr_ae (ae_of_all _ fun ζ => by simp only [Pi.sub_apply]; ring)

lemma Sum_sub {g k : Circle → ℂ} (hg : Integrable g m) (hk : Integrable k m) (N : ℕ) :
    Sum N (g - k) = Sum N g - Sum N k := by
  funext ζ
  simp only [Sum, Pi.sub_apply, coeff_sub hg hk, sub_mul, Finset.sum_sub_distrib]

lemma Sum_cont (N : ℕ) (g : Circle → ℂ) : Continuous (Sum N g) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (Series.cont_zpow n)

/-- For a fixed `N` the map `S_N` is continuous. -/
lemma Sum_crude (h1 : 1 ≤ p) (N : ℕ) (g : Circle → ℂ) :
    eLpNorm (Sum N g) p m ≤ (2 * N + 1 : ℕ) * eLpNorm g p m := by
  have p0 : p ≠ 0 := (zero_lt_one.trans_le h1).ne'
  have one (n : ℤ) : ‖coeff g n‖ₑ ≤ eLpNorm g p m := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have e : ∫⁻ ζ : Circle, ‖g ζ * (ζ : ℂ) ^ (-n)‖ₑ ∂m = ∫⁻ ζ, ‖g ζ‖ₑ ∂m :=
      lintegral_congr fun ζ => by
        rw [← ofReal_norm, ← ofReal_norm, norm_mul, Series.norm_zpow, mul_one]
    rw [e]
    exact lintegral_eNorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le h1)
  have sup (ζ : Circle) : ‖Sum N g ζ‖ₑ ≤ (2 * N + 1 : ℕ) * eLpNorm g p m := by
    refine (eNorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (eLpNorm g p m) fun n _ => ?_).trans_eq ?_)
    · rw [← ofReal_norm, norm_mul, Series.norm_zpow, mul_one, ofReal_norm]; exact one n
    · rw [nsmul_eq_mul, Int.card_Icc]; congr 2; omega
  refine (eLpNorm_le_of_ae_eNorm_bound (Sum_cont N g).aestronglyMeasurable (ae_of_all _ sup)).trans ?_
  simp

/-- `‖S_N g‖ ≤ (2 + A) ‖g‖`. -/
lemma Sum_le (h1 : 1 ≤ p) (hp : p ≠ ∞) (h : Bd p A) (N : ℕ) {g : Circle → ℂ} (hg : MemLp g p m) :
    eLpNorm (Sum N g) p m ≤ (2 + A : ℝ≥0) * eLpNorm g p m := by
  let B : ℝ≥0∞ := (2 + A : ℝ≥0)
  let K : ℝ≥0∞ := (2 * N + 1 : ℕ)
  have key : ∀ ε : ℝ≥0∞, ε ≠ 0 → eLpNorm (Sum N g) p m ≤ K * ε + B * (eLpNorm g p m + ε) := by
    intro ε hε
    obtain ⟨c,hc⟩ := dense h1 hp hg hε
    have e : Sum N g = Sum N (g - tp c) + tp (cut N c) := by
      rw [Sum_sub (hg.integrable h1) (cont_int (tp_cont c)), Sum_tp, sub_add_cancel]
    have e' : tp c = g - (g - tp c) := by simp
    rw [e]
    refine (eLpNorm_add_le h1).trans (add_le_add ((Sum_crude h1 N _).trans (mul_le_mul_right hc _))
      ((cut_le h1 h N c).trans (mul_le_mul_right ?_ _)))
    conv_lhs => rw [e']
    exact (eLpNorm_sub_le h1).trans (add_le_add_right hc _)
  have i : Tendsto (fun ε : ℝ≥0∞ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim : Tendsto (fun ε : ℝ≥0∞ => K * ε + B * (eLpNorm g p m + ε)) (𝓝[>] 0)
      (𝓝 (K * 0 + B * (eLpNorm g p m + 0))) :=
    (ENNReal.Tendsto.const_mul i (Or.inr (ENNReal.natCast_ne_top _))).add
      (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add i) (Or.inr (by simp [B])))
  have := ge_of_tendsto lim (by
    filter_upwards [self_mem_nhdsWithin] with ε hε using key ε (ne_of_gt hε))
  rwa [mul_zero, zero_add, add_zero] at this

/-- Step 4: part (b). -/
lemma converge (h1 : 1 ≤ p) (hp : p ≠ ∞) (h : Bd p A) {g : Circle → ℂ} (hg : MemLp g p m) :
    Tendsto (fun N : ℕ => eLpNorm (Sum N g - g) p m) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let B : ℝ≥0∞ := (3 + A : ℝ≥0)
  have B0 : B ≠ 0 := by simp [B]
  obtain ⟨c,hc⟩ := dense h1 hp hg (ENNReal.div_pos hε.ne' (by simp [B] : B ≠ ∞)).ne'
  obtain ⟨M,hM⟩ := c.support.finite_toSet.image Int.natAbs |>.bddAbove
  filter_upwards [eventually_ge_atTop M] with N hN
  have fix : cut N c = c := by
    ext n
    rw [cut_apply]
    split_ifs with hn
    · rfl
    · by_contra hne
      have : n.natAbs ≤ M := hM ⟨n, Finsupp.mem_support_iff.mpr (Ne.symm hne), rfl⟩
      exact hn (Finset.mem_Icc.mpr (by omega))
  have e : Sum N g - g = Sum N (g - tp c) - (g - tp c) := by
    rw [Sum_sub (hg.integrable h1) (cont_int (tp_cont c)), Sum_tp, fix]; abel
  rw [e]
  refine (eLpNorm_sub_le h1).trans ((add_le_add (Sum_le h1 hp h N (hg.sub (tp_memLp c p))) le_rfl).trans ?_)
  have : ((2 + A : ℝ≥0) : ℝ≥0∞) * eLpNorm (g - tp c) p m + eLpNorm (g - tp c) p m =
      B * eLpNorm (g - tp c) p m := by
    simp only [B]; push_cast; ring
  rw [this]
  exact (mul_le_mul_right hc _).trans ENNReal.mul_div_le

/-- The trigonometric polynomial `∑_{|n| ≤ N} c_n ζ^n`. -/
def trig (N : ℕ) (c : ℤ → ℂ) (ζ : Circle) : ℂ := ∑ n ∈ Finset.Icc (-N : ℤ) N, c n * (ζ : ℂ) ^ n

/-- Its conjugate function `-i ∑_{n>0} c_n ζ^n + i ∑_{n<0} c_n ζ^n`. -/
def tilde (N : ℕ) (c : ℤ → ℂ) (ζ : Circle) : ℂ :=
  -I * ∑ n ∈ Finset.Ioc (0 : ℤ) N, c n * (ζ : ℂ) ^ n + I * ∑ n ∈ Finset.Ico (-N : ℤ) 0, c n * (ζ : ℂ) ^ n

lemma trig_eq (N : ℕ) (c : ℤ → ℂ) :
    ∃ d : V, tp d = trig N c ∧ tp (J d) = tilde N c := by
  let d : V := ∑ n ∈ Finset.Icc (-N : ℤ) N, Finsupp.single n (c n)
  refine ⟨d, ?_, ?_⟩
  · funext ζ
    simp only [d, map_sum, Finset.sum_apply, tp_single, trig]
  · funext ζ
    simp only [d, map_sum, Finset.sum_apply, J_single, tp_single, tilde, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun n : ℤ => 0 < n)]
    congr 1
    · have : (Finset.Icc (-N : ℤ) N).filter (fun n => 0 < n) = Finset.Ioc 0 (N : ℤ) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [this]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [s, ite_eq_left (Finset.mem_Ioc.mp hn).1]; ring
    · have sub : Finset.Ico (-N : ℤ) 0 ⊆ (Finset.Icc (-N : ℤ) N).filter (fun n => ¬ 0 < n) := by
        intro n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [← Finset.sum_subset sub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have := (Finset.mem_Ico.mp hn).2
        rw [s, ite_eq_right this.not_gt, ite_eq_left this]; ring
      · intro n h1 h2
        have : n = 0 := by
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
        simp [this, s]

/-- ana.hardy.conjugate.proof, parts (a) and (b). -/
theorem conjugate (p : ℝ≥0∞) (h1 : 1 < p) (hp : p < ∞) :
    (∃ A : ℝ≥0, ∀ (N : ℕ) (c : ℤ → ℂ), eLpNorm (tilde N c) p m ≤ A * eLpNorm (trig N c) p m) ∧
    ∀ g : Circle → ℂ, MemLp g p m →
      Tendsto (fun N : ℕ => eLpNorm (fun ζ => trig N (coeff g) ζ - g ζ) p m) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := all h1 hp.ne
  refine ⟨⟨A, fun N c => ?_⟩, fun g hg => converge h1.le hp.ne hA hg⟩
  obtain ⟨d,e1,e2⟩ := trig_eq N c
  rw [← e1, ← e2]
  exact hA d

end
end Arche.Lessons.HardySpaces.Conjugate

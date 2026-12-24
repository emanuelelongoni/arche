import Arche.Lessons.Wavelets.BalianLowBox

open MeasureTheory Filter Real Set
open scoped Real Topology ComplexConjugate

namespace Arche.Lessons.Wavelets.BalianLow

noncomputable section
open Complex (I)
open Arche.Lessons.Wavelets.Derivative Arche.Lessons.Wavelets.Uncertainty
open Arche.Lessons.Wavelets.BalianLowBox

/-- Integration by parts on the whole line for functions that vanish at infinity. -/
lemma parts_line {u u' v v' : ℝ → ℂ} (hu : Primitive u u') (hv : Primitive v v')
    (i1 : Integrable fun x => u' x * v x) (i2 : Integrable fun x => u x * v' x)
    (z : Tendsto (fun x => u x * v x) (cocompact ℝ) (𝓝 0)) :
    (∫ x, u x * v' x) = -∫ x, u' x * v x := by
  have lim := intervalIntegral_tendsto_integral (i1.add i2) tendsto_neg_atTop_atBot tendsto_id
  have z1 := z.mono_left atTop_le_cocompact
  have z2 := (z.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot
  have e : (∫ x, u' x * v x + u x * v' x) = 0 := by
    refine tendsto_nhds_unique lim (((z1.sub z2).congr' ?_).trans (by simp))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact (hu.mul hv).2 (-r) r (by linarith)
  rw [integral_add i1 i2] at e
  linear_combination e

lemma ip {u v : ℝ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable fun x => u x * conj (v x) := hu.integrable_mul hv.star

section
variable {g k : ℝ → ℂ} (hg : MemLp g 2 volume)

lemma osc_int (m n : ℤ) (t : ℝ) :
    Complex.exp (2 * π * I * m * (t + n : ℝ)) = Complex.exp (2 * π * I * m * t) := by
  rw [show (2 * π * I * m * (t + n : ℝ) : ℂ) = 2 * π * I * m * t + (m * n : ℤ) * (2 * π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma osc_conj (m : ℤ) (t : ℝ) :
    conj (Complex.exp (2 * π * I * m * t)) = Complex.exp (2 * π * I * (-m : ℤ) * t) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  push_cast; ring

/-- The substitution `x = t + n` in a product with `g_{m,n}`. -/
lemma substitute (u : ℝ → ℂ) (m n : ℤ) :
    (∫ x, u x * conj (gab g (m,n) x)) =
      ∫ t, u (t + n) * Complex.exp (2 * π * I * (-m : ℤ) * t) * conj (g t) := by
  rw [← integral_add_right_eq_self _ (n:ℝ)]
  congr 1; funext t
  simp only [gab]
  rw [osc_int, map_mul, osc_conj, add_sub_cancel_right]
  ring

include hg in
/-- Orthogonality to `g = g_{0,0}` as integrals. -/
lemma perp (ho : Orthonormal ℂ (vec hg)) {p : ℤ × ℤ} (hp : p ≠ 0) :
    (∫ x, gab g p x * conj (g x)) = 0 := by
  have h := ho.2 (show (0 : ℤ × ℤ) ≠ p from hp.symm)
  replace h : inner ℂ (vec hg 0) (vec hg p) = 0 := h
  rw [inner_vec] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [(gab_memLp hg p).coeFn_toLp] with x e
  rw [show vec hg p x = _ from e]
  simp [gab]

include hg in
/-- Step 2, the first product. -/
lemma position (ho : Orthonormal ℂ (vec hg))
    (hp : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 volume) (m n : ℤ) :
    (∫ x : ℝ, (x : ℂ) * g x * conj (gab g (m,n) x)) =
      ∫ x : ℝ, gab g (-m,-n) x * conj ((x : ℂ) * g x) := by
  rw [substitute]
  have e (t : ℝ) : ((t + n : ℝ) : ℂ) * g (t + n) * Complex.exp (2 * π * I * (-m : ℤ) * t) *
      conj (g t) = gab g (-m,-n) t * conj ((t : ℂ) * g t) + n * (gab g (-m,-n) t * conj (g t)) := by
    simp only [gab, map_mul, Complex.conj_ofReal]
    push_cast
    rw [sub_neg_eq_add]
    ring
  simp only [e]
  have q := gab_memLp hg (-m,-n)
  rw [integral_add (ip q hp) ((ip q hg).const_mul _),
    integral_const_mul]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [perp hg ho (by simp [hn]), mul_zero, add_zero]

include hg in
/-- Step 2, the second product: integrate by parts. -/
lemma momentum (ho : Orthonormal ℂ (vec hg)) (p : Primitive g k) (hk : MemLp k 2 volume)
    (z : Tendsto g (cocompact ℝ) (𝓝 0)) (m n : ℤ) :
    (∫ x : ℝ, gab g (m,n) x * conj (k x)) = -∫ x : ℝ, k x * conj (gab g (-m,-n) x) := by
  let c : ℂ := 2 * π * I * m
  have po : Primitive (fun x : ℝ => Complex.exp (c * x)) (fun x => c * Complex.exp (c * x)) := by
    refine primitive_of_deriv (fun x => ?_) (by fun_prop)
    have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp
    simpa [mul_comm] using h
  have hks : MemLp (fun x => k (x - n)) 2 volume :=
    hk.comp_measurePreserving (measurePreserving_sub_right volume (n : ℝ))
  have ps : Primitive (fun x => g (x - n)) (fun x => k (x - n)) := by
    refine ⟨hks.locallyIntegrable (by norm_num), fun x y l => ?_⟩
    rw [intervalIntegral.integral_comp_sub_right (fun t => k t) (n:ℝ)]
    exact p.2 _ _ (by linarith)
  have q := gab_memLp hg (m,n)
  have qk := gab_memLp hk (m,n)
  have i1 := (ip q hg).const_mul c
  have i2 := ip qk hg
  have e (x : ℝ) : (c * Complex.exp (c * x) * g (x - n) + Complex.exp (c * x) * k (x - n)) *
      conj (g x) = c * (gab g (m,n) x * conj (g x)) + gab k (m,n) x * conj (g x) := by
    simp only [gab, c]; ring
  have lim : Tendsto (fun x : ℝ => (Complex.exp (c * x) * g (x - n)) * conj (g x))
      (cocompact ℝ) (𝓝 0) := by
    let G : ZeroAtInftyContinuousMap ℝ ℂ := ⟨⟨g, p.continuous⟩, z⟩
    let C := ‖G.toBCF‖
    have hC (x : ℝ) : ‖g x‖ ≤ C := G.toBCF.norm_coe_le_norm x
    refine squeeze_zero_norm (a := fun x => C * ‖g x‖) (fun x => ?_) ?_
    · rw [norm_mul, norm_mul, osc_norm, one_mul, RCLike.norm_conj]
      gcongr
      exact hC _
    · simpa using z.norm.const_mul C
  have h := parts_line (po.mul ps) p.star
    ((i1.add i2).congr (Eventually.of_forall fun x => (e x).symm))
    (ip q hk) lim
  rw [show (∫ x : ℝ, gab g (m,n) x * conj (k x)) = _ from h]
  simp only [e]
  rw [integral_add i1 i2, integral_const_mul]
  have zero : c * (∫ x, gab g (m,n) x * conj (g x)) = 0 := by
    by_cases hm : m = 0
    · simp [c, hm]
    · rw [perp hg ho (by simp [hm]), mul_zero]
  rw [zero, zero_add, substitute (g := g) k (-m) (-n)]
  congr 1
  apply congrArg
  funext t
  simp only [gab, neg_neg]
  push_cast
  rw [← sub_eq_add_neg]
  ring

end

lemma vec_congr {g g' : ℝ → ℂ} (hg : MemLp g 2 volume) (hg' : MemLp g' 2 volume)
    (ae : g' =ᵐ[volume] g) : vec hg = vec hg' := by
  funext p
  apply Lp.ext
  filter_upwards [(gab_memLp hg p).coeFn_toLp, (gab_memLp hg' p).coeFn_toLp,
    (measurePreserving_sub_right volume (p.2 : ℝ)).quasiMeasurePreserving.ae ae] with x h1 h2 h3
  rw [show vec hg p x = _ from h1, show vec hg' p x = _ from h2, gab, gab, h3]

/-- Step 3 for the continuous representative. -/
lemma contradiction {g k : ℝ → ℂ} (hg : MemLp g 2 volume) (ho : Orthonormal ℂ (vec hg))
    (hd : ⊤ ≤ (Submodule.span ℂ (Set.range (vec hg))).topologicalClosure)
    (hx : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 volume)
    (p : Primitive g k) (hk : MemLp k 2 volume) (z : Tendsto g (cocompact ℝ) (𝓝 0)) : False := by
  let b := HilbertBasis.mk ho hd
  have hb (q : ℤ × ℤ) : b q = vec hg q := congrFun (HilbertBasis.coe_mk ho hd) q
  let P := hx.toLp _
  let K := hk.toLp _
  have c1 (q : ℤ × ℤ) : inner ℂ (b q) P = inner ℂ P (b (-q)) := by
    rw [← inner_conj_symm P, hb, hb, inner_vec, inner_vec, ← integral_conj]
    trans ∫ x : ℝ, (x : ℂ) * g x * conj (gab g q x)
    · exact integral_congr_ae (by filter_upwards [hx.coeFn_toLp] with x h; rw [h])
    · refine (position hg ho hx q.1 q.2).trans (integral_congr_ae ?_)
      filter_upwards [hx.coeFn_toLp] with x h
      rw [h, map_mul (starRingEnd ℂ) ((x : ℂ) * g x), Complex.conj_conj, mul_comm]
      rfl
  have c2 (q : ℤ × ℤ) : inner ℂ K (b q) = -inner ℂ (b (-q)) K := by
    rw [← inner_conj_symm K, hb, hb, inner_vec, inner_vec, ← integral_conj]
    trans ∫ x : ℝ, gab g q x * conj (k x)
    · refine integral_congr_ae ?_
      filter_upwards [hk.coeFn_toLp] with x h
      rw [h, map_mul, Complex.conj_conj, mul_comm]
    · refine (momentum hg ho p hk z q.1 q.2).trans (congrArg _ (integral_congr_ae ?_))
      filter_upwards [hk.coeFn_toLp] with x h
      rw [h]
      rfl
  have s1 := b.hasSum_inner_mul_inner K P
  have s2 := ((Equiv.neg (ℤ × ℤ)).hasSum_iff.mpr (b.hasSum_inner_mul_inner P K)).neg
  have sym : inner ℂ K P = -inner ℂ P K := by
    refine s1.unique (s2.congr_fun ?_)
    intro q
    simp only [Function.comp_apply, Equiv.neg_apply]
    rw [c1, c2]; ring
  have re0 : (inner ℂ K P).re = 0 := by
    have h := congrArg Complex.re sym
    rw [← inner_conj_symm P K, Complex.neg_re, Complex.conj_re] at h
    linarith
  have e : inner ℂ K P = ∫ x : ℝ, (x : ℂ) * g x * conj (k x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hx.coeFn_toLp, hk.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply]
  have h := parts p hg hx hk
  rw [← e, re0, mul_zero] at h
  have one := ho.1 (0,0)
  have : ‖vec hg (0,0)‖^2 = ∫ x, ‖g x‖^2 := by
    rw [vec, sq_norm_toLp]
    congr 1; funext x; simp [gab]
  rw [one, h] at this
  norm_num at this

/-- ana.wavelets.balian-low.proof. (a) The box gives an orthonormal basis; (b) if the family is an
orthonormal basis, then one of the two integrals is infinite. -/
theorem balianLow :
    (Orthonormal ℂ (vec window2) ∧
      ⊤ ≤ (Submodule.span ℂ (Set.range (vec window2))).topologicalClosure) ∧
    ∀ (g : ℝ → ℂ) (hg : MemLp g 2 volume), Orthonormal ℂ (vec hg) →
      ⊤ ≤ (Submodule.span ℂ (Set.range (vec hg))).topologicalClosure →
      (¬ (MemLp (fun x : ℝ => (x : ℂ) * g x) 2 volume ∧
          MemLp (fun ξ : ℝ => (ξ : ℂ) * hat hg ξ) 2 volume)) ∧
      ((∫⁻ x : ℝ, ENNReal.ofReal (x^2 * ‖g x‖^2)) = ⊤ ∨
        (∫⁻ ξ : ℝ, ENNReal.ofReal (ξ^2 * ‖hat hg ξ‖^2)) = ⊤) := by
  refine ⟨box, fun g hg ho hd => ?_⟩
  have i1 := memLp_mul_iff hg.aestronglyMeasurable 0
  have i2 := memLp_mul_iff (hat_memLp hg).aestronglyMeasurable 0
  simp only [sub_zero] at i1 i2
  have main : ¬ (MemLp (fun x : ℝ => (x : ℂ) * g x) 2 volume ∧
      MemLp (fun ξ : ℝ => (ξ : ℂ) * hat hg ξ) 2 volume) := by
    rintro ⟨hx, hy⟩
    obtain ⟨g₀, k, _, ae, k2, inc, _, z⟩ := derivative g hg (i2.mp hy)
    have hg₀ : MemLp g₀ 2 volume := hg.ae_eq ae.symm
    rw [vec_congr hg hg₀ ae] at ho hd
    exact contradiction hg₀ ho hd (hx.ae_eq (by filter_upwards [ae] with x h; rw [h]))
      ⟨k2.locallyIntegrable (by norm_num), inc⟩ k2 z
  refine ⟨main, ?_⟩
  by_contra hn
  rw [not_or] at hn
  exact main ⟨i1.mpr (lt_top_iff_ne_top.mpr hn.1), i2.mpr (lt_top_iff_ne_top.mpr hn.2)⟩

end
end Arche.Lessons.Wavelets.BalianLow

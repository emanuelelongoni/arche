import Arche.Lessons.Wavelets.DualWindow

/-! The theorem of Balian and Low for frames: `ana.wavelets.balian-low-frames.proof`. Steps 1 and 2
are in `DualSection.lean` and `DualWindow.lean`. Here `t` is the dual window. -/

open MeasureTheory Filter Real Set
open scoped Real Topology ComplexConjugate

namespace Arche.Lessons.Wavelets.BalianLowFrames

noncomputable section
open Complex (I)
open Arche.Lessons.Wavelets.Derivative Arche.Lessons.Wavelets.Uncertainty
open Arche.Lessons.Wavelets.BalianLowBox Arche.Lessons.Wavelets.Frames
open Arche.Lessons.Wavelets.BalianLow (ip parts_line substitute vec_congr)
open Arche.Lessons.Wavelets.ZakIsometry Arche.Lessons.Wavelets.ZakFrames

/-- What the window `g` and the dual window `t` satisfy: `⟨g_{m,n},t_{m',n'}⟩` is one or zero, and
each function is expanded in the frame. -/
structure Dual {g t : ℝ → ℂ} (hg : MemLp g 2 volume) (ht : MemLp t 2 volume) : Prop where
  bi : ∀ q q' : ℤ × ℤ, inner ℂ (vec ht q') (vec hg q) = if q = q' then 1 else 0
  expand : ∀ x : L2, HasSum (fun q => inner ℂ (vec ht q) x • vec hg q) x

section
variable {g t k l : ℝ → ℂ} {hg : MemLp g 2 volume} {ht : MemLp t 2 volume} (d : Dual hg ht)
include d

/-- Biorthogonality to `t = t_{0,0}` as integrals. -/
lemma perp (q : ℤ × ℤ) : (∫ x, gab g q x * conj (t x)) = if q = 0 then 1 else 0 := by
  rw [← d.bi q 0, inner_vec]
  apply integral_congr_ae
  filter_upwards [(gab_memLp hg q).coeFn_toLp] with x e
  rw [show vec hg q x = _ from e]
  simp [gab]

/-- Equation (1), the first product: substitute `x = s + n`. -/
lemma position (hp : MemLp (fun x : ℝ => (x : ℂ) * t x) 2 volume) (m n : ℤ) :
    (∫ x : ℝ, (x : ℂ) * g x * conj (gab t (m,n) x)) =
      ∫ x : ℝ, gab g (-m,-n) x * conj ((x : ℂ) * t x) := by
  rw [substitute]
  have e (s : ℝ) : ((s + n : ℝ) : ℂ) * g (s + n) * Complex.exp (2 * π * I * (-m : ℤ) * s) *
      conj (t s) = gab g (-m,-n) s * conj ((s : ℂ) * t s) + n * (gab g (-m,-n) s * conj (t s)) := by
    simp only [gab, map_mul, Complex.conj_ofReal]
    push_cast
    rw [sub_neg_eq_add]
    ring
  simp only [e]
  have q := gab_memLp hg (-m,-n)
  rw [integral_add (ip q hp) ((ip q ht).const_mul _), integral_const_mul, perp d]
  by_cases hn : n = 0
  · simp [hn]
  · rw [ite_eq_right (by simp [hn]), mul_zero, add_zero]

/-- Equation (1), the second product: integrate by parts. -/
lemma momentum (pg : Primitive g k) (hk : MemLp k 2 volume) (zg : Tendsto g (cocompact ℝ) (𝓝 0))
    (pt : Primitive t l) (hl : MemLp l 2 volume) (zt : Tendsto t (cocompact ℝ) (𝓝 0)) (m n : ℤ) :
    (∫ x : ℝ, gab g (m,n) x * conj (l x)) = -∫ x : ℝ, k x * conj (gab t (-m,-n) x) := by
  let c : ℂ := 2 * π * I * m
  have po : Primitive (fun x : ℝ => Complex.exp (c * x)) (fun x => c * Complex.exp (c * x)) := by
    refine primitive_of_deriv (fun x => ?_) (by fun_prop)
    exact (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp).congr_deriv (by simp [mul_comm])
  have ps : Primitive (fun x => g (x - n)) (fun x => k (x - n)) := by
    refine ⟨(hk.comp_measurePreserving
      (measurePreserving_sub_right volume (n : ℝ))).locallyIntegrable (by norm_num), fun x y le => ?_⟩
    rw [intervalIntegral.integral_comp_sub_right (fun s => k s) (n:ℝ)]
    exact pg.2 _ _ (by linarith)
  have q := gab_memLp hg (m,n)
  have i1 := (ip q ht).const_mul c
  have i2 := ip (gab_memLp hk (m,n)) ht
  have e (x : ℝ) : (c * Complex.exp (c * x) * g (x - n) + Complex.exp (c * x) * k (x - n)) *
      conj (t x) = c * (gab g (m,n) x * conj (t x)) + gab k (m,n) x * conj (t x) := by
    simp only [gab, c]; ring
  have lim : Tendsto (fun x : ℝ => (Complex.exp (c * x) * g (x - n)) * conj (t x))
      (cocompact ℝ) (𝓝 0) := by
    let G : ZeroAtInftyContinuousMap ℝ ℂ := ⟨⟨g, pg.continuous⟩, zg⟩
    refine squeeze_zero_norm (a := fun x => ‖G.toBCF‖ * ‖t x‖) (fun x => ?_) ?_
    · rw [norm_mul, norm_mul, osc_norm, one_mul, RCLike.norm_conj]
      gcongr
      exact G.toBCF.norm_coe_le_norm _
    · simpa using zt.norm.const_mul ‖G.toBCF‖
  have h := parts_line (po.mul ps) pt.star
    ((i1.add i2).congr (Eventually.of_forall fun x => (e x).symm)) (ip q hl) lim
  rw [show (∫ x : ℝ, gab g (m,n) x * conj (l x)) = _ from h]
  simp only [e]
  have zero : c * (if ((m, n) : ℤ × ℤ) = 0 then (1:ℂ) else 0) = 0 := by
    by_cases hm : m = 0 <;> simp [c, hm]
  rw [integral_add i1 i2, integral_const_mul, perp d, zero, zero_add,
    substitute (g := t) k (-m) (-n)]
  congr 1
  apply congrArg
  funext s
  simp only [gab, neg_neg]
  push_cast
  rw [← sub_eq_add_neg]
  ring

end

/-- The integration by parts on `[-r,r]`: along a sequence the boundary terms tend to zero. -/
lemma boundary_parts {g t k l : ℝ → ℂ} (hg : MemLp g 2 volume) (ht : MemLp t 2 volume)
    (hk : MemLp k 2 volume) (hl : MemLp l 2 volume)
    (hx : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 volume)
    (hy : MemLp (fun x : ℝ => (x : ℂ) * t x) 2 volume) (pg : Primitive g k) (pt : Primitive t l) :
    (∫ x, g x * conj (t x)) + (∫ x : ℝ, k x * conj ((x : ℂ) * t x)) +
      (∫ x : ℝ, (x : ℂ) * g x * conj (l x)) = 0 := by
  have i0 := ip hg ht
  have i1 := ip hk hy
  have i2 := ip hx hl
  let D : ℝ → ℂ := fun x => g x * conj (t x) + k x * conj ((x : ℂ) * t x) + (x : ℂ) * g x * conj (l x)
  have iD : Integrable D := (i0.add i1).add i2
  let P : ℝ → ℂ := fun x => g x * conj (t x)
  have id : Primitive (fun x : ℝ => (x : ℂ)) (fun _ => 1) :=
    primitive_of_deriv (fun x => Complex.ofRealCLM.hasDerivAt) continuous_const
  have ibp (r : ℝ) (hr : 0 ≤ r) : (r : ℂ) * (P r + P (-r)) = ∫ x in (-r)..r, D x := by
    have h := (id.mul (pg.mul pt.star)).2 (-r) r (by linarith)
    have e : (fun x : ℝ => (1 : ℂ) * (g x * conj (t x)) +
        (x : ℂ) * (k x * conj (t x) + g x * conj (l x))) = D := by
      funext x; simp only [D, map_mul, Complex.conj_ofReal]; ring
    rw [show (∫ x in (-r)..r, ((1 : ℂ) * (g x * conj (t x)) +
        (x : ℂ) * (k x * conj (t x) + g x * conj (l x)))) = ∫ x in (-r)..r, D x by rw [e]] at h
    rw [← h]; simp only [P]; push_cast; ring
  have lim : Tendsto (fun r : ℝ => (r : ℂ) * (P r + P (-r))) atTop (𝓝 (∫ x, D x)) := by
    refine (intervalIntegral_tendsto_integral iD tendsto_neg_atTop_atBot tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr using (ibp r hr).symm
  -- the function with `|f|² = |g t̄|`
  let f : ℝ → ℂ := fun x => ((√‖P x‖ : ℝ) : ℂ)
  have fs (x : ℝ) : ‖f x‖^2 = ‖P x‖ := by
    simp only [f]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  have zero : (∫ x, D x) = 0 := by
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε he => ?_
    rw [zero_add]
    refine le_of_tendsto_of_frequently lim.norm ?_
    refine ((boundary (f := f) (by simpa only [fs] using i0.norm) he).and_eventually
      (eventually_ge_atTop (0:ℝ))).mono fun r hr => ?_
    have h := hr.1
    rw [fs, fs] at h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.2]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr.2).trans h
  rw [← zero, ← integral_add i0 i1]
  exact (integral_add (i0.add i1) i2).symm

/-- Step 3 for the continuous representatives. -/
lemma contradiction {g t k l : ℝ → ℂ} {hg : MemLp g 2 volume} {ht : MemLp t 2 volume}
    (d : Dual hg ht) (hx : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 volume)
    (hy : MemLp (fun x : ℝ => (x : ℂ) * t x) 2 volume)
    (pg : Primitive g k) (hk : MemLp k 2 volume) (zg : Tendsto g (cocompact ℝ) (𝓝 0))
    (pt : Primitive t l) (hl : MemLp l 2 volume) (zt : Tendsto t (cocompact ℝ) (𝓝 0)) : False := by
  let P := hx.toLp _
  let P' := hy.toLp _
  let K := hk.toLp _
  let L := hl.toLp _
  have int {u v : ℝ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
      inner ℂ (hu.toLp u) (hv.toLp v) = ∫ x, v x * conj (u x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply]
  have c1 (q : ℤ × ℤ) : inner ℂ (vec ht q) P = inner ℂ P' (vec hg (-q)) := by
    rw [vec, vec, int, int]; exact position d hy q.1 q.2
  have c2 (q : ℤ × ℤ) : inner ℂ L (vec hg q) = -inner ℂ (vec ht (-q)) K := by
    rw [vec, vec, int, int]; exact momentum d pg hk zg pt hl zt q.1 q.2
  -- expand `p` and `k` in the frame
  have s1 := (d.expand P).mapL (innerSL ℂ L)
  have s2 := ((Equiv.neg (ℤ × ℤ)).hasSum_iff.mpr ((d.expand K).mapL (innerSL ℂ P'))).neg
  simp only [innerSL_apply_apply, inner_smul_right] at s1 s2
  have sym : inner ℂ L P = -inner ℂ P' K := by
    refine s1.unique (s2.congr_fun fun q => ?_)
    simp only [Function.comp_apply, Equiv.neg_apply]
    rw [c1, c2]; ring
  have b := boundary_parts hg ht hk hl hx hy pg pt
  rw [← int hy hk, ← int hl hx] at b
  have one := perp d 0
  rw [ite_eq_left rfl] at one
  have e : (∫ x, gab g 0 x * conj (t x)) = ∫ x, g x * conj (t x) := by
    congr 1; funext x; simp [gab]
  rw [e] at one
  rw [one, show inner ℂ (hl.toLp _) (hx.toLp _) = _ from sym] at b
  have : (1:ℂ) = 0 := by linear_combination b
  exact one_ne_zero this

/-- ana.wavelets.balian-low-frames.proof. If the `g_{m,n}` are a frame, one of the two integrals is
infinite. -/
theorem balianLowFrames (g : ℝ → ℂ) (hg : MemLp g 2 volume) (A B : ℝ)
    (h : IsFrame ℂ (vec hg) A B) :
    (¬ (MemLp (fun x : ℝ => (x : ℂ) * g x) 2 volume ∧
        MemLp (fun ξ : ℝ => (ξ : ℂ) * hat hg ξ) 2 volume)) ∧
    ((∫⁻ x : ℝ, ENNReal.ofReal (x^2 * ‖g x‖^2)) = ⊤ ∨
      (∫⁻ ξ : ℝ, ENNReal.ofReal (ξ^2 * ‖hat hg ξ‖^2)) = ⊤) := by
  have mom {f : ℝ → ℂ} (hf : MemLp f 2 volume) : MemLp (fun x : ℝ => (x:ℂ) * f x) 2 volume ↔
      (∫⁻ x, ENNReal.ofReal (x^2 * ‖f x‖^2)) < ⊤ := by
    simpa only [sub_zero] using memLp_mul_iff hf.aestronglyMeasurable 0
  have main : ¬ (MemLp (fun x : ℝ => (x : ℂ) * g x) 2 volume ∧
      MemLp (fun ξ : ℝ => (ξ : ℂ) * hat hg ξ) 2 volume) := by
    rintro ⟨hx, hy⟩
    -- the dual window
    let u : L2 := Z.symm ((inv_mem hg h).toLp _)
    have hu : MemLp u 2 volume := Lp.memLp u
    have e : Z (hu.toLp u) =ᵐ[Q] fun r => 1 / conj (G hg r) := by
      rw [Lp.toLp_coeFn, LinearIsometryEquiv.apply_symm_apply]
      exact (inv_mem hg h).coeFn_toLp
    have ux := DualWindow.time hg h hu e hx
    have uy := DualWindow.frequency hg h hu e hy
    have bi := biorthogonal hg h hu e
    have ex := fun x => (expand h (dual_window hg h hu e) x).1
    -- continuous representatives
    obtain ⟨g₀, k, _, ag, k2, ik, _, zg⟩ := derivative g hg ((mom (hat_memLp hg)).mp hy)
    obtain ⟨t₀, l, _, au, l2, il, _, zt⟩ := derivative u hu ((mom (hat_memLp hu)).mp uy)
    have hg₀ : MemLp g₀ 2 volume := hg.ae_eq ag.symm
    have ht₀ : MemLp t₀ 2 volume := hu.ae_eq au.symm
    have d : Dual hg₀ ht₀ := by
      rw [vec_congr hg hg₀ ag, vec_congr hu ht₀ au] at bi ex
      exact ⟨bi, ex⟩
    exact contradiction d (hx.ae_eq (by filter_upwards [ag] with x h; rw [h]))
      (ux.ae_eq (by filter_upwards [au] with x h; rw [h]))
      ⟨k2.locallyIntegrable (by norm_num), ik⟩ k2 zg ⟨l2.locallyIntegrable (by norm_num), il⟩ l2 zt
  refine ⟨main, ?_⟩
  by_contra hn
  rw [not_or] at hn
  exact main ⟨(mom hg).mpr (lt_top_iff_ne_top.mpr hn.1),
    (mom (hat_memLp hg)).mpr (lt_top_iff_ne_top.mpr hn.2)⟩

end
end Arche.Lessons.Wavelets.BalianLowFrames

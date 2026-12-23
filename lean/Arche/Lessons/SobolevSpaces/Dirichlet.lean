import Arche.Lessons.SobolevSpaces.Rellich
import Arche.Lessons.SobolevSpaces.Poincare
import Arche.Lessons.HilbertSpaces.LaxMilgram
import Arche.Lessons.HilbertSpaces.Spectral

/-!
The Dirichlet problem: the weak solution as the state of least energy, and the eigenfunctions.
-/

namespace Arche.Lessons.SobolevSpaces.Dirichlet
open MeasureTheory Filter Topology Set
open Arche.Lessons.SobolevSpaces.Basic Arche.Lessons.SobolevSpaces.Shared
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

variable {n m : ℕ} {U : Set (E n)}

/-- The Laplace operator. -/
noncomputable def lap (φ : E n → ℝ) (x : E n) : ℝ := ∑ i, partial' i (partial' i φ) x

/-- `E(u) = ½ ∫|∇u|² - ∫ F u`, for `u` with the weak gradient `g`. -/
noncomputable def energy (U : Set (E n)) (F u : E n → ℝ) (g : E n → E n) : ℝ :=
  1 / 2 * (∫ x in U, ‖g x‖ ^ 2) - ∫ x in U, F x * u x

/-- `E` is least at `u` among all functions of `H¹₀(U)`. -/
def Least (U : Set (E n)) (F u : E n → ℝ) (g : E n → E n) : Prop :=
  ∀ w k, HasGrad0 U 2 w k → energy U F u g ≤ energy U F w k

/-- `∫ ∇u·∇v = ∫ F v` for all `v ∈ H¹₀(U)`. -/
def WeakEq (U : Set (E n)) (F : E n → ℝ) (g : E n → E n) : Prop :=
  ∀ v k, HasGrad0 U 2 v k → ∫ x in U, ⟪g x, k x⟫ = ∫ x in U, F x * v x

/-- `-Δu = F` as distributions on `U`. -/
def Distr (U : Set (E n)) (F u : E n → ℝ) : Prop :=
  ∀ φ, IsTest U φ → - ∫ x in U, u x * lap φ x = ∫ x in U, F x * φ x

/-! ### The Hilbert space `H¹₀(U)` -/

/-- Pairs `(f, g)` of classes of square integrable functions, with the inner product
`∫ f f' + ∫ g·g'`. -/
abbrev Pairs (U : Set (E n)) :=
  WithLp 2 (Lp ℝ 2 (volume.restrict U) × Lp (E n) 2 (volume.restrict U))

/-- The test functions with their gradients. -/
noncomputable def tests (U : Set (E n)) : Submodule ℝ (Pairs U) where
  carrier := {u | ∃ φ, IsTest U φ ∧ u.fst =ᵐ[volume.restrict U] φ ∧ u.snd =ᵐ[volume.restrict U] ∇ φ}
  zero_mem' := ⟨0, isTest_zero.1, Lp.coeFn_zero _ _ _, by
    rw [(isTest_zero (U := U)).2]; exact Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro u v ⟨φ, h, a, b⟩ ⟨ψ, k, c, d⟩
    have e := Shared.IsTest.add_smul h k 1
    rw [one_smul, one_smul] at e
    exact ⟨φ + ψ, e.1, (Lp.coeFn_add _ _).trans (a.add c), by
      rw [e.2]; exact (Lp.coeFn_add _ _).trans (b.add d)⟩
  smul_mem' := by
    rintro c u ⟨φ, h, a, b⟩
    have e := Shared.IsTest.add_smul (isTest_zero (U := U)).1 h c
    rw [(isTest_zero (U := U)).2, zero_add, zero_add] at e
    exact ⟨c • φ, e.1, (Lp.coeFn_smul _ _).trans (a.const_smul c), by
      rw [e.2]; exact (Lp.coeFn_smul _ _).trans (b.const_smul c)⟩

/-- `H¹₀(U)`, a Hilbert space. -/
noncomputable def H0 (U : Set (E n)) : Submodule ℝ (Pairs U) := (tests U).topologicalClosure

instance : CompleteSpace (H0 U) := (tests U).isClosed_topologicalClosure.completeSpace_coe

/-- The elements of this Hilbert space are the functions of `W^{1,2}_0(U)` with their gradients. -/
lemma mem_H0 {u : Pairs U} : u ∈ H0 U ↔ HasGrad0 U 2 u.fst u.snd := by
  constructor
  · intro h
    obtain ⟨v, hv, lv⟩ := mem_closure_iff_seq_limit.mp h
    choose φ tφ a b using hv
    have l1 := (WithLp.continuous_fst _ _ _).tendsto u |>.comp lv
    have l2 := (WithLp.continuous_snd _ _ _).tendsto u |>.comp lv
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at l1 l2
    have l : SobTendsto U 2 φ (fun j => ∇ (φ j)) u.fst u.snd := sobTendsto_iff.mpr
      ⟨l1.congr fun j => eLpNorm_congr_ae ((a j).sub .rfl),
        l2.congr fun j => eLpNorm_congr_ae ((b j).sub .rfl)⟩
    exact ⟨HasGrad.of_limit (fun j => (tφ j).hasGrad) (Lp.memLp _) (Lp.memLp _) l, φ, tφ, l⟩
  · rintro ⟨h, φ, tφ, l⟩
    have m1 (j) : MemLp (φ j) 2 (volume.restrict U) := (tφ j).memLp _
    have m2 (j) : MemLp (∇ (φ j)) 2 (volume.restrict U) := (tφ j).grad_memLp _
    refine mem_closure_iff_seq_limit.mpr
      ⟨fun j => WithLp.toLp 2 ((m1 j).toLp _, (m2 j).toLp _),
        fun j => ⟨φ j, tφ j, (m1 j).coeFn_toLp, (m2 j).coeFn_toLp⟩, ?_⟩
    have l1 : Tendsto (fun j => (m1 j).toLp _) atTop (𝓝 u.fst) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      exact l.fst.congr fun j => eLpNorm_congr_ae ((m1 j).coeFn_toLp.symm.sub .rfl)
    have l2 : Tendsto (fun j => (m2 j).toLp _) atTop (𝓝 u.snd) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      exact l.snd.congr fun j => eLpNorm_congr_ae ((m2 j).coeFn_toLp.symm.sub .rfl)
    exact ((WithLp.prod_continuous_toLp 2 _ _).tendsto (u.fst, u.snd)).comp (l1.prodMk_nhds l2)

lemma HasGrad0.congr {f f' : E n → ℝ} {g g' : E n → E n} {p : ℝ≥0∞} (h : HasGrad0 U p f g)
    (e : f =ᵐ[volume.restrict U] f') (e' : g =ᵐ[volume.restrict U] g') : HasGrad0 U p f' g' := by
  obtain ⟨φ, tφ, l⟩ := h.limit
  exact ⟨h.toHasGrad.congr e e', φ, tφ, sobTendsto_iff.mpr
    ⟨l.fst.congr fun j => eLpNorm_congr_ae (EventuallyEq.rfl.sub e),
      l.snd.congr fun j => eLpNorm_congr_ae (EventuallyEq.rfl.sub e')⟩⟩

/-- The element of the Hilbert space that a function of `H¹₀(U)` defines. -/
noncomputable def cls {f : E n → ℝ} {g : E n → E n} (h : HasGrad0 U 2 f g) : H0 U :=
  ⟨WithLp.toLp 2 (h.fun_mem.toLp f, h.grad_mem.toLp g),
    mem_H0.mpr (HasGrad0.congr h h.fun_mem.coeFn_toLp.symm h.grad_mem.coeFn_toLp.symm)⟩

/-- A function determines its weak gradient, and so its element of the Hilbert space. -/
lemma H0_ext (hU : IsOpen U) {u v : H0 U} (h : u.1.fst = v.1.fst) : u = v := by
  have hu := (mem_H0.mp u.2).toHasGrad
  have hv := (mem_H0.mp v.2).toHasGrad
  rw [h] at hu
  have k : u.1.snd = v.1.snd := Lp.ext (hu.unique hU hv)
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h k))

/-- `a(u,v) = ∫ ∇u·∇v`. -/
noncomputable def form (U : Set (E n)) : H0 U →ₗ[ℝ] H0 U →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => ⟪u.1.snd, v.1.snd⟫)
    (fun u u' v => by simp [inner_add_left]) (fun c u v => by simp [real_inner_smul_left])
    (fun u v v' => by simp [inner_add_right]) (fun c u v => by simp [real_inner_smul_right])

lemma form_apply (u v : H0 U) : form U u v = ⟪u.1.snd, v.1.snd⟫ := rfl

/-- `v ↦ ∫ F v`. -/
noncomputable def pair (F : Lp ℝ 2 (volume.restrict U)) : H0 U →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟪F, v.1.fst⟫
      map_add' := fun v v' => by simp [inner_add_right]
      map_smul' := fun c v => by simp [real_inner_smul_right] } ‖F‖ fun v =>
    (abs_real_inner_le_norm F v.1.fst).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ v.1) (norm_nonneg _))

lemma pair_apply (F : Lp ℝ 2 (volume.restrict U)) (v : H0 U) : pair F v = ⟪F, v.1.fst⟫ := rfl

lemma inner_ae {f f' : E n → ℝ} {F F' : Lp ℝ 2 (volume.restrict U)}
    (h : F =ᵐ[volume.restrict U] f) (h' : F' =ᵐ[volume.restrict U] f') :
    ⟪F, F'⟫ = ∫ x in U, f x * f' x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h, h'] with x a b
  rw [a, b]; simp [mul_comm]

lemma inner_ae' {g g' : E n → E n} {F F' : Lp (E n) 2 (volume.restrict U)}
    (h : F =ᵐ[volume.restrict U] g) (h' : F' =ᵐ[volume.restrict U] g') :
    ⟪F, F'⟫ = ∫ x in U, ⟪g x, g' x⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h, h'] with x a b
  rw [a, b]

/-! ### Step 1: the weak equation -/

/-- A bounded set lies in a strip. -/
lemma exists_strip {U : Set (E (m + 1))} (bU : Bornology.IsBounded U) :
    ∃ a d : ℝ, 0 < d ∧ ∀ x ∈ U, a < x 0 ∧ x 0 < a + d := by
  obtain ⟨R, R0, hR⟩ := bU.subset_ball_lt 0 0
  refine ⟨-R, 2 * R, by linarith, fun x hx => ?_⟩
  have h1 : ‖x‖ < R := mem_ball_zero_iff.mp (hR hx)
  have h2 : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
  have := abs_lt.mp (h2.trans_lt h1)
  exact ⟨this.1, by linarith [this.2]⟩

/-- `‖v‖₂ ≤ d a(v,v)^{1/2}`. -/
lemma poincare {U : Set (E (m + 1))} {a d : ℝ} (hs : ∀ x ∈ U, a < x 0 ∧ x 0 < a + d) (d0 : 0 < d)
    (v : H0 U) : ‖v.1.fst‖ ≤ d * ‖v.1.snd‖ := by
  have h := mem_H0.mp v.2
  have k := (Poincare.strip hs (by norm_num) (by simp) h).trans
    (mul_le_mul_right (eLpNorm_apply_le h.grad_mem.aestronglyMeasurable 0) _)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) h.grad_mem.eLpNorm_ne_top) k
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal d0.le, ← Lp.norm_def, ← Lp.norm_def] at this

/-- There is exactly one `u` with `a(u,v) = ∫ F v` for all `v`, by Lax and Milgram. -/
lemma solve {U : Set (E (m + 1))} (bU : Bornology.IsBounded U) (F : Lp ℝ 2 (volume.restrict U)) :
    ∃ u : H0 U, (∀ v, form U u v = ⟪F, v.1.fst⟫) ∧ ∀ z : H0 U, (∀ v, form U z v = ⟪F, v.1.fst⟫) → z = u := by
  obtain ⟨a, d, d0, hs⟩ := exists_strip bU
  have c0 : 0 < 1 / (d ^ 2 + 1) := by positivity
  have bound (u v : H0 U) : |form U u v| ≤ 1 * ‖u‖ * ‖v‖ := by
    rw [one_mul]
    exact (abs_real_inner_le_norm u.1.snd v.1.snd).trans (mul_le_mul (WithLp.norm_snd_le _ u.1)
      (WithLp.norm_snd_le _ v.1) (norm_nonneg _) (norm_nonneg _))
  have coercive (u : H0 U) : 1 / (d ^ 2 + 1) * ‖u‖ ^ 2 ≤ form U u u := by
    have p := poincare hs d0 u
    have e : ‖u‖ ^ 2 = ‖u.1.fst‖ ^ 2 + ‖u.1.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 u.1
    rw [form_apply, real_inner_self_eq_norm_sq, e, div_mul_eq_mul_div, one_mul,
      div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (norm_nonneg _) p 2
    nlinarith
  obtain ⟨u, hu, uniq, -⟩ := HilbertSpaces.LaxMilgram.solve (form U) (pair F) c0 one_pos
    bound coercive
  exact ⟨u, hu, uniq⟩

lemma integrable_prod {f φ : E n → ℝ} (h : MemLp f 2 (volume.restrict U))
    (h' : MemLp φ 2 (volume.restrict U)) : Integrable (fun x => f x * φ x) (volume.restrict U) :=
  h.integrable_mul h'

/-- The weak derivatives of `u` are tested with the derivatives of `φ`. -/
lemma green {u : E n → ℝ} {g : E n → E n} (h : HasGrad U 2 u g) {φ : E n → ℝ} (hφ : IsTest U φ) :
    ∫ x in U, ⟪g x, ∇ φ x⟫ = - ∫ x in U, u x * lap φ x := by
  have e (x) : ⟪g x, ∇ φ x⟫ = ∑ i, g x i * partial' i φ x := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [grad_apply]; simp [mul_comm]
  simp only [e, lap, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ =>
      integrable_prod (memLp_apply h.grad_mem i) ((hφ.pderiv i).memLp _),
    integral_finsetSum _ fun i _ => integrable_prod h.fun_mem (((hφ.pderiv i).pderiv i).memLp _),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.weak i _ (hφ.pderiv i), neg_neg]

/-- The weak equation is equivalent to `-Δu = F` as distributions, as test functions are dense. -/
lemma weak_iff_distr {F u : E n → ℝ} {g : E n → E n} (hF : MemLp F 2 (volume.restrict U))
    (h : HasGrad U 2 u g) : WeakEq U F g ↔ Distr U F u := by
  constructor
  · intro w φ hφ
    rw [← green h hφ]
    exact w φ _ ⟨hφ.hasGrad, fun _ => φ, fun _ => hφ, by simp [SobTendsto, sobNorm]⟩
  · intro w v k hv
    obtain ⟨φ, tφ, l⟩ := hv.limit
    let G : Lp (E n) 2 (volume.restrict U) := h.grad_mem.toLp g
    have m1 (j) : MemLp (φ j) 2 (volume.restrict U) := (tφ j).memLp _
    have m2 (j) : MemLp (∇ (φ j)) 2 (volume.restrict U) := (tφ j).grad_memLp _
    have l1 : Tendsto (fun j => (m1 j).toLp _) atTop (𝓝 (hv.fun_mem.toLp v)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      exact l.fst.congr fun j => eLpNorm_congr_ae
        ((m1 j).coeFn_toLp.symm.sub hv.fun_mem.coeFn_toLp.symm)
    have l2 : Tendsto (fun j => (m2 j).toLp _) atTop (𝓝 (hv.grad_mem.toLp k)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      exact l.snd.congr fun j => eLpNorm_congr_ae
        ((m2 j).coeFn_toLp.symm.sub hv.grad_mem.coeFn_toLp.symm)
    have a := (tendsto_const_nhds (x := h.grad_mem.toLp g)).inner (𝕜 := ℝ) l2
    have b := (tendsto_const_nhds (x := hF.toLp F)).inner (𝕜 := ℝ) l1
    rw [inner_ae' h.grad_mem.coeFn_toLp hv.grad_mem.coeFn_toLp] at a
    rw [inner_ae hF.coeFn_toLp hv.fun_mem.coeFn_toLp] at b
    refine tendsto_nhds_unique a (b.congr fun j => ?_)
    rw [inner_ae' h.grad_mem.coeFn_toLp (m2 j).coeFn_toLp, inner_ae hF.coeFn_toLp (m1 j).coeFn_toLp,
      green h (tφ j), w _ (tφ j)]

/-! ### Step 2: the minimum -/

/-- The energy of an element of the Hilbert space. -/
noncomputable def en (F : Lp ℝ 2 (volume.restrict U)) (w : H0 U) : ℝ :=
  1 / 2 * form U w w - ⟪F, w.1.fst⟫

/-- `E(w) = E(u) + ½ a(w - u, w - u)` for the solution `u`: complete the square. -/
lemma square {F : Lp ℝ 2 (volume.restrict U)} {u : H0 U} (hu : ∀ v, form U u v = ⟪F, v.1.fst⟫)
    (w : H0 U) : en F w = en F u + 1 / 2 * form U (w - u) (w - u) := by
  have a := hu (w - u)
  have s : form U w u = form U u w := real_inner_comm u.1.snd w.1.snd
  have e : ⟪F, (w - u).1.fst⟫ = ⟪F, w.1.fst⟫ - ⟪F, u.1.fst⟫ := by
    rw [← inner_sub_right]; rfl
  rw [e] at a
  simp only [en, map_sub, LinearMap.sub_apply] at a ⊢
  linarith

lemma form_pos {U : Set (E (m + 1))} (bU : Bornology.IsBounded U) {v : H0 U} (h : form U v v ≤ 0) :
    v = 0 := by
  obtain ⟨a, d, d0, hs⟩ := exists_strip bU
  have p := poincare hs d0 v
  rw [form_apply, real_inner_self_eq_norm_sq] at h
  have z : ‖v.1.snd‖ = 0 := by nlinarith [norm_nonneg v.1.snd]
  rw [z, mul_zero] at p
  have e : ‖v‖ ^ 2 = ‖v.1.fst‖ ^ 2 + ‖v.1.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 v.1
  rw [z, le_antisymm p (norm_nonneg _)] at e
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by simpa using e))

lemma energy_eq {F w : E n → ℝ} {k : E n → E n} (hF : MemLp F 2 (volume.restrict U))
    (h : HasGrad0 U 2 w k) : energy U F w k = en (hF.toLp F) (cls h) := by
  have a : ⟪(cls h).1.snd, (cls h).1.snd⟫ = ∫ x in U, ⟪k x, k x⟫ :=
    inner_ae' h.grad_mem.coeFn_toLp h.grad_mem.coeFn_toLp
  have b : ⟪hF.toLp F, (cls h).1.fst⟫ = ∫ x in U, F x * w x :=
    inner_ae hF.coeFn_toLp h.fun_mem.coeFn_toLp
  rw [en, form_apply, energy, a, b]
  simp only [real_inner_self_eq_norm_sq]

/-- Part (a). There is a `u` in `H¹₀(U)` such that each of the three conditions on a function of
`H¹₀(U)` holds exactly for `u`, as a class of functions. -/
theorem solution {U : Set (E (m + 1))} (hU : IsOpen U) (bU : Bornology.IsBounded U) {F : E (m + 1) → ℝ}
    (hF : MemLp F 2 (volume.restrict U)) :
    ∃ u g, HasGrad0 U 2 u g ∧ ∀ w k, HasGrad0 U 2 w k →
      (Least U F w k ↔ w =ᵐ[volume.restrict U] u) ∧
      (WeakEq U F k ↔ w =ᵐ[volume.restrict U] u) ∧
      (Distr U F w ↔ w =ᵐ[volume.restrict U] u) := by
  obtain ⟨u, hu, uniq⟩ := solve bU (hF.toLp F)
  refine ⟨u.1.fst, u.1.snd, mem_H0.mp u.2, fun w k h => ?_⟩
  have weak : WeakEq U F k ↔ ∀ v, form U (cls h) v = ⟪hF.toLp F, v.1.fst⟫ := by
    constructor
    · intro e v
      have := e _ _ (mem_H0.mp v.2)
      rw [form_apply]
      exact (inner_ae' h.grad_mem.coeFn_toLp .rfl).trans (this.trans (inner_ae hF.coeFn_toLp .rfl).symm)
    · intro e v l hv
      have := e (cls hv)
      rw [form_apply] at this
      exact (inner_ae' h.grad_mem.coeFn_toLp hv.grad_mem.coeFn_toLp).symm.trans
        (this.trans (inner_ae hF.coeFn_toLp hv.fun_mem.coeFn_toLp))
  -- a function of `H¹₀(U)` determines its element of the Hilbert space
  have same : cls h = u ↔ w =ᵐ[volume.restrict U] u.1.fst := by
    constructor
    · intro e; rw [← e]; exact h.fun_mem.coeFn_toLp.symm
    · intro e
      exact H0_ext hU (Lp.ext (h.fun_mem.coeFn_toLp.trans e))
  have w1 : WeakEq U F k ↔ w =ᵐ[volume.restrict U] u.1.fst := by
    rw [weak, ← same]
    exact ⟨uniq _, fun e => e ▸ hu⟩
  refine ⟨?_, w1, (weak_iff_distr hF h.toHasGrad).symm.trans w1⟩
  rw [← same]
  constructor
  · intro l
    have a := l _ _ (mem_H0.mp u.2)
    rw [energy_eq hF h, energy_eq hF (mem_H0.mp u.2)] at a
    have e : cls (mem_H0.mp u.2) = u :=
      H0_ext hU (Lp.ext (mem_H0.mp u.2).fun_mem.coeFn_toLp)
    rw [e, square hu] at a
    exact sub_eq_zero.mp (form_pos bU (by linarith))
  · intro e v l hv
    rw [energy_eq hF h, energy_eq hF hv, e, square hu (cls hv)]
    have : 0 ≤ form U (cls hv - u) (cls hv - u) := by
      rw [form_apply]; exact real_inner_self_nonneg
    linarith

/-! ### Step 3: the solution operator -/

/-- `SF = u`. -/
noncomputable def sol {U : Set (E (m + 1))} (bU : Bornology.IsBounded U)
    (F : Lp ℝ 2 (volume.restrict U)) : H0 U := (solve bU F).choose

section operator
variable {U : Set (E (m + 1))} (bU : Bornology.IsBounded U)

lemma sol_spec (F : Lp ℝ 2 (volume.restrict U)) (v : H0 U) :
    form U (sol bU F) v = ⟪F, v.1.fst⟫ := (solve bU F).choose_spec.1 v

lemma sol_unique {F : Lp ℝ 2 (volume.restrict U)} {z : H0 U}
    (h : ∀ v, form U z v = ⟪F, v.1.fst⟫) : z = sol bU F := (solve bU F).choose_spec.2 z h

/-- `a(SF,SF)^{1/2} ≤ d‖F‖₂`. -/
lemma sol_bound {a d : ℝ} (d0 : 0 < d) (hs : ∀ x ∈ U, a < x 0 ∧ x 0 < a + d)
    (F : Lp ℝ 2 (volume.restrict U)) :
    ‖(sol bU F).1.snd‖ ≤ d * ‖F‖ ∧ ‖(sol bU F).1.fst‖ ≤ d ^ 2 * ‖F‖ := by
  set u := sol bU F
  have e : ‖u.1.snd‖ ^ 2 = ⟪F, u.1.fst⟫ := by
    rw [← real_inner_self_eq_norm_sq]; exact sol_spec bU F u
  have p := poincare hs d0 u
  have k : ‖u.1.snd‖ ^ 2 ≤ ‖F‖ * (d * ‖u.1.snd‖) := by
    rw [e]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left p (norm_nonneg _))
  have one : ‖u.1.snd‖ ≤ d * ‖F‖ := by
    rcases (norm_nonneg u.1.snd).eq_or_lt with z | z
    · rw [← z]; positivity
    · refine le_of_mul_le_mul_right ?_ z
      nlinarith
  exact ⟨one, p.trans (by nlinarith)⟩

/-- `S : L²(U) → L²(U)`. -/
noncomputable def S : Lp ℝ 2 (volume.restrict U) →L[ℝ] Lp ℝ 2 (volume.restrict U) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun F => (sol bU F).1.fst
      map_add' := fun F G => by
        have : sol bU F + sol bU G = sol bU (F + G) := sol_unique bU fun v => by
          rw [map_add, LinearMap.add_apply, sol_spec, sol_spec, inner_add_left]
        rw [← this]; rfl
      map_smul' := fun c F => by
        have : c • sol bU F = sol bU (c • F) := sol_unique bU fun v => by
          rw [map_smul, LinearMap.smul_apply, sol_spec, real_inner_smul_left, smul_eq_mul]
        rw [← this]; rfl } (by
    obtain ⟨a, d, d0, hs⟩ := exists_strip bU
    exact ⟨d ^ 2, fun F => (sol_bound bU d0 hs F).2⟩)

lemma S_apply (F : Lp ℝ 2 (volume.restrict U)) : S bU F = (sol bU F).1.fst := rfl

/-- `∫ F·SG = a(SF,SG)`, which is symmetric. -/
lemma S_form (F G : Lp ℝ 2 (volume.restrict U)) : ⟪F, S bU G⟫ = form U (sol bU F) (sol bU G) :=
  (sol_spec bU F (sol bU G)).symm

lemma S_symm : (S bU).toLinearMap.IsSymmetric := fun F G => by
  change ⟪S bU F, G⟫ = ⟪F, S bU G⟫
  rw [real_inner_comm, S_form, S_form]
  exact real_inner_comm (sol bU F).1.snd (sol bU G).1.snd

/-- Bounded `F` give bounded `SF` in `H¹₀(U)`, so `S` is compact by Rellich's theorem. -/
lemma S_compact (hU : IsOpen U) (F : ℕ → Lp ℝ 2 (volume.restrict U)) (C : ℝ) (hC : ∀ j, ‖F j‖ ≤ C) :
    ∃ z, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun j => S bU (F (σ j))) atTop (𝓝 z) := by
  obtain ⟨a, d, d0, hs⟩ := exists_strip bU
  have b (j) := sol_bound bU d0 hs (F j)
  obtain ⟨σ, hσ, u, mu, lu⟩ := Rellich.compact (p := 2) (by simp) hU bU
    (fun j => mem_H0.mp (sol bU (F j)).2)
    (K := ENNReal.ofReal (d ^ 2 * C) + ENNReal.ofReal (d * C)) (by finiteness) fun j => by
      have t {Y : Type} [NormedAddCommGroup Y] {v : Lp Y 2 (volume.restrict U)} {r : ℝ} (h : ‖v‖ ≤ r) :
          eLpNorm v 2 (volume.restrict U) ≤ ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v), ← Lp.norm_def]
        exact ENNReal.ofReal_le_ofReal h
      exact add_le_add (t ((b j).2.trans (by gcongr; exact hC j)))
        (t ((b j).1.trans (by gcongr; exact hC j)))
  refine ⟨mu.toLp u, σ, hσ, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  exact lu.congr fun j => eLpNorm_congr_ae (EventuallyEq.rfl.sub mu.coeFn_toLp.symm)

/-- `-Δ(SF) = F` as distributions. -/
lemma S_distr (F : Lp ℝ 2 (volume.restrict U)) : Distr U F (S bU F) := by
  have h := mem_H0.mp (sol bU F).2
  refine (weak_iff_distr (Lp.memLp F) h.toHasGrad).mp fun v k hv => ?_
  have := sol_spec bU F (cls hv)
  rw [form_apply] at this
  exact (inner_ae' .rfl hv.grad_mem.coeFn_toLp).symm.trans
    (this.trans (inner_ae .rfl hv.fun_mem.coeFn_toLp))

/-- If `SF = 0`, then `F = 0` as a distribution, and so as a function. -/
lemma S_injective (hU : IsOpen U) {F : Lp ℝ 2 (volume.restrict U)} (h : S bU F = 0) : F = 0 := by
  have z : ∀ᵐ x, x ∈ U → F x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp F).locallyIntegrable (by norm_num))) fun φ s k t => ?_
    have hφ : IsTest U φ := ⟨s, k, t⟩
    have d := S_distr bU F φ hφ
    rw [h] at d
    have o : ∫ x in U, (0 : Lp ℝ 2 (volume.restrict U)) x * lap φ x = 0 :=
      integral_eq_zero_of_ae (by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict U)] with x hx; rw [hx]; simp)
    rw [o, neg_zero, hφ.setIntegral] at d
    simpa [mul_comm] using d.symm
  have z' : F =ᵐ[volume.restrict U] 0 := (ae_restrict_iff' hU.measurableSet).mpr z
  exact Lp.ext (z'.trans (Lp.coeFn_zero _ _ _).symm)

end operator

/-! ### Step 4: the eigenfunctions -/

/-- `L²(U)` has infinite dimension: the indicators of disjoint shells are orthogonal. -/
lemma infinite_dim {U : Set (E (m + 1))} (hU : IsOpen U) (ne : U.Nonempty) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict U)) := by
  intro fin
  obtain ⟨a, ha⟩ := ne
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp hU a ha
  let ρ (k : ℕ) : ℝ := r / (k + 1)
  have ρ0 (k) : 0 < ρ k := by positivity
  have anti {j k : ℕ} (h : j < k) : ρ k ≤ ρ (j + 1) ∧ ρ (j + 1) < ρ j := by
    have hj : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    constructor
    · apply div_le_div_of_nonneg_left r0.le (by positivity); push_cast; linarith
    · apply div_lt_div_of_pos_left r0 (by positivity); push_cast; linarith
  let A (k : ℕ) : Set (E (m + 1)) := {x | ρ (k + 1) < dist x a ∧ dist x a < ρ k}
  have oA (k) : IsOpen (A k) :=
    (isOpen_lt (f := fun _ => ρ (k + 1)) (g := fun x : E (m + 1) => dist x a)
      continuous_const (by fun_prop)).inter
      (isOpen_lt (f := fun x : E (m + 1) => dist x a) (g := fun _ => ρ k) (by fun_prop)
        continuous_const)
  have AU (k) : A k ⊆ U := fun x hx => hr (hx.2.trans_le (by
    rw [div_le_iff₀ (by positivity)]; nlinarith [k.cast_nonneg (α := ℝ)]))
  have nA (k) : (A k).Nonempty := by
    let s := (ρ (k + 1) + ρ k) / 2
    have h := (anti (Nat.lt_succ_self k)).2
    have s0 : 0 < s := by have := ρ0 k; have := ρ0 (k + 1); positivity
    refine ⟨a + s • unit 0, ?_⟩
    have : dist (a + s • unit 0) a = s := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg s0.le]; simp
    change _ < dist _ _ ∧ dist _ _ < _
    rw [this]
    constructor <;> simp only [s] <;> linarith
  have mA (k) : MeasurableSet (A k) := (oA k).measurableSet
  have vA (k) : volume.restrict U (A k) = volume (A k) := by
    rw [Measure.restrict_apply (mA k), inter_eq_left.mpr (AU k)]
  have fA (k) : volume.restrict U (A k) ≠ ⊤ := by
    rw [vA]
    exact ((Metric.isBounded_ball (x := a) (r := ρ k)).subset
      (show A k ⊆ Metric.ball a (ρ k) from fun x hx => hx.2)).measure_lt_top.ne
  let f (k : ℕ) : Lp ℝ 2 (volume.restrict U) := indicatorConstLp 2 (mA k) (fA k) 1
  have ind : LinearIndependent ℝ f := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun k h => ?_) fun j k h => ?_
    · have : ‖f k‖ = 0 := by rw [h, norm_zero]
      rw [norm_indicatorConstLp (by norm_num) (by simp)] at this
      have p : 0 < (volume.restrict U).real (A k) := by
        rw [Measure.real, vA]
        refine ENNReal.toReal_pos ((oA k).measure_pos _ (nA k)).ne' ?_
        rw [← vA]; exact fA k
      have : 0 < ‖(1 : ℝ)‖ * (volume.restrict U).real (A k) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        mul_pos (by simp) (Real.rpow_pos_of_pos p _)
      linarith
    · change ⟪f j, f k⟫ = 0
      rw [L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem (mA j),
        ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2) (hs := mA k) (hμs := fA k) (c := (1 : ℝ)))]
        with x hx e
      have : x ∉ A k := by
        intro hk
        rcases lt_or_gt_of_ne h with q | q
        · have := (anti q).1; linarith [hx.1, hk.2]
        · have := (anti q).1; linarith [hk.1, hx.2]
      simp only [f, e, indicator_of_notMem this, inner_zero_right, Pi.zero_apply]
  exact not_finite_iff_infinite.mpr (inferInstanceAs (Infinite ℕ)) ind.finite

/-- Part (b). -/
theorem eigenfunctions {U : Set (E (m + 1))} (hU : IsOpen U) (bU : Bornology.IsBounded U)
    (ne : U.Nonempty) :
    ∃ (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict U))) (lam : ℕ → ℝ),
      0 < lam 0 ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      ∀ k, (∃ g, HasGrad0 U 2 (e k) g) ∧ Distr U (fun x => lam k * e k x) (e k) := by
  obtain ⟨-, -, I, e, r, he, nz, eig, ⟨cnt, lim, κ, hκ⟩, -, ker⟩ :=
    HilbertSpaces.Spectral.spectral (S bU) (S_symm bU) (S_compact bU hU)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at eig
  -- `μ = ∫ Se·e > 0`
  have pos (i : I) : 0 < r i := by
    have a : ⟪e i, S bU (e i)⟫ = r i := by
      rw [eig, real_inner_smul_right, real_inner_self_eq_norm_sq, he.1 i]; norm_num
    have b : 0 ≤ ⟪e i, S bU (e i)⟫ := by
      rw [S_form]; exact real_inner_self_nonneg (x := (sol bU (e i)).1.snd)
    exact lt_of_le_of_ne (a ▸ b) (nz i).symm
  -- vectors perpendicular to all eigenvectors are in the kernel, which is `0`
  have orth {x} (hx : ∀ i, ⟪e i, x⟫ = 0) : x = 0 := S_injective bU hU ((ker x).mpr hx)
  have perp {J : Type _} {v : J → Lp ℝ 2 (volume.restrict U)} (hv : ∀ i, ∃ j, v j = e i) :
      (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    refine orth fun i => ?_
    obtain ⟨j, hj⟩ := hv i
    rw [← hj]
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨j, rfl⟩)
  -- so the sequence is infinite
  have inf : Infinite I := by
    by_contra h
    have : Finite I := not_infinite_iff_finite.mp h
    have t : Submodule.span ℝ (range e) = ⊤ := by
      have fd : FiniteDimensional ℝ (Submodule.span ℝ (range e)) :=
        Module.Finite.span_of_finite ℝ (finite_range e)
      rw [← Submodule.orthogonal_eq_bot_iff]
      exact perp fun i => ⟨i, rfl⟩
    refine infinite_dim hU ne ?_
    exact Module.finite_def.mpr (t ▸ Submodule.fg_span (finite_range e))
  -- the decreasing order of the eigenvalues
  let R := range κ
  have iR : Infinite R := (infinite_range_of_injective κ.injective).to_subtype
  classical
  let o : ℕ ≃o R := Nat.Subtype.orderIsoOfNat R
  let b : I ≃ R := Equiv.ofInjective κ κ.injective
  let σ : ℕ ≃ I := o.toEquiv.trans b.symm
  have kσ (j) : κ (σ j) = o j := by
    have : b (σ j) = o j := by simp [σ]
    exact congrArg Subtype.val this
  have dec {i j : ℕ} (h : i ≤ j) : r (σ j) ≤ r (σ i) := by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · have := hκ (σ i) (σ j) (by rw [kσ, kσ]; exact o.strictMono h)
      rwa [abs_of_pos (pos _), abs_of_pos (pos _)] at this
  have l0 : Tendsto (fun j => r (σ j)) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]; exact lim.comp σ.injective.tendsto_cofinite
  let B := HilbertBasis.mkOfOrthogonalEqBot (he.comp σ σ.injective)
    (perp fun i => ⟨σ.symm i, by simp⟩)
  have hB (k) : B k = e (σ k) := by simp [B]
  refine ⟨B, fun k => 1 / r (σ k), one_div_pos.mpr (pos _), fun i j h =>
    one_div_le_one_div_of_le (pos _) (dec h), ?_, fun k => ?_⟩
  · simp only [one_div]
    exact (tendsto_nhdsWithin_iff.mpr ⟨l0, .of_forall fun j => pos _⟩).inv_tendsto_nhdsGT_zero
  -- `e = S(λe)`
  rw [hB]
  have eS : S bU ((1 / r (σ k)) • e (σ k)) = e (σ k) := by
    rw [map_smul, eig, smul_smul, one_div_mul_cancel (pos _).ne', one_smul]
  constructor
  · rw [← eS]; exact ⟨_, mem_H0.mp (sol bU _).2⟩
  · intro φ hφ
    have := S_distr bU ((1 / r (σ k)) • e (σ k)) φ hφ
    rw [eS] at this
    rw [this]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (1 / r (σ k)) (e (σ k))] with x hx
    rw [hx]; rfl

/-- ana.sobolev.dirichlet.proof. Let `U` be open, bounded and nonempty in the dimension `m + 1`,
and `F ∈ L²(U)`. (a) There is exactly one function `u` of `H¹₀(U)` at which the energy is least; it
is the only one that solves the weak equation, and the only one with `-Δu = F` as distributions.
(b) There are an orthonormal basis `e_k` of `L²(U)` with `e_k ∈ H¹₀(U)` and numbers
`0 < λ_0 ≤ λ_1 ≤ …` that tend to `∞`, with `-Δe_k = λ_k e_k` as distributions. -/
theorem dirichlet {U : Set (E (m + 1))} (hU : IsOpen U) (bU : Bornology.IsBounded U)
    (ne : U.Nonempty) :
    (∀ F, MemLp F 2 (volume.restrict U) →
      ∃ u g, HasGrad0 U 2 u g ∧ ∀ w k, HasGrad0 U 2 w k →
        (Least U F w k ↔ w =ᵐ[volume.restrict U] u) ∧
        (WeakEq U F k ↔ w =ᵐ[volume.restrict U] u) ∧
        (Distr U F w ↔ w =ᵐ[volume.restrict U] u)) ∧
    ∃ (e : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict U))) (lam : ℕ → ℝ),
      0 < lam 0 ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      ∀ k, (∃ g, HasGrad0 U 2 (e k) g) ∧ Distr U (fun x => lam k * e k x) (e k) :=
  ⟨fun _ hF => solution hU bU hF, eigenfunctions hU bU ne⟩

end Arche.Lessons.SobolevSpaces.Dirichlet

import Arche.Lessons.Rings.LocalCriteria

/-!
# Two rings of functions near zero

Certificate for `ring.near.germ-generators.proof`.  The ring of (a) is `Arche.LocalCriteria.germs`,
the germs at `0` of real functions that are continuous near `0`; the ring of (b) is the ring
`smooth` of germs of functions that have derivatives of every order near `0`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N1Near.GermGenerators

open Filter Topology Submodule
open Arche.LocalCriteria (G germs germCase fromMembers)
open scoped ContDiff

noncomputable section

/-! ### Step 1: continuous functions -/

/-- The function `h` of Step 1. -/
def signed (f : ℝ → ℝ) (x : ℝ) : ℝ := if 0 ≤ f x then √|f x| else -√|f x|

theorem root_signed (f : ℝ → ℝ) (x : ℝ) : f x = √|f x| * signed f x := by
  have s := Real.mul_self_sqrt (abs_nonneg (f x))
  unfold signed
  split_ifs with h
  · rw [s, abs_of_nonneg h]
  · rw [mul_neg, s, abs_of_neg (not_le.mp h), neg_neg]

/-- `h` is `y ↦ √|y|` for `y ≥ 0` and `y ↦ -√|y|` for `y ≤ 0`, after `f`. -/
theorem signed_continuous {f : ℝ → ℝ} {t : ℝ} (h : ContinuousAt f t) :
    ContinuousAt (signed f) t := by
  have c : Continuous fun y : ℝ => if 0 ≤ y then √|y| else -√|y| := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id ?_
    intro y hy
    rw [← hy]
    simp
  exact ContinuousAt.comp (g := fun y : ℝ => if 0 ≤ y then √|y| else -√|y|) c.continuousAt h

/-- Part (a): the only maximal ideal consists of the germs with `f 0 = 0`; it is its own square,
and it is not finitely generated. -/
theorem continuous_case : ∃ M : Ideal germs, M.IsMaximal ∧
    (∀ J : Ideal germs, J.IsMaximal → J = M) ∧
    (∀ x : germs, ∀ f : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt f t) → (f : G) = x.val →
      (x ∈ M ↔ f 0 = 0)) ∧
    M ^ 2 = M ∧ ¬ M.FG := by
  obtain ⟨⟨M₀, _, u₀⟩, M, hM, mem⟩ := germCase
  have uniq : ∀ J : Ideal germs, J.IsMaximal → J = M := fun J hJ => (u₀ J hJ).trans (u₀ M hM).symm
  have sq : M ^ 2 = M := by
    refine le_antisymm (Ideal.pow_le_self two_ne_zero) fun x hx => ?_
    obtain ⟨f, hf, e⟩ := x.2
    have f0 := (mem x f hf e).mp hx
    have cg : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt (fun x => √|f x|) t :=
      hf.mono fun _ h => h.abs.sqrt
    have ch : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt (signed f) t :=
      hf.mono fun _ h => signed_continuous h
    let g : germs := ⟨((fun x => √|f x| : ℝ → ℝ) : G), _, cg, rfl⟩
    let h : germs := ⟨(signed f : G), _, ch, rfl⟩
    have prod : x = g * h := by
      apply Subtype.ext
      rw [← e]
      exact congrArg _ (funext (root_signed f))
    rw [prod, sq]
    exact Ideal.mul_mem_mul ((mem g _ cg rfl).mpr (by simp [f0]))
      ((mem h _ ch rfl).mpr (by simp [signed, f0]))
  refine ⟨M, hM, uniq, mem, sq, fun fg => ?_⟩
  -- Nakayama's lemma would give `M = 0`
  have rad : M ≤ Ring.jacobson germs := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact le_sInf fun J hJ => (uniq J hJ).ge
  have zero : M ≤ ⊥ := by
    refine le_of_le_smul_of_le_jacobson fg rad ?_
    rw [bot_sup_eq, smul_eq_mul, ← pow_two, sq]
  have cx : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt (fun x : ℝ => x) t :=
    Eventually.of_forall fun _ => continuousAt_id
  let x : germs := ⟨((fun x : ℝ => x : ℝ → ℝ) : G), _, cx, rfl⟩
  have hx : x = 0 := (mem_bot _).mp (zero ((mem x _ cx rfl).mpr rfl))
  have ev : (fun x : ℝ => x) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := Germ.coe_eq.mp (congrArg Subtype.val hx)
  obtain ⟨ε, pos, hε⟩ := Metric.eventually_nhds_iff.mp ev
  have := hε (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith)
  linarith

/-! ### Smooth functions -/

/-- `f` has derivatives of every order at all points near `0`. -/
def Smooth (f : ℝ → ℝ) : Prop := ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ f t

/-- The ring of the germs at `0` of the smooth functions. -/
def smooth : Subring G where
  carrier := {u | ∃ f : ℝ → ℝ, Smooth f ∧ (f : G) = u}
  zero_mem' := ⟨0, Eventually.of_forall fun _ => contDiffAt_const, rfl⟩
  one_mem' := ⟨1, Eventually.of_forall fun _ => contDiffAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, (hf.and hg).mono fun _ h => h.1.add h.2, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.mono fun _ h => h.neg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, (hf.and hg).mono fun _ h => h.1.mul h.2, rfl⟩

/-- The germ of `f`. -/
def germ (f : ℝ → ℝ) (hf : Smooth f) : smooth := ⟨f, f, hf, rfl⟩

theorem germ_eq {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) :
    germ f hf = germ g hg ↔ f =ᶠ[𝓝 0] g :=
  Subtype.ext_iff.trans Germ.coe_eq

theorem exists_germ (x : smooth) : ∃ f hf, x = germ f hf := by
  obtain ⟨f, hf, e⟩ := x.2
  exact ⟨f, hf, Subtype.ext e.symm⟩

theorem smooth_const (c : ℝ) : Smooth fun _ => c := Eventually.of_forall fun _ => contDiffAt_const

theorem smooth_id : Smooth fun x => x := Eventually.of_forall fun _ => contDiffAt_id

/-- The constants make the ring an algebra over `ℝ`. -/
def constants : ℝ →+* smooth where
  toFun c := germ (fun _ => c) (smooth_const c)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : Algebra ℝ smooth := constants.toAlgebra

/-- The germ `x`. -/
def X : smooth := germ (fun x => x) smooth_id

/-- The homomorphism `f ↦ f 0`. -/
def value : smooth →+* ℝ where
  toFun x := Germ.value x.1
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    obtain ⟨f, hf, rfl⟩ := exists_germ x
    obtain ⟨g, hg, rfl⟩ := exists_germ y
    rfl
  map_mul' x y := by
    obtain ⟨f, hf, rfl⟩ := exists_germ x
    obtain ⟨g, hg, rfl⟩ := exists_germ y
    rfl

/-- The ideal `𝔪` of the germs with `f 0 = 0`. -/
def m : Ideal smooth := RingHom.ker value

theorem mem_m (f : ℝ → ℝ) (hf : Smooth f) : germ f hf ∈ m ↔ f 0 = 0 := Iff.rfl

/-- Step 2: a germ outside `𝔪` is a unit, and no germ in `𝔪` is one. -/
theorem captures (x : smooth) : x ∈ m ↔ ¬ IsUnit x := by
  constructor
  · intro hx hu
    exact (hu.map value).ne_zero hx
  · intro hu
    obtain ⟨f, hf, rfl⟩ := exists_germ x
    by_contra h0
    have ne := (hf.self_of_nhds.continuousAt).eventually_ne h0
    have hi : Smooth fun x => (f x)⁻¹ := (hf.and ne).mono fun _ h => h.1.inv h.2
    refine hu (IsUnit.of_mul_eq_one (germ _ hi) ?_)
    exact Subtype.ext (Germ.coe_eq.mpr (ne.mono fun _ h => mul_inv_cancel₀ h))

/-- Step 3: `f x - f 0 = x g x` near `0`, where `g x` is the integral of `f' (t x)` over
`0 ≤ t ≤ 1`.  This `g` is smooth, and `g 0 = f' 0`. -/
theorem integral (f : ℝ → ℝ) (hf : Smooth f) : ∃ g : ℝ → ℝ, Smooth g ∧ g 0 = deriv f 0 ∧
    ∀ᶠ x in 𝓝 (0 : ℝ), f x - f 0 = x * g x := by
  obtain ⟨ε, pos, hε⟩ := Metric.eventually_nhds_iff_ball.mp hf
  set U := Metric.ball (0 : ℝ) ε
  have line {x t : ℝ} (hx : x ∈ U) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : t * x ∈ U := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_mul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hx
  have on : ContDiffOn ℝ ∞ f U := fun x hx => (hε x hx).contDiffWithinAt
  have dOn : ContDiffOn ℝ ∞ (deriv f) U := on.deriv_of_isOpen Metric.isOpen_ball (by simp)
  have two : ContDiffOn ℝ ∞ (Function.uncurry fun x t : ℝ => deriv f (t * x))
      (U ×ˢ Set.uIcc (0 : ℝ) 1) :=
    dOn.comp (g := deriv f) (f := fun p : ℝ × ℝ => p.2 * p.1)
      (contDiff_snd.mul contDiff_fst).contDiffOn fun p hp => line hp.1 hp.2
  refine ⟨fun x => ∫ t in (0 : ℝ)..1, deriv f (t * x), ?_, by simp, ?_⟩
  · -- differentiation under the integral
    have := ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume)
      Metric.isOpen_ball two
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) pos] with x hx
    exact this.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) pos] with x hx
    have der (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t => f (t * x)) (deriv f (t * x) * x) t := by
      have h1 := ((hε _ (line hx ht)).differentiableAt (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t * x) x t := by
        simpa using (hasDerivAt_id t).mul_const x
      exact h1.comp t h2
    have cont : ContinuousOn (fun t => deriv f (t * x) * x) (Set.uIcc (0 : ℝ) 1) := by
      refine ContinuousOn.mul (dOn.continuousOn.comp (by fun_prop) fun t ht => line hx ht)
        continuousOn_const
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt der cont.intervalIntegrable
    rw [intervalIntegral.integral_mul_const, one_mul, zero_mul] at ftc
    rw [← ftc, mul_comm]

/-- Step 3: `𝔪` is generated by `x`. -/
theorem m_eq : m = Ideal.span {X} := by
  refine le_antisymm (fun y hy => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr rfl)
  obtain ⟨f, hf, rfl⟩ := exists_germ y
  obtain ⟨g, hg, -, e⟩ := integral f hf
  refine Ideal.mem_span_singleton.mpr ⟨germ g hg, Subtype.ext (Germ.coe_eq.mpr ?_)⟩
  have f0 : f 0 = 0 := hy
  exact e.mono fun x h => by simpa [f0] using h

theorem X_mem : X ∈ m := rfl

theorem sub_mem (f : ℝ → ℝ) (hf : Smooth f) : germ f hf - constants (f 0) ∈ m :=
  sub_self (f 0)

/-- Step 4: the class of `f - f 0` is `f' 0` times the class of `x`. -/
theorem linear (f : ℝ → ℝ) (hf : Smooth f) :
    m.toCotangent ⟨_, sub_mem f hf⟩ = deriv f 0 • m.toCotangent ⟨X, X_mem⟩ := by
  obtain ⟨g, hg, g0, e⟩ := integral f hf
  have split : germ f hf - constants (f 0) =
      constants (deriv f 0) * X + X * (germ g hg - constants (g 0)) := by
    refine Subtype.ext (Germ.coe_eq.mpr (e.mono fun x h => ?_))
    change f x - f 0 = deriv f 0 * x + x * (g x - g 0)
    rw [h, g0]
    ring
  have act : deriv f 0 • m.toCotangent ⟨X, X_mem⟩ =
      constants (deriv f 0) • m.toCotangent ⟨X, X_mem⟩ :=
    algebra_compatible_smul smooth (deriv f 0) _
  rw [act, ← map_smul, Ideal.toCotangent_eq]
  change germ f hf - constants (f 0) - constants (deriv f 0) * X ∈ m ^ 2
  rw [split, add_sub_cancel_left, sq]
  exact Ideal.mul_mem_mul X_mem (sub_mem g hg)

/-- Step 4: an element of `𝔪²` is `x² h`, and its derivative at `0` is `0`; so `x` is not in `𝔪²`. -/
theorem X_not_mem : X ∉ m ^ 2 := by
  rw [m_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro ⟨y, hy⟩
  obtain ⟨h, hh, rfl⟩ := exists_germ y
  have e : (fun x : ℝ => x) =ᶠ[𝓝 0] fun x => x ^ 2 * h x :=
    Germ.coe_eq.mp (congrArg Subtype.val hy)
  have d : HasDerivAt h (deriv h 0) 0 :=
    (hh.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have d2 := ((hasDerivAt_pow 2 (0 : ℝ)).mul d).deriv
  have d1 := e.deriv_eq
  have : (1 : ℝ) = 0 := by
    calc (1 : ℝ) = deriv (fun x : ℝ => x) 0 := (hasDerivAt_id (0 : ℝ)).deriv.symm
      _ = _ := d1
      _ = _ := d2
      _ = 0 := by simp
  exact one_ne_zero this

/-- Step 4: `𝔪 / 𝔪²` has the dimension `1`. -/
theorem dimension : Module.finrank ℝ m.Cotangent = 1 := by
  refine finrank_eq_one (m.toCotangent ⟨X, X_mem⟩)
    (fun h => X_not_mem ((Ideal.toCotangent_eq_zero _ _).mp h)) fun w => ?_
  obtain ⟨⟨y, hy⟩, rfl⟩ := m.toCotangent_surjective w
  obtain ⟨f, hf, rfl⟩ := exists_germ y
  refine ⟨deriv f 0, ?_⟩
  rw [← linear f hf]
  congr 2
  have f0 : f 0 = 0 := hy
  rw [f0, map_zero, sub_zero]

/-- **ring.near.germ-generators.proof**: (a) for continuous functions, (b) for functions that have
derivatives of every order near `0`, with the isomorphism from `R / 𝔪` to `ℝ` of Step 2. -/
theorem certificate :
    (∃ M : Ideal germs, M.IsMaximal ∧ (∀ J : Ideal germs, J.IsMaximal → J = M) ∧
      (∀ x : germs, ∀ f : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt f t) → (f : G) = x.val →
        (x ∈ M ↔ f 0 = 0)) ∧
      M ^ 2 = M ∧ ¬ M.FG) ∧
    (∀ (f : ℝ → ℝ) (hf : Smooth f), germ f hf ∈ m ↔ f 0 = 0) ∧
    m.IsMaximal ∧ (∀ J : Ideal smooth, J.IsMaximal → J = m) ∧
    (∃ e : (smooth ⧸ m) ≃+* ℝ, ∀ (f : ℝ → ℝ) (hf : Smooth f),
      e (Ideal.Quotient.mk m (germ f hf)) = f 0) ∧
    m = Ideal.span {X} ∧ Module.finrank ℝ m.Cotangent = 1 ∧
    ∀ (f : ℝ → ℝ) (hf : Smooth f),
      m.toCotangent ⟨_, sub_mem f hf⟩ = deriv f 0 • m.toCotangent ⟨X, X_mem⟩ :=
  ⟨continuous_case, mem_m, (fromMembers captures).1, (fromMembers captures).2,
    ⟨RingHom.quotientKerEquivOfSurjective (f := value) fun c => ⟨constants c, rfl⟩,
      fun _ _ => rfl⟩, m_eq, dimension, linear⟩

end

end Arche.Lessons.Next.N1Near.GermGenerators

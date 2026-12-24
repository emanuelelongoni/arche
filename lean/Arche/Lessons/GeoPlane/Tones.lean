import Arche.Lessons.GeoPlane.Shared
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The tones of a drum: multiplicities, and spaces of functions with little energy. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Tones
open MeasureTheory Filter Set Shared Module
open scoped Topology ContDiff RealInnerProductSpace

variable {Ω : Set E}

/-- Integration by parts against a test function, for all of `H¹₀(Ω)`. -/
lemma by_parts {ψ : E → ℝ} (hψ : Test Ω ψ) (v : E) :
    ∃ (a : G2 Ω) (b : L2 Ω), a =ᵐ[volume.restrict Ω] (fun x => ψ x • v) ∧
      ∀ q ∈ H Ω, ⟪a, q.2⟫ + ⟪b, q.1⟫ = 0 := by
  have m1 : MemLp (fun x => ψ x • v) 2 (volume.restrict Ω) :=
    ((hψ.smooth.continuous.smul continuous_const).memLp_of_hasCompactSupport
      hψ.compact.smul_right).restrict Ω
  have cd : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hψ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have sd : HasCompactSupport (fun x => fderiv ℝ ψ x v) :=
    (hψ.compact.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L v) rfl
  have m2 : MemLp (fun x => fderiv ℝ ψ x v) 2 (volume.restrict Ω) :=
    (cd.memLp_of_hasCompactSupport sd).restrict Ω
  obtain ⟨a, ha⟩ : ∃ a : G2 Ω, a =ᵐ[volume.restrict Ω] (fun x => ψ x • v) := ⟨_, m1.coeFn_toLp⟩
  obtain ⟨b, hb⟩ : ∃ b : L2 Ω, b =ᵐ[volume.restrict Ω] (fun x => fderiv ℝ ψ x v) :=
    ⟨_, m2.coeFn_toLp⟩
  refine ⟨a, b, ha, fun q hq => ?_⟩
  have cl : IsClosed {q : L2 Ω × G2 Ω | ⟪a, q.2⟫ + ⟪b, q.1⟫ = 0} :=
    isClosed_eq ((continuous_const.inner continuous_snd).add
      (continuous_const.inner continuous_fst)) continuous_const
  refine closure_minimal ?_ cl hq
  rintro r ⟨φ, hφ, r1, r2⟩
  have e1 : ⟪a, r.2⟫ = ∫ x, ψ x * fderiv ℝ φ x v := by
    rw [L2.inner_def]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψ.inside h), zero_mul]))
    refine integral_congr_ae ?_
    filter_upwards [ha, r2] with x a b
    rw [a, b, real_inner_smul_left, real_inner_comm]
    exact congrArg (ψ x * ·) InnerProductSpace.toDual_symm_apply
  have e2 : ⟪b, r.1⟫ = ∫ x, fderiv ℝ ψ x v * φ x := by
    rw [L2.inner_def]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.inside h), mul_zero]))
    refine integral_congr_ae ?_
    filter_upwards [hb, r1] with x a b
    rw [a, b]; exact mul_comm _ _
  have cφ := hφ.smooth.continuous
  have cψ := hψ.smooth.continuous
  have cd' : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  change ⟪a, r.2⟫ + ⟪b, r.1⟫ = 0
  rw [e1, e2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((cd.mul cφ).integrable_of_hasCompactSupport hφ.compact.mul_left)
    ((cψ.mul cd').integrable_of_hasCompactSupport hψ.compact.mul_right)
    ((cψ.mul cφ).integrable_of_hasCompactSupport hφ.compact.mul_left)
    (fun x _ => hψ.smooth.differentiable (by simp) x)
    (fun x _ => hφ.smooth.differentiable (by simp) x)]
  exact neg_add_cancel _

/-- An element of `H¹₀(Ω)` is determined by the function `u`: the second component is the weak
gradient of the first. -/
theorem gradient_unique (o : IsOpen Ω) {p : L2 Ω × G2 Ω} (hp : p ∈ H Ω) (h : p.1 = 0) :
    p.2 = 0 := by
  have orth : ∀ ψ, Test Ω ψ → ∫ x, ψ x • p.2 x = 0 := by
    intro ψ hψ
    have i1 : Integrable (fun x => ψ x • p.2 x) (volume.restrict Ω) :=
      memLp_one_iff_integrable.mp (MemLp.smul (p := 2) (q := 2) (hψ.memLp Ω) (Lp.memLp p.2))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψ.inside h), zero_smul])]
    refine ext_inner_left ℝ fun v => ?_
    obtain ⟨a, b, ha, hab⟩ := by_parts hψ v
    have z := hab p hp
    rw [h, inner_zero_right, add_zero, L2.inner_def] at z
    rw [← integral_inner i1, inner_zero_right, ← z]
    refine integral_congr_ae ?_
    filter_upwards [ha] with x e
    rw [e, real_inner_smul_left, real_inner_smul_right]
  have loc : LocallyIntegrableOn p.2 Ω volume := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((Lp.memLp p.2).locallyIntegrable (by norm_num))
  have := o.ae_eq_zero_of_integral_contDiff_smul_eq_zero loc fun ψ s c i => orth ψ ⟨s, c, i⟩
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact (ae_restrict_iff' o.measurableSet).mpr this

/-- `e₀, e₁, …` is an orthonormal basis of `L²(Ω)` in `H¹₀(Ω)`, the numbers `l₀ ≤ l₁ ≤ ⋯` are
positive and tend to infinity, and `a(e_k, v) = l_k ∫ e_k v` for all `v` in `H¹₀(Ω)`. Here `g k`
is the gradient of `e k`. -/
structure IsTones (Ω : Set E) (e : HilbertBasis ℕ ℝ (L2 Ω)) (g : ℕ → G2 Ω) (l : ℕ → ℝ) :
    Prop where
  pos : ∀ k, 0 < l k
  mono : Monotone l
  tends : Tendsto l atTop atTop
  mem : ∀ k, (e k, g k) ∈ H Ω
  weak : ∀ k, ∀ v ∈ H Ω, ⟪g k, v.2⟫ = l k * ⟪e k, v.1⟫

/-- The `u` in `H¹₀(Ω)` with `a(u, v) = t ∫ u v` for all `v` in `H¹₀(Ω)`. -/
def eigenspace (Ω : Set E) (t : ℝ) : Submodule ℝ (L2 Ω × G2 Ω) where
  carrier := {u | u ∈ H Ω ∧ ∀ v ∈ H Ω, ⟪u.2, v.2⟫ = t * ⟪u.1, v.1⟫}
  zero_mem' := ⟨(H Ω).zero_mem, fun v _ => by simp⟩
  add_mem' := fun a b => ⟨(H Ω).add_mem a.1 b.1, fun v hv => by
    simp only [Prod.snd_add, Prod.fst_add, inner_add_left, a.2 v hv, b.2 v hv]; ring⟩
  smul_mem' := fun c _ a => ⟨(H Ω).smul_mem c a.1, fun v hv => by
    simp only [Prod.smul_snd, Prod.smul_fst, real_inner_smul_left, a.2 v hv]; ring⟩

/-- An element of an eigenspace with the first component `0` is `0`. -/
lemma eigen_zero {t : ℝ} {u : L2 Ω × G2 Ω} (h : u ∈ eigenspace Ω t) (z : u.1 = 0) : u = 0 := by
  have := h.2 u h.1
  rw [z, inner_zero_left, mul_zero] at this
  exact Prod.ext z (inner_self_eq_zero.mp this)

section
variable {e : HilbertBasis ℕ ℝ (L2 Ω)} {g : ℕ → G2 Ω} {l : ℕ → ℝ} (T : IsTones Ω e g l)
include T

lemma finite_le (t : ℝ) : {k | l k ≤ t}.Finite := by
  obtain ⟨n, hn⟩ := (T.tends.eventually_gt_atTop t).exists_forall_of_atTop
  exact (finite_lt_nat n).subset fun k hk => by
    by_contra h; exact absurd hk (not_le.mpr (hn k (not_lt.mp h)))

/-- Step 1. The multiplicity of `t` is the dimension of the eigenspace. -/
theorem multiplicity (t : ℝ) : FiniteDimensional ℝ (eigenspace Ω t) ∧
    finrank ℝ (eigenspace Ω t) = {k | l k = t}.ncard := by
  have fin : {k | l k = t}.Finite := (finite_le T t).subset fun k hk => le_of_eq hk
  have := fin.fintype
  let w : {k | l k = t} → L2 Ω × G2 Ω := fun k => (e k, g k)
  have zero : ∀ u ∈ eigenspace Ω t, ∀ k, l k ≠ t → ⟪e k, u.1⟫ = 0 := by
    intro u hu k ne
    have a := hu.2 _ (T.mem k)
    have b := T.weak k u hu.1
    rw [real_inner_comm] at a
    have : (l k - t) * ⟪e k, u.1⟫ = 0 := by
      rw [sub_mul, ← b, a, real_inner_comm u.1]; ring
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ne)
  have inE : ∀ k, w k ∈ eigenspace Ω t := fun k => ⟨T.mem k, fun v hv => by
    rw [← show l k = t from k.2]; exact T.weak k v hv⟩
  have sp : eigenspace Ω t = Submodule.span ℝ (range w) := by
    apply le_antisymm
    · intro u hu
      have s : u.1 = ∑ k : {k | l k = t}, ⟪e k, u.1⟫ • e k := by
        have h1 := e.hasSum_repr u.1
        simp only [e.repr_apply_apply] at h1
        refine h1.unique ?_
        have : HasSum (fun k => ⟪e k, u.1⟫ • e k) (∑ k ∈ fin.toFinset, ⟪e k, u.1⟫ • e k) :=
          hasSum_sum_of_ne_finset_zero (fun k hk => by
            rw [zero u hu k (by simpa using hk), zero_smul])
        convert this using 1
        exact (Finset.sum_subtype (p := fun k => k ∈ {k | l k = t}) fin.toFinset
          (fun x => fin.mem_toFinset) (fun k => ⟪e k, u.1⟫ • e k)).symm
      have d : u = ∑ k : {k | l k = t}, ⟪e k, u.1⟫ • w k := by
        rw [← sub_eq_zero]
        refine eigen_zero (t := t) ((eigenspace Ω t).sub_mem hu
          ((eigenspace Ω t).sum_mem fun k _ => (eigenspace Ω t).smul_mem _ (inE k))) ?_
        rw [Prod.fst_sub, Prod.fst_sum, sub_eq_zero]
        exact s
      rw [d]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact inE k
  have li : LinearIndependent ℝ w := by
    refine LinearIndependent.of_comp (LinearMap.fst ℝ (L2 Ω) (G2 Ω)) ?_
    exact e.orthonormal.linearIndependent.comp _ Subtype.val_injective
  rw [sp]
  refine ⟨FiniteDimensional.span_of_finite ℝ (finite_range w), ?_⟩
  rw [finrank_span_eq_card li, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- Step 2. The energy is at least `∑ l_k c_k²`, by Bessel's inequality for the functions
`l_k^{-1/2} e_k`, which are orthonormal for the energy. -/
lemma bessel {u : L2 Ω × G2 Ω} (hu : u ∈ H Ω) :
    Summable (fun k => l k * ⟪e k, u.1⟫^2) ∧ ∑' k, l k * ⟪e k, u.1⟫^2 ≤ ⟪u.2, u.2⟫ := by
  let v : ℕ → G2 Ω := fun k => (√(l k))⁻¹ • g k
  have sq : ∀ k, √(l k) * √(l k) = l k := fun k => Real.mul_self_sqrt (T.pos k).le
  have ps : ∀ k, 0 < √(l k) := fun k => Real.sqrt_pos.mpr (T.pos k)
  have on : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have : ⟪v i, v j⟫ = (√(l i))⁻¹ * ((√(l j))⁻¹ * (l i * ⟪e i, e j⟫)) := by
      simp only [v, real_inner_smul_left, real_inner_smul_right]
      rw [T.weak i _ (T.mem j)]
      ring
    rw [this, orthonormal_iff_ite.mp e.orthonormal i j]
    split_ifs with h
    · subst h
      have := (ps i).ne'
      nth_rw 3 [← sq i]
      field_simp
    · simp
  have co : ∀ k, ‖⟪v k, u.2⟫‖^2 = l k * ⟪e k, u.1⟫^2 := by
    intro k
    have := (T.pos k).ne'
    rw [Real.norm_eq_abs, sq_abs]
    simp only [v, real_inner_smul_left]
    rw [T.weak k u hu, mul_pow, inv_pow, Real.sq_sqrt (T.pos k).le]
    field_simp
  have a := on.inner_products_summable (x := u.2)
  have b := on.tsum_inner_products_le (x := u.2)
  simp_rw [co] at a b
  exact ⟨a, by rwa [real_inner_self_eq_norm_sq]⟩

/-- Step 2. A space of functions with little energy is not larger than the number of low tones. -/
theorem little_energy (t : ℝ) (V : Submodule ℝ (L2 Ω × G2 Ω)) [FiniteDimensional ℝ V]
    (hV : V ≤ H Ω) (en : ∀ u ∈ V, ⟪u.2, u.2⟫ ≤ t * ⟪u.1, u.1⟫) :
    finrank ℝ V ≤ {k | l k ≤ t}.ncard := by
  have fin := finite_le T t
  have := fin.fintype
  by_contra! big
  let c : V →ₗ[ℝ] ({k | l k ≤ t} → ℝ) :=
    LinearMap.pi fun k => ((innerSL ℝ (e k)).toLinearMap ∘ₗ LinearMap.fst ℝ _ _) ∘ₗ V.subtype
  have ker : LinearMap.ker c ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rwa [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).mp ker
  have low : ∀ k, l k ≤ t → ⟪e k, u.1.1⟫ = 0 := fun k hk =>
    congrFun (LinearMap.mem_ker.mp hu) ⟨k, hk⟩
  obtain ⟨s, b⟩ := bessel T (hV u.2)
  have par : HasSum (fun k => ⟪e k, u.1.1⟫^2) ⟪u.1.1, u.1.1⟫ := by
    have := e.hasSum_norm_inner_sq u.1.1
    simpa [real_inner_self_eq_norm_sq] using this
  obtain ⟨j, hj⟩ : ∃ j, ⟪e j, u.1.1⟫ ≠ 0 := by
    by_contra! h
    have z : ⟪u.1.1, u.1.1⟫ = 0 := by
      refine par.unique ?_
      simp [h]
    have k := en u u.2
    rw [z, mul_zero] at k
    refine u0 (Subtype.ext (Prod.ext (inner_self_eq_zero.mp z) (inner_self_eq_zero.mp
      (le_antisymm k real_inner_self_nonneg))))
  have lt : t * ⟪u.1.1, u.1.1⟫ < ∑' k, l k * ⟪e k, u.1.1⟫^2 := by
    rw [← par.tsum_eq, ← tsum_mul_left]
    refine Summable.tsum_lt_tsum (i := j) (fun k => ?_) ?_ (par.summable.mul_left t) s
    · by_cases hk : l k ≤ t
      · simp [low k hk]
      · exact mul_le_mul_of_nonneg_right (not_le.mp hk).le (sq_nonneg _)
    · refine mul_lt_mul_of_pos_right ?_ (by positivity)
      by_contra h
      exact hj (low j (not_lt.mp h))
  exact absurd (en u u.2) (not_le.mpr (lt.trans_le b))

end

/-- geo.drums.tones.proof. The multiplicity of `t` in the list is the dimension of the space of
all `u` in `H¹₀(Ω)` with `a(u, v) = t ∫ u v`, and a subspace of `H¹₀(Ω)` with
`a(u, u) ≤ t ∫ u²` has at most the dimension `N(t)`. -/
theorem tones {e : HilbertBasis ℕ ℝ (L2 Ω)} {g : ℕ → G2 Ω} {l : ℕ → ℝ} (T : IsTones Ω e g l) :
    (∀ t, FiniteDimensional ℝ (eigenspace Ω t) ∧
      finrank ℝ (eigenspace Ω t) = {k | l k = t}.ncard) ∧
    (∀ t, {k | l k ≤ t}.Finite ∧ ∀ V : Submodule ℝ (L2 Ω × G2 Ω), FiniteDimensional ℝ V →
      V ≤ H Ω → (∀ u ∈ V, ⟪u.2, u.2⟫ ≤ t * ⟪u.1, u.1⟫) → finrank ℝ V ≤ {k | l k ≤ t}.ncard) :=
  ⟨multiplicity T, fun t => ⟨finite_le T t, fun V _ hV en => little_energy T t V hV en⟩⟩

/-- Two lists in increasing order with the same multiplicities are equal. -/
theorem same_list {l m : ℕ → ℝ} (hl : Monotone l) (hm : Monotone m)
    (fl : ∀ t, {k | l k = t}.Finite) (fm : ∀ t, {k | m k = t}.Finite)
    (h : ∀ t, {k | l k = t}.ncard = {k | m k = t}.ncard) : l = m := by
  have key : ∀ {l m : ℕ → ℝ}, Monotone m → (∀ t, {k | l k = t}.Finite) →
      (∀ t, {k | l k = t}.ncard = {k | m k = t}.ncard) → ∀ n, (∀ k < n, l k = m k) →
      ¬ l n < m n := by
    intro l m hm fl h n ih lt
    have : {k | m k = l n} ⊂ {k | l k = l n} := by
      refine ⟨fun k hk => ?_, fun s => absurd (s (rfl : l n = l n)) lt.ne'⟩
      have : k < n := by
        by_contra ge
        exact absurd (hm (not_lt.mp ge)) (not_le.mpr (by rw [show m k = l n from hk]; exact lt))
      exact (ih k this).trans hk
    exact absurd (h (l n)) (ncard_lt_ncard this (fl _)).ne'
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    exact le_antisymm (not_lt.mp (key hl fm (fun t => (h t).symm) n fun k hk => (ih k hk).symm))
      (not_lt.mp (key hm fl h n ih))

end Arche.Lessons.GeoPlane.Tones

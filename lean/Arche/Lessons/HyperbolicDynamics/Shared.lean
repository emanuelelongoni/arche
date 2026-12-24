import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! # Hyperbolic linear maps, adapted norms and the basic fixed point equation

The norm of a normed space `E` is *adapted* to `A` when it satisfies the inequalities of
`top.hyperbolic-dynamics.splitting`. As `E` is an arbitrary normed space, a theorem about an adapted
norm on `ℝⁿ` is a theorem about such a space `E`. -/

namespace Arche.Lessons.HyperbolicDynamics

open Filter Topology BoundedContinuousFunction

section Defs
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- An invertible linear map is hyperbolic if no complex zero of its characteristic polynomial,
that is, no complex eigenvalue, has absolute value one. -/
def Hyperbolic [Module.Finite ℝ E] (A : E ≃L[ℝ] E) : Prop :=
  ∀ μ : ℂ, Polynomial.aeval μ (A : E →L[ℝ] E).toLinearMap.charpoly = 0 → ‖μ‖ ≠ 1

variable [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]

/-- The stable space: all vectors whose forward images tend to zero. -/
def stable (A : E ≃L[ℝ] E) : Submodule ℝ E where
  carrier := {x | Tendsto (fun k : ℕ => A^[k] x) atTop (𝓝 0)}
  zero_mem' := by
    have h (k : ℕ) : A^[k] 0 = 0 := Function.iterate_fixed (map_zero A) k
    simpa [h] using tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    have h (k : ℕ) : A^[k] (x + y) = A^[k] x + A^[k] y := by
      induction k generalizing x y with
      | zero => rfl
      | succ k ih =>
        simp only [Function.iterate_succ_apply', ih hx hy, map_add]
    simpa [h] using Tendsto.add hx hy
  smul_mem' := by
    intro c x hx
    have h (k : ℕ) : A^[k] (c • x) = c • A^[k] x := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply', ih, map_smul]
    simpa [h] using Tendsto.const_smul hx c

/-- The unstable space: all vectors whose backward images tend to zero. -/
def unstable (A : E ≃L[ℝ] E) : Submodule ℝ E := stable A.symm

theorem mem_stable {A : E ≃L[ℝ] E} {x : E} :
    x ∈ stable A ↔ Tendsto (fun k : ℕ => A^[k] x) atTop (𝓝 0) := Iff.rfl

theorem mem_unstable {A : E ≃L[ℝ] E} {x : E} :
    x ∈ unstable A ↔ Tendsto (fun k : ℕ => A.symm^[k] x) atTop (𝓝 0) := Iff.rfl

theorem map_mem_stable {A : E ≃L[ℝ] E} {x : E} (h : x ∈ stable A) : A x ∈ stable A := by
  rw [mem_stable] at *
  exact h.comp (tendsto_add_atTop_nat 1)

theorem symm_mem_stable {A : E ≃L[ℝ] E} {x : E} (h : x ∈ stable A) : A.symm x ∈ stable A := by
  rw [mem_stable] at *
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  simpa only [Function.iterate_succ_apply, A.apply_symm_apply] using h

theorem map_mem_unstable {A : E ≃L[ℝ] E} {x : E} (h : x ∈ unstable A) : A x ∈ unstable A :=
  symm_mem_stable (A := A.symm) h

theorem symm_mem_unstable {A : E ≃L[ℝ] E} {x : E} (h : x ∈ unstable A) :
    A.symm x ∈ unstable A := map_mem_stable (A := A.symm) h

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of `E` is adapted to `A` with the factor `lam`. -/
structure Adapted (A : E ≃L[ℝ] E) (lam : ℝ) : Prop where
  pos : 0 < lam
  lt_one : lam < 1
  compl : IsCompl (stable A) (unstable A)
  norm_add : ∀ x ∈ stable A, ∀ y ∈ unstable A, ‖x + y‖ = max ‖x‖ ‖y‖
  contr : ∀ x ∈ stable A, ‖A x‖ ≤ lam * ‖x‖
  expand : ∀ y ∈ unstable A, ‖A.symm y‖ ≤ lam * ‖y‖

namespace Adapted
variable {A : E ≃L[ℝ] E} {lam : ℝ}

theorem symm (h : Adapted A lam) : Adapted A.symm lam where
  pos := h.pos
  lt_one := h.lt_one
  compl := h.compl.symm
  norm_add x hx y hy := by rw [add_comm, max_comm]; exact h.norm_add y hy x hx
  contr := h.expand
  expand := h.contr

private theorem decomp (h : Adapted A lam) (x : E) :
    ‖x‖ = max ‖(Submodule.projection _ _ h.compl) x‖ ‖x - (Submodule.projection _ _ h.compl) x‖ := by
  have h1 : (Submodule.projection _ _ h.compl) x ∈ stable A := (Submodule.projection_apply_mem h.compl) x
  have h2 : x - (Submodule.projection _ _ h.compl) x ∈ unstable A := by
    rw [← (Submodule.projection_apply_eq_zero_iff h.compl), map_sub,
      (Submodule.projection_apply_of_mem_left h.compl) h1, sub_self]
  rw [← h.norm_add _ h1 _ h2, add_sub_cancel]

/-- The projection to the stable space along the unstable one. -/
noncomputable def ps (h : Adapted A lam) : E →L[ℝ] E :=
  (Submodule.projection _ _ h.compl).mkContinuous 1 fun x => by
    rw [one_mul, h.decomp x]; exact le_max_left _ _

/-- The projection to the unstable space along the stable one. -/
noncomputable def pu (h : Adapted A lam) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - h.ps

theorem ps_add_pu (h : Adapted A lam) (x : E) : h.ps x + h.pu x = x := by simp [pu]

theorem ps_mem (h : Adapted A lam) (x : E) : h.ps x ∈ stable A :=
  (Submodule.projection_apply_mem h.compl) x

theorem ps_eq_self (h : Adapted A lam) {x : E} (hx : x ∈ stable A) : h.ps x = x :=
  (Submodule.projection_apply_of_mem_left h.compl) hx

theorem ps_eq_zero (h : Adapted A lam) {x : E} : h.ps x = 0 ↔ x ∈ unstable A :=
  (Submodule.projection_apply_eq_zero_iff h.compl)

theorem pu_mem (h : Adapted A lam) (x : E) : h.pu x ∈ unstable A := by
  rw [← h.ps_eq_zero]
  simp [pu, h.ps_eq_self (h.ps_mem x)]

theorem pu_eq_self (h : Adapted A lam) {x : E} (hx : x ∈ unstable A) : h.pu x = x := by
  simp [pu, h.ps_eq_zero.2 hx]

theorem pu_eq_zero (h : Adapted A lam) {x : E} (hx : x ∈ stable A) : h.pu x = 0 := by
  simp [pu, h.ps_eq_self hx]

theorem norm_eq (h : Adapted A lam) (x : E) : ‖x‖ = max ‖h.ps x‖ ‖h.pu x‖ := by
  rw [← h.norm_add _ (h.ps_mem x) _ (h.pu_mem x), h.ps_add_pu]

theorem norm_ps_le (h : Adapted A lam) (x : E) : ‖h.ps x‖ ≤ ‖x‖ :=
  (le_max_left _ _).trans (h.norm_eq x).ge

theorem norm_pu_le (h : Adapted A lam) (x : E) : ‖h.pu x‖ ≤ ‖x‖ :=
  (le_max_right _ _).trans (h.norm_eq x).ge

/-- Two vectors with the same stable and the same unstable part are equal. -/
theorem ext (h : Adapted A lam) {x y : E} (hs : h.ps x = h.ps y) (hu : h.pu x = h.pu y) :
    x = y := by rw [← h.ps_add_pu x, ← h.ps_add_pu y, hs, hu]

theorem ps_map (h : Adapted A lam) (x : E) : h.ps (A x) = A (h.ps x) := by
  conv_lhs => rw [← h.ps_add_pu x]
  rw [map_add, map_add, h.ps_eq_self (map_mem_stable (h.ps_mem x)),
    h.ps_eq_zero.2 (map_mem_unstable (h.pu_mem x)), add_zero]

theorem pu_map (h : Adapted A lam) (x : E) : h.pu (A x) = A (h.pu x) := by
  simp [pu, h.ps_map]

theorem ps_symm (h : Adapted A lam) (x : E) : h.ps (A.symm x) = A.symm (h.ps x) := by
  apply A.injective; rw [← h.ps_map]; simp

theorem pu_symm (h : Adapted A lam) (x : E) : h.pu (A.symm x) = A.symm (h.pu x) := by
  apply A.injective; rw [← h.pu_map]; simp

theorem norm_map_ps (h : Adapted A lam) (x : E) : ‖A (h.ps x)‖ ≤ lam * ‖x‖ :=
  (h.contr _ (h.ps_mem x)).trans (mul_le_mul_of_nonneg_left (h.norm_ps_le x) h.pos.le)

theorem norm_symm_pu (h : Adapted A lam) (x : E) : ‖A.symm (h.pu x)‖ ≤ lam * ‖x‖ :=
  (h.expand _ (h.pu_mem x)).trans (mul_le_mul_of_nonneg_left (h.norm_pu_le x) h.pos.le)

/-- The norm of a vector given by its stable part `a` and its unstable part `b`. -/
theorem norm_ps_add_le (h : Adapted A lam) {a b : E} {c : ℝ} (ha : a ∈ stable A)
    (hb : b ∈ unstable A) (hac : ‖a‖ ≤ c) (hbc : ‖b‖ ≤ c) : ‖a + b‖ ≤ c := by
  rw [h.norm_add a ha b hb]; exact max_le hac hbc

/-- The estimate for a bounded solution of `d (σ i) = A (d i) + z i`: the stable part is computed
forwards and the unstable part backwards. -/
theorem bound (h : Adapted A lam) {ι : Type*} (σ : ι ≃ ι) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hlt : lam + ε < 1) (d z : ι → E) (hb : ∃ C, ∀ i, ‖d i‖ ≤ C)
    (hz : ∀ i, ‖z i‖ ≤ ε * ‖d i‖ + δ) (hd : ∀ i, d (σ i) = A (d i) + z i) (i : ι) :
    ‖d i‖ ≤ δ / (1 - lam - ε) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨C, hC⟩ := hb
  have hbd : BddAbove (Set.range fun i => ‖d i‖) := ⟨C, by rintro _ ⟨i, rfl⟩; exact hC i⟩
  set S := ⨆ i, ‖d i‖
  have hS (i) : ‖d i‖ ≤ S := le_ciSup hbd i
  have hz' (i) : ‖z i‖ ≤ ε * S + δ :=
    (hz i).trans (by gcongr; exact hS i)
  have h0 : 0 ≤ ε * S + δ := (norm_nonneg _).trans (hz' i)
  have key : S ≤ (lam + ε) * S + δ := by
    refine ciSup_le fun i => ?_
    rw [h.norm_eq]
    refine max_le ?_ ?_
    · obtain ⟨j, rfl⟩ := σ.surjective i
      rw [hd, map_add, h.ps_map]
      calc _ ≤ lam * ‖d j‖ + ‖z j‖ :=
            (norm_add_le _ _).trans (add_le_add (h.norm_map_ps _) (h.norm_ps_le _))
        _ ≤ lam * S + (ε * S + δ) := by
            gcongr
            · exact h.pos.le
            · exact hS j
            · exact hz' j
        _ = _ := by ring
    · have e : d i = A.symm (d (σ i) - z i) := by rw [hd]; simp
      rw [e, h.pu_symm]
      calc _ ≤ lam * ‖d (σ i) - z i‖ := h.norm_symm_pu _
        _ ≤ lam * (S + (ε * S + δ)) := by
            refine mul_le_mul_of_nonneg_left ?_ h.pos.le
            exact (norm_sub_le _ _).trans (add_le_add (hS _) (hz' i))
        _ ≤ _ := by nlinarith [h.lt_one]
  rw [le_div_iff₀ (by linarith)]
  nlinarith [hS i]

/-- Uniqueness of the bounded solution of `v (σ i) = A (v i) + w i (v i)`. -/
theorem unique (h : Adapted A lam) {ι : Type*} (σ : ι ≃ ι) {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : lam + ε < 1) (w : ι → E → E) (hw : ∀ i x y, ‖w i x - w i y‖ ≤ ε * ‖x - y‖)
    {v v' : ι → E} (hb : ∃ C, ∀ i, ‖v i‖ ≤ C) (hb' : ∃ C, ∀ i, ‖v' i‖ ≤ C)
    (hv : ∀ i, v (σ i) = A (v i) + w i (v i)) (hv' : ∀ i, v' (σ i) = A (v' i) + w i (v' i)) :
    v = v' := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨C', hC'⟩ := hb'
  funext i
  have := h.bound σ (δ := 0) hε hlt (fun i => v i - v' i) (fun i => w i (v i) - w i (v' i))
    ⟨C + C', fun i => (norm_sub_le _ _).trans (add_le_add (hC i) (hC' i))⟩
    (fun i => by simpa using hw i _ _)
    (fun i => by simp only [hv, hv', map_sub]; abel) i
  rw [zero_div] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- The equation `v (σ i) = A (v i) + w i (v i)` has a bounded continuous solution. It is the fixed
point of `(T v)ˢ (σ i) = (A v i + w i (v i))ˢ`, `(T v)ᵘ i = A⁻¹ (v (σ i) - w i (v i))ᵘ`, and `T` is a
contraction with the factor `lam + ε`. With the discrete topology on `ι` no continuity is asked. -/
theorem solve (h : Adapted A lam) [CompleteSpace E] {ι : Type*} [TopologicalSpace ι] (σ : ι ≃ₜ ι)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hlt : lam + ε < 1) (w : ι → E → E)
    (hc : Continuous (Function.uncurry w))
    (hw : ∀ i x y, ‖w i x - w i y‖ ≤ ε * ‖x - y‖) (h0 : ∀ i, ‖w i 0‖ ≤ δ) :
    ∃ v : ι →ᵇ E, ∀ i, v (σ i) = A (v i) + w i (v i) := by
  have hw0 (i x) : ‖w i x‖ ≤ ε * ‖x‖ + δ := by
    have := norm_add_le (w i x - w i 0) (w i 0)
    rw [sub_add_cancel] at this
    refine this.trans (add_le_add ?_ (h0 i))
    simpa using hw i x 0
  let t (v : ι → E) (i : ι) : E :=
    h.ps (A (v (σ.symm i)) + w (σ.symm i) (v (σ.symm i))) + A.symm (h.pu (v (σ i) - w i (v i)))
  have tu (v : ι → E) (i : ι) : A.symm (h.pu (v (σ i) - w i (v i))) ∈ unstable A :=
    symm_mem_unstable (h.pu_mem _)
  have tc (v : ι →ᵇ E) : Continuous (t v) := by
    have c1 : Continuous fun i => w i (v i) := hc.comp (continuous_id.prodMk v.continuous)
    have c2 : Continuous fun i => w (σ.symm i) (v (σ.symm i)) := c1.comp σ.symm.continuous
    have c3 := v.continuous.comp σ.symm.continuous
    have c4 := v.continuous.comp σ.continuous
    exact (h.ps.continuous.comp ((A.continuous.comp c3).add c2)).add
      (A.symm.continuous.comp (h.pu.continuous.comp (c4.sub c1)))
  have tb (v : ι →ᵇ E) (i) : ‖t v i‖ ≤ ‖v‖ + (ε * ‖v‖ + δ) := by
    have b (i) : ‖w i (v i)‖ ≤ ε * ‖v‖ + δ :=
      (hw0 i _).trans (by gcongr; exact v.norm_coe_le_norm i)
    refine h.norm_ps_add_le (h.ps_mem _) (tu v i) ?_ ?_
    · rw [map_add, h.ps_map]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((h.norm_ps_le _).trans (b _)))
      refine (h.norm_map_ps _).trans ?_
      nlinarith [v.norm_coe_le_norm (σ.symm i), h.lt_one, h.pos, norm_nonneg (v (σ.symm i))]
    · refine (h.norm_symm_pu _).trans ?_
      have := (norm_sub_le (v (σ i)) (w i (v i))).trans
        (add_le_add (v.norm_coe_le_norm (σ i)) (b i))
      nlinarith [h.lt_one, h.pos, norm_nonneg (v (σ i) - w i (v i))]
  let T (v : ι →ᵇ E) : ι →ᵇ E := .ofNormedAddCommGroup (t v) (tc v) _ (tb v)
  have hT : ContractingWith ⟨lam + ε, by linarith [h.pos]⟩ T := by
    refine ⟨by exact_mod_cast hlt, LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change _ ≤ (lam + ε) * _
    have hp : 0 ≤ (lam + ε) * ‖v - v'‖ := by have := h.pos; positivity
    refine (norm_le hp).2 fun i => ?_
    have b (i) : ‖v i - v' i‖ ≤ ‖v - v'‖ := (v - v').norm_coe_le_norm i
    have b' (i) : ‖w i (v i) - w i (v' i)‖ ≤ ε * ‖v - v'‖ :=
      (hw i _ _).trans (by gcongr; exact b i)
    have e : (T v - T v') i =
        h.ps (A (v (σ.symm i) - v' (σ.symm i)) +
          (w (σ.symm i) (v (σ.symm i)) - w (σ.symm i) (v' (σ.symm i)))) +
        A.symm (h.pu ((v (σ i) - v' (σ i)) - (w i (v i) - w i (v' i)))) := by
      change t v i - t v' i = _
      simp only [t, map_add, map_sub]; abel
    rw [e]
    refine h.norm_ps_add_le (h.ps_mem _) (symm_mem_unstable (h.pu_mem _)) ?_ ?_
    · rw [map_add, h.ps_map, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((h.norm_ps_le _).trans (b' _)))
      exact (h.norm_map_ps _).trans (mul_le_mul_of_nonneg_left (b _) h.pos.le)
    · refine (h.norm_symm_pu _).trans ?_
      have := (norm_sub_le (v (σ i) - v' (σ i)) (w i (v i) - w i (v' i))).trans
        (add_le_add (b (σ i)) (b' i))
      have h1 := mul_le_mul_of_nonneg_left this h.pos.le
      have h2 : 0 ≤ (1 - lam) * (ε * ‖v - v'‖) :=
        mul_nonneg (by linarith [h.lt_one]) (by positivity)
      nlinarith
  have : Nonempty (ι →ᵇ E) := ⟨0⟩
  let v := hT.fixedPoint
  have hv : T v = v := hT.fixedPoint_isFixedPt
  have hvi (i) : t v i = v i := DFunLike.congr_fun hv i
  refine ⟨v, fun i => h.ext ?_ ?_⟩
  · rw [← hvi (σ i)]
    simp only [t, σ.symm_apply_apply]
    rw [map_add, h.ps_eq_self (h.ps_mem _), h.ps_eq_zero.2 (tu v _), add_zero]
  · have := congrArg h.pu (hvi i)
    simp only [t] at this
    rw [map_add, h.pu_eq_zero (h.ps_mem _), zero_add, h.pu_eq_self (tu v i),
      ContinuousLinearEquiv.symm_apply_eq, map_sub, ← h.pu_map] at this
    rw [map_add, ← this]; abel

end Adapted

end Arche.Lessons.HyperbolicDynamics

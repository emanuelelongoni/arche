import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Arche.Lessons.HyperbolicDynamics.Hartman

/-! # The stable manifold

The norm of `E` is the adapted norm of the statement. -/

namespace Arche.Lessons.HyperbolicDynamics.StableManifold

open Filter Topology Metric BoundedContinuousFunction ZeroAtInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : E ≃L[ℝ] E} {lam ε : ℝ}

/-! ## Step 1: bounded orbits -/

/-- A bounded sequence with `d (k + 1) = A (d k) + z k` and small `z` is bounded by its first
stable coordinate. -/
theorem half_bound (h : Adapted A lam) (hε : 0 ≤ ε) (hlt : lam + ε < 1) (d z : ℕ → E)
    (hb : ∃ C, ∀ k, ‖d k‖ ≤ C) (hz : ∀ k, ‖z k‖ ≤ ε * ‖d k‖) (hd : ∀ k, d (k + 1) = A (d k) + z k)
    (k : ℕ) : ‖d k‖ ≤ ‖h.ps (d 0)‖ := by
  obtain ⟨C, hC⟩ := hb
  have hbd : BddAbove (Set.range fun k => ‖d k‖) := ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩
  set S := ⨆ k, ‖d k‖
  have hS (k) : ‖d k‖ ≤ S := le_ciSup hbd k
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hzS (k) : ‖z k‖ ≤ ε * S := (hz k).trans (by gcongr; exact hS k)
  have key : S ≤ max ‖h.ps (d 0)‖ ((lam + ε) * S) := by
    refine ciSup_le fun k => ?_
    rw [h.norm_eq]
    refine max_le ?_ (le_max_of_le_right ?_)
    · cases k with
      | zero => exact le_max_left _ _
      | succ k =>
        refine le_max_of_le_right ?_
        rw [hd, map_add, h.ps_map, add_mul]
        exact (norm_add_le _ _).trans (add_le_add ((h.norm_map_ps _).trans
          (mul_le_mul_of_nonneg_left (hS k) h.pos.le)) ((h.norm_ps_le _).trans (hzS k)))
    · have e : d k = A.symm (d (k + 1) - z k) := by rw [hd]; simp
      rw [e, h.pu_symm]
      refine (h.norm_symm_pu _).trans ?_
      have h1 := mul_le_mul_of_nonneg_left ((norm_sub_le (d (k + 1)) (z k)).trans
        (add_le_add (hS _) (hzS k))) h.pos.le
      have h2 : 0 ≤ (1 - lam) * (ε * S) := mul_nonneg (by linarith [h.lt_one]) (by positivity)
      nlinarith
  refine (hS k).trans ?_
  rcases le_max_iff.1 key with h1 | h1
  · exact h1
  · have : S = 0 := by nlinarith
    rw [this]; exact norm_nonneg _

/-- The map `T_ξ` on sequences: the stable coordinates are computed forwards from `ξ` and the
unstable ones backwards. -/
noncomputable def t (h : Adapted A lam) (φ : E → E) (ξ : E) (x : ℕ → E) (k : ℕ) : E :=
  (match k with | 0 => ξ | k + 1 => h.ps (A (x k) + φ (x k))) +
    A.symm (h.pu (x (k + 1) - φ (x k)))

/-- `T_ξ` is a contraction with the factor `lam + ε`. -/
theorem t_contract (h : Adapted A lam) (hε : 0 ≤ ε) {φ : E → E}
    (hφ : ∀ x y, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) (ξ : E) (x y : ℕ → E) {d : ℝ}
    (hd : ∀ k, ‖x k - y k‖ ≤ d) (k : ℕ) : ‖t h φ ξ x k - t h φ ξ y k‖ ≤ (lam + ε) * d := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd 0)
  have hp (k) : ‖φ (x k) - φ (y k)‖ ≤ ε * d := (hφ _ _).trans (by gcongr; exact hd k)
  have hun (k : ℕ) : ‖A.symm (h.pu (x (k + 1) - y (k + 1) - (φ (x k) - φ (y k))))‖ ≤
      (lam + ε) * d := by
    refine (h.norm_symm_pu _).trans ?_
    have h1 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hd (k + 1)) (hp k))) h.pos.le
    have h2 : 0 ≤ (1 - lam) * (ε * d) := mul_nonneg (by linarith [h.lt_one]) (by positivity)
    nlinarith
  cases k with
  | zero =>
    have e : t h φ ξ x 0 - t h φ ξ y 0 =
        A.symm (h.pu (x (0 + 1) - y (0 + 1) - (φ (x 0) - φ (y 0)))) := by
      simp only [t, map_sub]; abel
    rw [e]; exact hun 0
  | succ k =>
    have e : t h φ ξ x (k + 1) - t h φ ξ y (k + 1) =
        h.ps (A (x k - y k) + (φ (x k) - φ (y k))) +
        A.symm (h.pu (x (k + 1 + 1) - y (k + 1 + 1) - (φ (x (k + 1)) - φ (y (k + 1))))) := by
      simp only [t, map_sub, map_add]; abel
    rw [e]
    refine h.norm_ps_add_le (h.ps_mem _) (symm_mem_unstable (h.pu_mem _)) ?_ (hun _)
    rw [map_add, h.ps_map, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((h.norm_map_ps _).trans
      (mul_le_mul_of_nonneg_left (hd k) h.pos.le)) ((h.norm_ps_le _).trans (hp k)))

/-- The fixed points of `T_ξ` are the orbits of `A + φ` that begin with the stable coordinate
`ξ`. -/
theorem t_fixed (h : Adapted A lam) (φ : E → E) {ξ : E} (hξ : ξ ∈ stable A) (x : ℕ → E) :
    (∀ k, t h φ ξ x k = x k) ↔ (∀ k, x (k + 1) = A (x k) + φ (x k)) ∧ h.ps (x 0) = ξ := by
  have hu (v : E) : h.pu (A.symm (h.pu v)) = A.symm (h.pu v) :=
    h.pu_eq_self (symm_mem_unstable (h.pu_mem _))
  have hs (v : E) : h.ps (A.symm (h.pu v)) = 0 := h.ps_eq_zero.2 (symm_mem_unstable (h.pu_mem _))
  constructor
  · intro hx
    refine ⟨fun k => h.ext ?_ ?_, ?_⟩
    · rw [← hx (k + 1)]
      simp only [t]
      rw [map_add, hs, add_zero, h.ps_eq_self (h.ps_mem _)]
    · have h1 : h.pu (x k) = A.symm (h.pu (x (k + 1) - φ (x k))) := by
        conv_lhs => rw [← hx k]
        cases k with
        | zero => simp only [t]; rw [map_add, h.pu_eq_zero hξ, zero_add, hu]
        | succ k => simp only [t]; rw [map_add, h.pu_eq_zero (h.ps_mem _), zero_add, hu]
      rw [ContinuousLinearEquiv.eq_symm_apply, map_sub, ← h.pu_map] at h1
      rw [map_add, h1]; abel
    · rw [← hx 0]
      simp only [t]
      rw [map_add, hs, add_zero, h.ps_eq_self hξ]
  · rintro ⟨hx, h0⟩ k
    have h2 : (match k with | 0 => ξ | k + 1 => h.ps (A (x k) + φ (x k))) = h.ps (x k) := by
      cases k with
      | zero => exact h0.symm
      | succ k => simp only [hx k]
    have h1 : A.symm (h.pu (x (k + 1) - φ (x k))) = h.pu (x k) := by
      rw [hx k, add_sub_cancel_right, h.pu_map, A.symm_apply_apply]
    unfold t
    rw [h1, h2, h.ps_add_pu]

/-- Step 1: for every `ξ` in the stable space there is a bounded orbit of `A + φ` with the stable
coordinate `ξ`. -/
theorem exists_orbit [CompleteSpace E] (h : Adapted A lam) (hε : 0 ≤ ε) (hlt : lam + ε < 1)
    {φ : E → E} (hφ : ∀ x y, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) (hφ0 : φ 0 = 0) {ξ : E}
    (hξ : ξ ∈ stable A) :
    ∃ x : ℕ → E, (∃ C, ∀ k, ‖x k‖ ≤ C) ∧ (∀ k, x (k + 1) = A (x k) + φ (x k)) ∧ h.ps (x 0) = ξ := by
  have hb (x : ℕ →ᵇ E) (k : ℕ) : ‖t h φ ξ x k‖ ≤ (lam + ε) * ‖x‖ + ‖ξ‖ := by
    have h1 := t_contract h hε hφ ξ x (fun _ => 0) (d := ‖x‖)
      (fun k => by simpa using x.norm_coe_le_norm k) k
    have h2 : ‖t h φ ξ (fun _ => 0) k‖ ≤ ‖ξ‖ := by
      cases k <;> simp [t, hφ0]
    calc _ = ‖(t h φ ξ x k - t h φ ξ (fun _ => 0) k) + t h φ ξ (fun _ => 0) k‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
  let T (x : ℕ →ᵇ E) : ℕ →ᵇ E :=
    .ofNormedAddCommGroup (t h φ ξ x) continuous_of_discreteTopology _ (hb x)
  have hT : ContractingWith ⟨lam + ε, by linarith [h.pos]⟩ T := by
    refine ⟨by exact_mod_cast hlt, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change _ ≤ (lam + ε) * _
    have := h.pos
    exact (norm_le (by positivity)).2 fun k =>
      t_contract h hε hφ ξ x y (fun k => (x - y).norm_coe_le_norm k) k
  have : Nonempty (ℕ →ᵇ E) := ⟨0⟩
  let x := hT.fixedPoint
  have hx : T x = x := hT.fixedPoint_isFixedPt
  exact ⟨x, ⟨‖x‖, x.norm_coe_le_norm⟩, (t_fixed h φ hξ x).1 fun k => DFunLike.congr_fun hx k⟩

/-- Uniqueness in Step 1. -/
theorem orbit_unique (h : Adapted A lam) (hε : 0 ≤ ε) (hlt : lam + ε < 1)
    {φ : E → E} (hφ : ∀ x y, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) {x y : ℕ → E}
    (hbx : ∃ C, ∀ k, ‖x k‖ ≤ C) (hby : ∃ C, ∀ k, ‖y k‖ ≤ C)
    (hx : ∀ k, x (k + 1) = A (x k) + φ (x k)) (hy : ∀ k, y (k + 1) = A (y k) + φ (y k))
    (h0 : h.ps (x 0) = h.ps (y 0)) : x = y := by
  obtain ⟨C, hC⟩ := hbx
  obtain ⟨C', hC'⟩ := hby
  funext k
  have := half_bound h hε hlt (fun k => x k - y k) (fun k => φ (x k) - φ (y k))
    ⟨C + C', fun k => (norm_sub_le _ _).trans (add_le_add (hC k) (hC' k))⟩ (fun k => hφ _ _)
    (fun k => by simp only [hx, hy, map_sub]; abel) k
  rw [map_sub, h0, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- The estimates for a bounded orbit, in Steps 1 and 2. -/
theorem orbit_decay (h : Adapted A lam) (hε : 0 ≤ ε) (hlt : lam + ε < 1)
    {φ : E → E} (hφ : ∀ x y, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) (hφ0 : φ 0 = 0) {x : ℕ → E}
    (hbx : ∃ C, ∀ k, ‖x k‖ ≤ C) (hx : ∀ k, x (k + 1) = A (x k) + φ (x k)) :
    (∀ k, ‖x k‖ ≤ ‖h.ps (x 0)‖) ∧ ∀ k, ‖x k‖ ≤ (lam + ε) ^ k * ‖x 0‖ := by
  obtain ⟨C, hC⟩ := hbx
  have hz (y : E) : ‖φ y‖ ≤ ε * ‖y‖ := by simpa [hφ0] using hφ y 0
  have h1 (j : ℕ) : ‖x j‖ ≤ ‖h.ps (x j)‖ := by
    simpa using half_bound h hε hlt (fun k => x (j + k)) (fun k => φ (x (j + k)))
      ⟨C, fun k => hC _⟩ (fun k => hz _) (fun k => hx (j + k)) 0
  refine ⟨half_bound h hε hlt x (fun k => φ (x k)) ⟨C, hC⟩ (fun k => hz _) hx, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : ‖x (k + 1)‖ ≤ (lam + ε) * ‖x k‖ := by
      refine (h1 _).trans ?_
      rw [hx k, map_add, h.ps_map, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h.norm_map_ps _) ((h.norm_ps_le _).trans (hz _)))
    rw [pow_succ', mul_assoc]
    exact h2.trans (mul_le_mul_of_nonneg_left ih (by linarith [h.pos]))

/-! ## Step 3: sequences that tend to zero -/

/-- The space `Z` of the sequences that tend to `0`. -/
abbrev Z (E : Type*) [NormedAddCommGroup E] := C₀(ℕ, E)

/-- A sequence that tends to zero as an element of `Z`. -/
def mkZ (x : ℕ → E) (hx : Tendsto x atTop (𝓝 0)) : Z E :=
  ⟨⟨x, continuous_of_discreteTopology⟩, by rw [cocompact_eq_atTop]; exact hx⟩

omit [NormedSpace ℝ E] in
@[simp] theorem mkZ_apply (x : ℕ → E) (hx : Tendsto x atTop (𝓝 0)) (k : ℕ) : mkZ x hx k = x k := rfl

omit [NormedSpace ℝ E] in
theorem tendsto_Z (x : Z E) : Tendsto x atTop (𝓝 0) := by
  have := x.zero_at_infty'
  rwa [cocompact_eq_atTop] at this

omit [NormedSpace ℝ E] in
theorem norm_apply_le (x : Z E) (k : ℕ) : ‖x k‖ ≤ ‖x‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact x.toBCF.norm_coe_le_norm k

omit [NormedSpace ℝ E] in
theorem norm_Z_le (x : Z E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖x k‖ ≤ C) : ‖x‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact (norm_le hC).2 h

/-- A bounded linear operator of `Z` given by a formula. -/
noncomputable def op (f : (ℕ → E) →ₗ[ℝ] (ℕ → E)) (C : ℝ) (hC : 0 ≤ C)
    (h0 : ∀ x, Tendsto x atTop (𝓝 0) → Tendsto (f x) atTop (𝓝 0))
    (hf : ∀ (x : ℕ → E) (d : ℝ), (∀ k, ‖x k‖ ≤ d) → ∀ k, ‖f x k‖ ≤ C * d) : Z E →L[ℝ] Z E :=
  LinearMap.mkContinuous
    { toFun := fun x => mkZ (f x) (h0 x (tendsto_Z x))
      map_add' := fun x y => by
        ext k
        change f (x + y : Z E) k = f x k + f y k
        rw [FunLike.coe_add, map_add]; rfl
      map_smul' := fun c x => by
        ext k
        change f (c • x : Z E) k = c • f x k
        rw [FunLike.coe_smul, map_smul]; rfl }
    C fun x => norm_Z_le _ (by positivity) fun k => hf x _ (norm_apply_le x) k

@[simp] theorem op_apply (f : (ℕ → E) →ₗ[ℝ] (ℕ → E)) (C : ℝ) (hC h0 hf) (x : Z E) (k : ℕ) :
    op f C hC h0 hf x k = f x k := rfl

/-- The part of `T_0` that is linear in `x`. -/
noncomputable def L (h : Adapted A lam) : Z E →L[ℝ] Z E :=
  op { toFun := fun x k => (match k with | 0 => 0 | k + 1 => h.ps (A (x k))) +
          A.symm (h.pu (x (k + 1)))
       map_add' := fun x y => by funext k; cases k with
        | zero => simp
        | succ k => simp; abel
       map_smul' := fun c x => by funext k; cases k <;> simp }
    (lam + lam) (by linarith [h.pos])
    (fun x hx => by
      refine (tendsto_add_atTop_iff_nat 1).1 ?_
      have h1 := ((h.ps.continuous.comp A.continuous).tendsto 0).comp hx
      have h2 := ((A.symm.continuous.comp h.pu.continuous).tendsto 0).comp
        (hx.comp (tendsto_add_atTop_nat 2))
      simpa [Function.comp_def] using h1.add h2)
    (fun x d hd k => by
      have h2 := (h.norm_symm_pu (x (k + 1))).trans (mul_le_mul_of_nonneg_left (hd _) h.pos.le)
      have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd 0)
      rw [add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ h2)
      cases k with
      | zero => simpa using mul_nonneg h.pos.le hd0
      | succ k =>
        simp only [h.ps_map]
        exact (h.norm_map_ps _).trans (mul_le_mul_of_nonneg_left (hd _) h.pos.le))

/-- The part of `T_0` that is linear in the values of `φ`. -/
noncomputable def M (h : Adapted A lam) : Z E →L[ℝ] Z E :=
  op { toFun := fun w k => (match k with | 0 => 0 | k + 1 => h.ps (w k)) - A.symm (h.pu (w k))
       map_add' := fun x y => by funext k; cases k <;> (simp; abel)
       map_smul' := fun c x => by funext k; cases k <;> simp [smul_sub] }
    (1 + lam) (by linarith [h.pos])
    (fun x hx => by
      refine (tendsto_add_atTop_iff_nat 1).1 ?_
      have h1 := (h.ps.continuous.tendsto 0).comp hx
      have h2 := ((A.symm.continuous.comp h.pu.continuous).tendsto 0).comp
        (hx.comp (tendsto_add_atTop_nat 1))
      simpa [Function.comp_def] using h1.sub h2)
    (fun x d hd k => by
      have h2 := (h.norm_symm_pu (x k)).trans (mul_le_mul_of_nonneg_left (hd _) h.pos.le)
      have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd 0)
      rw [add_mul, one_mul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ h2)
      cases k with
      | zero => simpa using hd0
      | succ k => exact (h.norm_ps_le _).trans (hd _))

/-- The sequence `(ξ, 0, 0, …)`. -/
noncomputable def J (A : E ≃L[ℝ] E) : stable A →L[ℝ] Z E :=
  LinearMap.mkContinuous
    { toFun := fun ξ => mkZ (fun k => if k = 0 then (ξ : E) else 0)
        (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun k hk => by simp [hk]))
      map_add' := fun ξ η => by ext k; by_cases hk : k = 0 <;> simp [hk]
      map_smul' := fun c ξ => by ext k; by_cases hk : k = 0 <;> simp [hk] }
    1 fun ξ => norm_Z_le _ (by positivity) fun k => by
      by_cases hk : k = 0 <;> simp [hk]

@[simp] theorem J_apply (ξ : stable A) (k : ℕ) : J A ξ k = if k = 0 then (ξ : E) else 0 := rfl

/-- The operator `v ↦ (b k (v k))` for a bounded sequence `b` of linear maps. -/
noncomputable def mul (b : ℕ →ᵇ (E →L[ℝ] E)) : Z E →L[ℝ] Z E :=
  op { toFun := fun v k => b k (v k)
       map_add' := fun x y => by funext k; simp
       map_smul' := fun c x => by funext k; simp }
    ‖b‖ (norm_nonneg b)
    (fun x hx => squeeze_zero_norm (fun k => (b k).le_of_opNorm_le (b.norm_coe_le_norm k) (x k))
      (by simpa using hx.norm.const_mul ‖b‖))
    (fun x d hd k => ((b k).le_of_opNorm_le (b.norm_coe_le_norm k) (x k)).trans
      (mul_le_mul_of_nonneg_left (hd k) (norm_nonneg b)))

@[simp] theorem mul_apply (b : ℕ →ᵇ (E →L[ℝ] E)) (v : Z E) (k : ℕ) : mul b v k = b k (v k) := rfl

theorem norm_mul_sub_le (b b' : ℕ →ᵇ (E →L[ℝ] E)) : ‖mul b - mul b'‖ ≤ ‖b - b'‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (b - b')) fun v =>
    norm_Z_le _ (by positivity) fun k => by
      have := ((b - b') k).le_of_opNorm_le ((b - b').norm_coe_le_norm k) (v k)
      refine le_trans ?_ (this.trans (mul_le_mul_of_nonneg_left (norm_apply_le v k) (norm_nonneg (b - b'))))
      simp

/-- The map `x ↦ (φ (x k))` of `Z`. -/
def Φ {φ : E → E} (hc : Continuous φ) (h0 : φ 0 = 0) (x : Z E) : Z E :=
  mkZ (fun k => φ (x k)) (by simpa [h0, Function.comp_def] using (hc.tendsto 0).comp (tendsto_Z x))

/-- The bounded sequence of the derivatives of `φ` at the points of `x`. -/
noncomputable def der {φ' : E → E →L[ℝ] E} {C : ℝ} (hC : ∀ y, ‖φ' y‖ ≤ C) (x : Z E) :
    ℕ →ᵇ (E →L[ℝ] E) :=
  .ofNormedAddCommGroup (fun k => φ' (x k)) continuous_of_discreteTopology C fun _ => hC _

/-- On `Z_r` the map `x ↦ (φ (x k))` is differentiable with the derivative `v ↦ (Dφ (x k) (v k))`,
and the derivative depends continuously on `x`. -/
theorem Φ_deriv [FiniteDimensional ℝ E] {φ : E → E} (hc : Continuous φ) (h0 : φ 0 = 0)
    {φ' : E → E →L[ℝ] E} {C r : ℝ} (hC : ∀ y, ‖φ' y‖ ≤ C) (hc' : ContinuousOn φ' (closedBall 0 r))
    (hd : ∀ y ∈ ball (0 : E) r, HasFDerivAt φ (φ' y) y) (x : Z E) (hx : ‖x‖ < r) :
    HasFDerivAt (Φ hc h0) (mul (der hC x)) x ∧ ContinuousAt (fun x => mul (der hC x)) x := by
  have hxk (k : ℕ) : x k ∈ closedBall (0 : E) ‖x‖ := by simpa using norm_apply_le x k
  constructor
  · refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun η hη => ?_)
    obtain ⟨δ, hδ, h1⟩ := Hartman.uniform_approx hx hc' hd hη
    filter_upwards [closedBall_mem_nhds x hδ] with y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    refine norm_Z_le _ (by positivity) fun k => ?_
    have h2 : ‖y k - x k‖ ≤ ‖y - x‖ := norm_apply_le (y - x) k
    have h3 := (h1 (x k) (hxk k)).2 (y k - x k) 0 (h2.trans hy) (by simpa using hδ.le)
    rw [add_sub_cancel, add_zero, sub_zero] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left h2 hη.le)
  · refine (Metric.continuousAt_iff' (f := fun x : Z E => mul (der hC x))).2 fun η hη => ?_
    obtain ⟨δ, hδ, h1⟩ := Hartman.uniform_approx hx hc' hd (half_pos hη)
    filter_upwards [closedBall_mem_nhds x hδ] with y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    refine (dist_eq_norm (mul (der hC y)) (mul (der hC x))).trans_lt ?_
    refine (norm_mul_sub_le _ _).trans_lt (lt_of_le_of_lt ?_ (half_lt_self hη))
    refine (norm_le (half_pos hη).le).2 fun k => ?_
    have h2 : ‖y k - x k‖ ≤ ‖y - x‖ := norm_apply_le (y - x) k
    have h3 := (h1 (x k) (hxk k)).1 (y k - x k) (h2.trans hy)
    rwa [add_sub_cancel] at h3

/-- Step 3: the orbits depend on `ξ` in a continuously differentiable way. Here `X ξ` is the orbit
with the stable coordinate `ξ`, so that `X ξ - T_0 (X ξ) = J ξ`. -/
theorem smooth_orbit [FiniteDimensional ℝ E] (h : Adapted A lam) (hε : 0 ≤ ε) (hlt : lam + ε < 1)
    {φ : E → E} (hφ : ∀ x y, ‖φ x - φ y‖ ≤ ε * ‖x - y‖) (hφ0 : φ 0 = 0)
    {φ' : E → E →L[ℝ] E} {C r : ℝ} (hC : ∀ y, ‖φ' y‖ ≤ C) (hc' : ContinuousOn φ' (closedBall 0 r))
    (hd : ∀ y ∈ ball (0 : E) r, HasFDerivAt φ (φ' y) y) (h00 : φ' 0 = 0)
    (X : stable A → Z E) (hX : ∀ ξ k, X ξ (k + 1) = A (X ξ k) + φ (X ξ k))
    (hX0 : ∀ ξ, h.ps (X ξ 0) = ξ) (hXn : ∀ ξ, ‖X ξ‖ ≤ ‖ξ‖) :
    (∀ ξ : stable A, ‖ξ‖ < r → ContDiffAt ℝ 1 X ξ) ∧
      (0 < r → ∀ η, h.pu (fderiv ℝ X 0 η 0) = 0) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hc : Continuous φ := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨ε, hε⟩) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]; exact hφ x y
  let T₀ (x : Z E) : Z E := L h x + M h (Φ hc hφ0 x)
  have hT₀ (x : Z E) (k : ℕ) : T₀ x k = t h φ 0 x k := by
    change L h x k + M h (Φ hc hφ0 x) k = _
    simp only [L, M, op_apply, LinearMap.coe_mk, AddHom.coe_mk, t, Φ, mkZ_apply]
    cases k <;> (simp; abel)
  let D (x : Z E) : Z E →L[ℝ] Z E := L h + (M h).comp (mul (der hC x))
  have hD (x : Z E) (hx : ‖x‖ < r) : HasFDerivAt T₀ (D x) x :=
    (L h).hasFDerivAt.add ((M h).hasFDerivAt.comp x (Φ_deriv hc hφ0 hC hc' hd x hx).1)
  have hDc (x : Z E) (hx : ‖x‖ < r) : ContinuousAt D x :=
    continuousAt_const.add (continuousAt_const.clm_comp (Φ_deriv hc hφ0 hC hc' hd x hx).2)
  -- `T_0` is a contraction, so the derivative has a norm of at most `lam + ε`
  have hTl : LipschitzWith ⟨lam + ε, by linarith [h.pos]⟩ T₀ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    change _ ≤ (lam + ε) * _
    have := h.pos
    refine norm_Z_le _ (by positivity) fun k => ?_
    change ‖T₀ x k - T₀ y k‖ ≤ _
    rw [hT₀, hT₀]
    exact t_contract h hε hφ 0 x y (fun k => norm_apply_le (x - y) k) k
  have hDn (x : Z E) (hx : ‖x‖ < r) : ‖D x‖ < 1 :=
    ((hD x hx).le_of_lipschitz hTl).trans_lt hlt
  let Ψ (x : Z E) : Z E := x - T₀ x
  have hΨ (ξ : stable A) : Ψ (X ξ) = J A ξ := by
    ext k
    change X ξ k - T₀ (X ξ) k = _
    have h1 := (t_fixed h φ ξ.2 (X ξ)).2 ⟨hX ξ, hX0 ξ⟩ k
    rw [hT₀]
    conv_lhs => rw [← h1]
    cases k <;> simp [t]
  have hΨd (x : Z E) (hx : ‖x‖ < r) :
      HasFDerivAt Ψ (ContinuousLinearMap.id ℝ (Z E) - D x) x := (hasFDerivAt_id x).sub (hD x hx)
  have hXc : Continuous X := by
    have hl (ξ η : stable A) : ‖X ξ - X η‖ ≤ 1 / (1 - (lam + ε)) * ‖ξ - η‖ := by
      have h1 : X ξ - X η = J A (ξ - η) + (T₀ (X ξ) - T₀ (X η)) := by
        rw [map_sub, ← hΨ, ← hΨ]; simp only [Ψ]; abel
      have h2 : ‖J A (ξ - η)‖ ≤ ‖ξ - η‖ := norm_Z_le _ (norm_nonneg _) fun k => by
        by_cases hk : k = 0
        · simp only [J_apply, hk, ite_true]; exact le_rfl
        · simp only [J_apply, hk, ite_false, norm_zero]; exact norm_nonneg _
      have h3 : ‖T₀ (X ξ) - T₀ (X η)‖ ≤ (lam + ε) * ‖X ξ - X η‖ := by
        simpa only [dist_eq_norm] using! hTl.dist_le_mul (X ξ) (X η)
      have h4 : ‖X ξ - X η‖ ≤ ‖ξ - η‖ + (lam + ε) * ‖X ξ - X η‖ := by
        conv_lhs => rw [h1]
        exact (norm_add_le _ _).trans (add_le_add h2 h3)
      rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
      linarith
    refine (LipschitzWith.of_dist_le_mul (K := ⟨1 / (1 - (lam + ε)),
      one_div_nonneg.2 (by linarith)⟩) fun ξ η => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]; exact hl ξ η
  have hsm (ξ : stable A) (hξ : ‖ξ‖ < r) : ContDiffAt ℝ 1 X ξ := by
    have hx : ‖X ξ‖ < r := (hXn ξ).trans_lt hξ
    have hn : ∀ᶠ y in 𝓝 (X ξ), ‖y‖ < r := continuous_norm.continuousAt.eventually_lt_const hx
    have h1 : ContDiffAt ℝ 1 Ψ (X ξ) := by
      have := (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 0) (f := Ψ) (x := X ξ)).2
        ⟨fun x => ContinuousLinearMap.id ℝ (Z E) - D x, ⟨_, hn, fun x hx => hΨd x hx⟩,
          contDiffAt_zero.2 ⟨_, hn, fun x hx =>
            (continuousAt_const.sub (hDc x hx)).continuousWithinAt⟩⟩
      simpa using this
    let e : Z E ≃L[ℝ] Z E := ContinuousLinearEquiv.unitsEquiv ℝ (Z E) (Units.oneSub (D (X ξ)) (hDn _ hx))
    have he : HasFDerivAt Ψ (e : Z E →L[ℝ] Z E) (X ξ) := hΨd _ hx
    have h2 := h1.to_localInverse he one_ne_zero
    rw [hΨ] at h2
    have h3 : X =ᶠ[𝓝 ξ] h1.localInverse he one_ne_zero ∘ J A := by
      have h4 := (h1.hasStrictFDerivAt he one_ne_zero).eventually_left_inverse
      filter_upwards [hXc.continuousAt.eventually h4] with η hη
      rw [Function.comp_apply, ← hΨ]
      exact hη.symm
    exact (h2.comp ξ (J A).contDiff.contDiffAt).congr_of_eventuallyEq h3
  refine ⟨hsm, fun hr η => ?_⟩
  have hX00 : X 0 = 0 := by simpa using hXn 0
  have h1 : HasFDerivAt X (fderiv ℝ X 0) 0 :=
    ((hsm 0 (by simpa using hr)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : (ContinuousLinearMap.id ℝ (Z E) - D 0).comp (fderiv ℝ X 0) = J A := by
    have h3 := (hX00 ▸ hΨd 0 (by simpa using hr) : HasFDerivAt Ψ _ (X 0)).comp 0 h1
    have h4 : Ψ ∘ X = J A := funext hΨ
    rw [h4] at h3
    have h5 := h3.unique (J A).hasFDerivAt
    rwa [hX00] at h5
  set v := fderiv ℝ X 0 η
  have h3 (k : ℕ) : v k - L h v k = J A η k := by
    have h4 := DFunLike.congr_fun (DFunLike.congr_fun h2 η) k
    have h5 : M h (mul (der hC 0) v) = 0 := by
      have : mul (der hC 0) v = 0 := by
        ext k
        change φ' 0 (v k) = 0
        rw [h00]; rfl
      rw [this, map_zero]
    rw [← h4]
    change _ = v k - (L h v + M h (mul (der hC 0) v)) k
    rw [h5, add_zero]
  have h4 (k : ℕ) : h.pu (v k) = A.symm (h.pu (v (k + 1))) := by
    have h5 := congrArg h.pu (h3 k)
    have hu : h.pu (A.symm (h.pu (v (k + 1)))) = A.symm (h.pu (v (k + 1))) :=
      h.pu_eq_self (symm_mem_unstable (h.pu_mem _))
    rw [map_sub, sub_eq_iff_eq_add] at h5
    rw [h5]
    simp only [L, op_apply, LinearMap.coe_mk, AddHom.coe_mk, J_apply]
    cases k with
    | zero => simp [h.pu_eq_zero η.2, hu]
    | succ k => simp [h.pu_eq_zero (h.ps_mem _), hu]
  have h5 (k : ℕ) : ‖h.pu (v 0)‖ ≤ ‖v k‖ := by
    have : ‖h.pu (v 0)‖ ≤ ‖h.pu (v k)‖ := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        refine ih.trans ?_
        rw [h4 k]
        have := h.expand _ (h.pu_mem (v (k + 1)))
        nlinarith [h.lt_one, norm_nonneg (h.pu (v (k + 1)))]
    exact this.trans (h.norm_pu_le _)
  have h6 : Tendsto (fun k => ‖v k‖) atTop (𝓝 0) := by simpa using (tendsto_Z v).norm
  exact norm_le_zero_iff.1 (ge_of_tendsto' h6 h5)

/-! ## The theorem -/

/-- `top.hyperbolic-dynamics.stable.proof`. The norm of `E` is adapted to the derivative `A` of `F`
at `0`, and `lam < μ < 1`. For small `r` the ball lies in `U`, so that the images `Fᵏ(x)` in the
description of `W` are defined. -/
theorem stable_manifold [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U)
    {F : E → E} (hF : ContDiffOn ℝ 1 F U) (hF0 : F 0 = 0)
    (hA : HasFDerivAt F (A : E →L[ℝ] E) 0) (h : Adapted A lam) {μ : ℝ} (hμ : lam < μ)
    (hμ1 : μ < 1) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ball 0 r ⊆ U ∧
      ∃ g : stable A → unstable A,
        (∀ ξ, ‖ξ‖ < r → ‖g ξ‖ < r) ∧
        {x | x ∈ ball (0 : E) r ∧ ∀ k ≥ 1, F^[k] x ∈ ball (0 : E) r} =
          {x | ∃ ξ : stable A, ‖ξ‖ < r ∧ x = (ξ : E) + (g ξ : E)} ∧
        (∀ x ∈ ball (0 : E) r, (∀ k ≥ 1, F^[k] x ∈ ball (0 : E) r) →
          (∀ k, ‖F^[k] x‖ ≤ μ ^ k * ‖x‖) ∧ Tendsto (fun k => F^[k] x) atTop (𝓝 0)) ∧
        ContDiffOn ℝ 1 g (ball 0 r) ∧ g 0 = 0 ∧
        HasFDerivAt g (0 : stable A →L[ℝ] unstable A) 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨ε, rfl⟩ : ∃ ε, μ = lam + ε := ⟨μ - lam, by ring⟩
  have hε : 0 < ε := by linarith
  obtain ⟨r₀, hr₀, hrU, hder, φ, -, hφ, hFφ⟩ := Hartman.cutoff hU h0 hF hF0 hA hε
  have hφ0 : φ 0 = 0 := by
    have := hFφ 0 (mem_closedBall_self hr₀.le)
    simpa [hF0] using this.symm
  -- the derivative of `φ`
  classical
  let φ' (y : E) : E →L[ℝ] E := if y ∈ closedBall (0 : E) r₀ then fderiv ℝ F y - A else 0
  have hφ'e (y) (hy : y ∈ closedBall (0 : E) r₀) : φ' y = fderiv ℝ F y - A := by simp only [φ', hy, ite_true]
  have hC (y : E) : ‖φ' y‖ ≤ ε / 2 := by
    by_cases hy : y ∈ closedBall (0 : E) r₀
    · rw [hφ'e y hy]; exact hder y hy
    · simp only [φ', hy, ite_false, norm_zero]; positivity
  have hc' : ContinuousOn φ' (closedBall 0 r₀) :=
    (((hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hrU).sub continuousOn_const).congr hφ'e
  have hd (y) (hy : y ∈ ball (0 : E) r₀) : HasFDerivAt φ (φ' y) y := by
    have hy' := ball_subset_closedBall hy
    rw [hφ'e y hy']
    have h1 := (((hF.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hrU hy'))).hasFDerivAt).sub (A : E →L[ℝ] E).hasFDerivAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    have := hFφ z (ball_subset_closedBall hz)
    simp only [Pi.sub_apply, this]
    simp
  have h00 : φ' 0 = 0 := by rw [hφ'e 0 (mem_closedBall_self hr₀.le), hA.fderiv, sub_self]
  -- the orbits of the first step
  have hex (ξ : stable A) := exists_orbit h hε.le hμ1 hφ hφ0 ξ.2
  choose x hxb hx hx0 using hex
  have hdec (ξ : stable A) := orbit_decay h hε.le hμ1 hφ hφ0 (hxb ξ) (hx ξ)
  have hgeom (c : ℝ) : Tendsto (fun k : ℕ => (lam + ε) ^ k * c) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [h.pos]) hμ1).mul_const c
  let X (ξ : stable A) : Z E := mkZ (x ξ) (squeeze_zero_norm (hdec ξ).2 (hgeom _))
  have hXn (ξ : stable A) : ‖X ξ‖ ≤ ‖ξ‖ := norm_Z_le _ (norm_nonneg _) fun k => by
    have := (hdec ξ).1 k
    rwa [hx0] at this
  obtain ⟨hsm, hpu⟩ := smooth_orbit h hε.le hμ1 hφ hφ0 hC hc' hd h00 X hx hx0 hXn
  let ev : Z E →L[ℝ] E := LinearMap.mkContinuous
    { toFun := fun y => y 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    fun y => by simpa using norm_apply_le y 0
  let P : E →L[ℝ] unstable A := h.pu.codRestrict (unstable A) h.pu_mem
  let g (ξ : stable A) : unstable A := P (x ξ 0)
  have hg (ξ : stable A) : (ξ : E) + g ξ = x ξ 0 := by
    rw [← h.ps_add_pu (x ξ 0), hx0]; rfl
  have hgX : g = fun ξ => (P.comp ev) (X ξ) := rfl
  refine ⟨r₀, hr₀, fun r hr hrr => ⟨(ball_subset_closedBall.trans (closedBall_subset_closedBall hrr)).trans hrU,
    g, fun ξ hξ => ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine lt_of_le_of_lt ?_ hξ
    exact (h.norm_pu_le _).trans ((norm_apply_le (X ξ) 0).trans (hXn ξ))
  · -- `W` is the graph of `g`
    have hsub : ball (0 : E) r ⊆ closedBall 0 r₀ :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall hrr)
    ext y
    constructor
    · rintro ⟨hy, hyk⟩
      have hall (k : ℕ) : F^[k] y ∈ ball (0 : E) r := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact hy
        · exact hyk k hk
      have horb (k : ℕ) : F^[k + 1] y = A (F^[k] y) + φ (F^[k] y) := by
        rw [Function.iterate_succ_apply', hFφ _ (hsub (hall k))]; rfl
      let ξ : stable A := ⟨h.ps y, h.ps_mem y⟩
      refine ⟨ξ, ((h.norm_ps_le y).trans_lt (by simpa using hy)), ?_⟩
      have := orbit_unique h hε.le hμ1 hφ (hxb ξ)
        (y := fun k => F^[k] y) ⟨r, fun k => (mem_ball_zero_iff.1 (hall k)).le⟩ (hx ξ) horb (hx0 ξ)
      rw [hg, this]; rfl
    · rintro ⟨ξ, hξ, rfl⟩
      have hin (k : ℕ) : x ξ k ∈ ball (0 : E) r := by
        have := (norm_apply_le (X ξ) k).trans ((hXn ξ))
        exact mem_ball_zero_iff.2 (this.trans_lt hξ)
      have horb (k : ℕ) : F^[k] (x ξ 0) = x ξ k := by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, hx, hFφ _ (hsub (hin k))]; rfl
      rw [hg]
      exact ⟨hin 0, fun k _ => by rw [horb]; exact hin k⟩
  · intro y hy hyk
    have hsub : ball (0 : E) r ⊆ closedBall 0 r₀ :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall hrr)
    have hall (k : ℕ) : F^[k] y ∈ ball (0 : E) r := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact hy
      · exact hyk k hk
    have := (orbit_decay h hε.le hμ1 hφ hφ0 (x := fun k => F^[k] y)
      ⟨r, fun k => (mem_ball_zero_iff.1 (hall k)).le⟩ (fun k => by
        rw [Function.iterate_succ_apply', hFφ _ (hsub (hall k))]; rfl)).2
    exact ⟨this, squeeze_zero_norm this (hgeom _)⟩
  · intro ξ hξ
    rw [hgX]
    exact ((P.comp ev).contDiff.contDiffAt.comp ξ
      (hsm ξ ((mem_ball_zero_iff.1 hξ).trans_le hrr))).contDiffWithinAt
  · have : X 0 = 0 := by simpa using hXn 0
    rw [hgX]; simp only [this, map_zero]
  · have h1 : HasFDerivAt X (fderiv ℝ X 0) 0 :=
      ((hsm 0 (by simpa using hr₀)).differentiableAt one_ne_zero).hasFDerivAt
    have h2 := (P.comp ev).hasFDerivAt.comp 0 h1
    have h3 : (P.comp ev).comp (fderiv ℝ X 0) = 0 := by
      ext η
      exact hpu hr₀ η
    rw [h3] at h2
    exact h2

end Arche.Lessons.HyperbolicDynamics.StableManifold

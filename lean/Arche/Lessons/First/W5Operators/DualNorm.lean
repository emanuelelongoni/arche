import Mathlib.Analysis.Normed.Module.HahnBanach
import Arche.Lessons.First.W5Near.Nested

/-!
# Bounded measurements see the length of a vector

Certificate for `ana.operators.dual-norm.proof`. The dual space `V*` is `StrongDual 𝕜 V`, with the
operator norm. The extension theorem of Hahn and Banach (`ana.duality.extension`) is taken from
Mathlib. The functional for one vector, the maximum and the map `J` are constructed here.
-/

open Set Topology

namespace Arche.Lessons.First.W5Operators.DualNorm

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- `ana.operators.bounded`: the norm of a functional is the least upper bound of its values on the
unit ball. -/
theorem norm_isLUB (f : StrongDual 𝕜 V) : IsLUB {c : ℝ | ∃ x : V, ‖x‖ ≤ 1 ∧ ‖f x‖ = c} ‖f‖ := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact (f.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg f) hx)
  · intro C hC
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, by simp, rfl⟩)
    refine f.opNorm_le_bound hC0 fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    have pos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have key := hC ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, by
      rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ pos.ne'], rfl⟩
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_le_iff₀ pos] at key
    linarith

/-! ## Step 1: a functional for one vector -/

/-- On the line `U = {t x}` there is a functional `g` with `g (t x) = t ‖x‖`, and
`|g u| = ‖u‖` for `u ∈ U`. -/
theorem exists_on_line {x : V} (hx : x ≠ 0) :
    ∃ g : Submodule.span 𝕜 {x} →ₗ[𝕜] 𝕜,
      (∀ (t : 𝕜) (h : t • x ∈ Submodule.span 𝕜 {x}), g ⟨t • x, h⟩ = t * (‖x‖ : 𝕜)) ∧
      ∀ u, ‖g u‖ = ‖(u : V)‖ := by
  -- each point of the line has exactly one coordinate `t`
  have ex (u : Submodule.span 𝕜 {x}) : ∃ t : 𝕜, t • x = u := Submodule.mem_span_singleton.1 u.2
  choose c hc using ex
  have uniq {s t : 𝕜} (h : s • x = t • x) : s = t := smul_left_injective 𝕜 hx h
  let g : Submodule.span 𝕜 {x} →ₗ[𝕜] 𝕜 :=
    { toFun := fun u => c u * (‖x‖ : 𝕜)
      map_add' := fun u v => by
        have : c (u + v) = c u + c v := uniq (by rw [hc, add_smul, hc, hc]; rfl)
        rw [this, add_mul]
      map_smul' := fun s u => by
        have : c (s • u) = s * c u := uniq (by rw [hc, mul_smul, hc]; rfl)
        rw [this, mul_assoc]; rfl }
  refine ⟨g, fun t h => ?_, fun u => ?_⟩
  · change c _ * _ = _
    rw [uniq (hc ⟨t • x, h⟩)]
  · change ‖c u * (‖x‖ : 𝕜)‖ = _
    rw [norm_mul, RCLike.norm_ofReal, abs_norm, ← norm_smul, hc]

/-- Step 1, part (a). Extend `g` from the line to `V`. -/
theorem exists_functional {x : V} (hx : x ≠ 0) :
    ∃ f : StrongDual 𝕜 V, ‖f‖ = 1 ∧ f x = (‖x‖ : 𝕜) := by
  obtain ⟨g, hg, ng⟩ := exists_on_line (𝕜 := 𝕜) hx
  have bound (u : Submodule.span 𝕜 {x}) : ‖g u‖ ≤ 1 * ‖u‖ := by rw [ng, one_mul]; rfl
  obtain ⟨f, hf, nf⟩ := exists_extension_norm_eq _ (g.mkContinuous 1 bound)
  have le : ‖f‖ ≤ 1 := nf.trans_le (g.mkContinuous_norm_le zero_le_one bound)
  have val : f x = (‖x‖ : 𝕜) := by
    have h1 : (1 : 𝕜) • x ∈ Submodule.span 𝕜 {x} := Submodule.mem_span_singleton.2 ⟨1, rfl⟩
    have := (hf ⟨(1 : 𝕜) • x, h1⟩).trans (hg 1 h1)
    simpa using this
  refine ⟨f, le_antisymm le ?_, val⟩
  -- `|f x| = ‖x‖` shows `‖f‖ ≥ 1`
  have h := f.le_opNorm x
  rw [val, RCLike.norm_ofReal, abs_norm] at h
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.2 hx)

/-! ## Step 2: the length as a maximum -/

theorem norm_isGreatest (x : V) :
    IsGreatest {c : ℝ | ∃ f : StrongDual 𝕜 V, ‖f‖ ≤ 1 ∧ ‖f x‖ = c} ‖x‖ := by
  constructor
  · by_cases hx : x = 0
    · exact ⟨0, by simp, by simp [hx]⟩
    · obtain ⟨f, nf, hf⟩ := exists_functional (𝕜 := 𝕜) hx
      exact ⟨f, nf.le, by rw [hf, RCLike.norm_ofReal, abs_norm]⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (f.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hf)

/-- If all functionals agree at `x` and `y`, then `‖x - y‖` is the maximum of `{0}`. -/
theorem eq_of_forall {x y : V} (h : ∀ f : StrongDual 𝕜 V, f x = f y) : x = y := by
  obtain ⟨f, -, hf⟩ := (norm_isGreatest (𝕜 := 𝕜) (x - y)).1
  rw [map_sub, h f, sub_self, norm_zero] at hf
  exact sub_eq_zero.1 (norm_eq_zero.1 hf.symm)

/-! ## Step 3: the second dual -/

variable (𝕜 V) in
/-- The second dual `V**`, the dual space of `V*`, with the operator norm. It is a separate
definition only to fix the structures on it once. -/
def Bidual : Type _ := StrongDual 𝕜 (StrongDual 𝕜 V)

noncomputable instance : NormedAddCommGroup (Bidual 𝕜 V) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual 𝕜 (StrongDual 𝕜 V)))

noncomputable instance : NormedSpace 𝕜 (Bidual 𝕜 V) :=
  inferInstanceAs (NormedSpace 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 V)))

/-- `ana.operators.space`: a dual space is complete. -/
instance : CompleteSpace (Bidual 𝕜 V) :=
  inferInstanceAs (CompleteSpace (StrongDual 𝕜 (StrongDual 𝕜 V)))

instance : FunLike (Bidual 𝕜 V) (StrongDual 𝕜 V) 𝕜 :=
  inferInstanceAs (FunLike (StrongDual 𝕜 (StrongDual 𝕜 V)) (StrongDual 𝕜 V) 𝕜)

variable (𝕜) in
/-- The functional `J x : f ↦ f x` on `V*`. It is linear, and bounded by `|f x| ≤ ‖x‖ ‖f‖`. -/
noncomputable def eval (x : V) : Bidual 𝕜 V :=
  LinearMap.mkContinuous
    { toFun := fun f : StrongDual 𝕜 V => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ‖x‖
    fun f => (f.le_opNorm x).trans_eq (mul_comm _ _)

variable (𝕜 V) in
/-- The map `J : V → V**`. It is linear, since every `f` is. -/
noncomputable def J : V →ₗ[𝕜] Bidual 𝕜 V where
  toFun := eval 𝕜
  map_add' x y := ContinuousLinearMap.ext fun f => map_add f x y
  map_smul' t x := ContinuousLinearMap.ext fun f => map_smul f t x

theorem J_apply (x : V) (f : StrongDual 𝕜 V) : J 𝕜 V x f = f x := rfl

/-- The norm of `J x` is the least upper bound of `|f x|` for `‖f‖ ≤ 1`, which is `‖x‖`. -/
theorem norm_J (x : V) : ‖J 𝕜 V x‖ = ‖x‖ :=
  (norm_isLUB (J 𝕜 V x)).unique (norm_isGreatest (𝕜 := 𝕜) x).isLUB

/-! The closure of the image, for any linear map `i` into a Banach space `W` that preserves the
norm. It is applied to `i = J` and `W = V**`. -/

section Closure

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The closure of `i(V)` in `W`. It is a subspace, and so a normed space. -/
def closureOf (i : V →ₗ[𝕜] W) : Submodule 𝕜 W := (LinearMap.range i).topologicalClosure

theorem coe_closureOf (i : V →ₗ[𝕜] W) : (closureOf i : Set W) = closure (range i) := by
  rw [closureOf, Submodule.topologicalClosure_coe, LinearMap.coe_range]

/-- `i` as a map into the closure of its image. -/
def toClosure (i : V →ₗ[𝕜] W) : V →ₗ[𝕜] closureOf i :=
  i.codRestrict _ fun x => Submodule.le_topologicalClosure _ ⟨x, rfl⟩

/-- A linear map that preserves the norm preserves distances. -/
theorem isometry_toClosure {i : V →ₗ[𝕜] W} (hi : ∀ x, ‖i x‖ = ‖x‖) : Isometry (toClosure i) :=
  Isometry.of_dist_eq fun x y => by
    change dist (i x) (i y) = _
    rw [dist_eq_norm, ← map_sub, hi, ← dist_eq_norm]

/-- A closed subset of a complete space is complete. -/
theorem complete_closureOf [CompleteSpace W] (i : V →ₗ[𝕜] W) : CompleteSpace (closureOf i) := by
  have closed : IsClosed (closureOf i : Set W) := by
    rw [coe_closureOf]; exact isClosed_closure
  exact (W5Near.Nested.closed _).2.1 inferInstance closed

/-- The image is dense in its closure. -/
theorem dense_toClosure (i : V →ₗ[𝕜] W) : DenseRange (toClosure i) := by
  intro z
  have hz : (z : W) ∈ closure (range i) := by rw [← coe_closureOf]; exact z.2
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.1 hz ε hε
  exact ⟨toClosure i x, ⟨x, rfl⟩, hx⟩

end Closure

variable (𝕜 V) in
/-- The closure of `J(V)` in `V**`. -/
noncomputable def closureJ : Submodule 𝕜 (Bidual 𝕜 V) :=
  closureOf (J 𝕜 V)

variable (𝕜 V) in
/-- `J` as a linear map into the closure of `J(V)` in `V**`. -/
noncomputable def JClosure : V →ₗ[𝕜] closureJ 𝕜 V :=
  toClosure (J 𝕜 V)

variable (𝕜 V) in
/-- `ana.operators.dual-norm.proof`. (a) For `x ≠ 0` some functional of norm `1` has the value `‖x‖`
at `x`. (b) `‖x‖` is the maximum of `|f x|` for `‖f‖ ≤ 1`, and the functionals separate points.
(c) The linear map `J`, with `J x f = f x`, preserves the norm, and the closure of `J(V)` in `V**`
is a completion of `V`: a complete space with a linear map from `V` that preserves distances and
has a dense range. -/
theorem dual_norm :
    (∀ x : V, x ≠ 0 → ∃ f : StrongDual 𝕜 V, ‖f‖ = 1 ∧ f x = (‖x‖ : 𝕜)) ∧
    (∀ x : V, IsGreatest {c : ℝ | ∃ f : StrongDual 𝕜 V, ‖f‖ ≤ 1 ∧ ‖f x‖ = c} ‖x‖) ∧
    (∀ x y : V, (∀ f : StrongDual 𝕜 V, f x = f y) → x = y) ∧
    (∀ (x : V) (f : StrongDual 𝕜 V), J 𝕜 V x f = f x) ∧
    (∀ x : V, ‖J 𝕜 V x‖ = ‖x‖) ∧
    ((closureJ 𝕜 V : Set (Bidual 𝕜 V)) = closure (range (J 𝕜 V)) ∧
      CompleteSpace (closureJ 𝕜 V) ∧
      (∀ x : V, (JClosure 𝕜 V x : Bidual 𝕜 V) = J 𝕜 V x) ∧
      Isometry (JClosure 𝕜 V) ∧ DenseRange (JClosure 𝕜 V)) :=
  ⟨fun _ => exists_functional, norm_isGreatest, fun _ _ => eq_of_forall, J_apply, norm_J,
    coe_closureOf _, complete_closureOf _, fun _ => rfl, isometry_toClosure norm_J,
    dense_toClosure _⟩

end Arche.Lessons.First.W5Operators.DualNorm

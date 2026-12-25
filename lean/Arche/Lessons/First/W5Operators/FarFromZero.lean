import Arche.Lessons.First.W5Operators.NullSequences
import Arche.Lessons.First.W5Operators.Quotient

/-!
# What remains of a sequence modulo null sequences

Certificate for `x.ana.operators.far-from-zero.solution`. The sequences are real and numbered from
`0`. The quotient and its norm are those of `Quotient.lean`, and `tailSup x N` of
`NullSequences.lean` is the supremum of `|xₙ|` after the first `N` places.
-/

namespace Arche.Lessons.First.W5Operators.FarFromZero

open Filter Topology Set
open NullSequences
open _root_.Arche.Lessons.First.W5Operators.Quotient

/-- The null sequences are closed, so that `ℓ^∞/c₀` is a normed space. -/
instance : Fact (IsClosed (c0 ℝ : Set (Bdd ℝ))) := ⟨isClosed_c0⟩

/-- `limsup |xₙ|`: the limit of the numbers `sup_{n > N} |xₙ|`. -/
noncomputable def limsupAbs (x : Bdd ℝ) : ℝ := ⨅ N, tailSup x N

theorem tailSup_antitone (x : Bdd ℝ) : Antitone (tailSup x) := fun N M h =>
  ciSup_le fun n => le_tailSup x (by omega)

theorem tailSup_bddBelow (x : Bdd ℝ) : BddBelow (range (tailSup x)) :=
  ⟨0, by rintro _ ⟨N, rfl⟩; exact tailSup_nonneg x N⟩

/-- The numbers `sup_{n > N} |xₙ|` decrease, so the limit exists. -/
theorem tendsto_limsupAbs (x : Bdd ℝ) : Tendsto (tailSup x) atTop (𝓝 (limsupAbs x)) :=
  tendsto_atTop_ciInf (tailSup_antitone x) (tailSup_bddBelow x)

theorem limsupAbs_le (x : Bdd ℝ) (N : ℕ) : limsupAbs x ≤ tailSup x N :=
  ciInf_le (tailSup_bddBelow x) N

theorem limsupAbs_nonneg (x : Bdd ℝ) : 0 ≤ limsupAbs x := le_ciInf fun N => tailSup_nonneg x N

/-! ## Part (a) -/

/-- No null sequence is nearer to `x` than `limsup |xₙ|`. -/
theorem le_norm_sub {x u : Bdd ℝ} (hu : u ∈ c0 ℝ) : limsupAbs x ≤ ‖x - u‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (show Tendsto (fun n => u n) atTop (𝓝 0) from hu) ε hε
  refine (limsupAbs_le x N).trans (ciSup_le fun n => ?_)
  have h1 : ‖u (N + n)‖ < ε := by simpa using hN (N + n) (by omega)
  have h2 : ‖x (N + n) - u (N + n)‖ ≤ ‖x - u‖ := apply_le (x - u) (N + n)
  have h3 := norm_le_norm_sub_add (x (N + n)) (u (N + n))
  linarith

/-- Part (a): the norm of `x + c₀` is `limsup |xₙ|`. -/
theorem norm_class (x : Bdd ℝ) : ‖q (c0 ℝ) x‖ = limsupAbs x := by
  change len _ = _
  refine le_antisymm (ge_of_tendsto' (tendsto_limsupAbs x) fun N => ?_) ?_
  · rw [len_q, ← norm_sub_cut]
    exact ciInf_le (f := fun u : c0 ℝ => ‖x - u‖)
      ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ ⟨cut x N, c00_le_c0 (cut_mem x N)⟩
  · rw [len_q]
    exact le_ciInf fun u => le_norm_sub u.2

/-! ## Part (b) -/

/-- The convergent sequences. -/
def c : Submodule ℝ (Bdd ℝ) where
  carrier := {x | ∃ a, Tendsto (fun n => x n) atTop (𝓝 a)}
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, ha.add hb⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  smul_mem' t _ := fun ⟨a, ha⟩ => ⟨t • a, ha.const_smul t⟩

/-- The map `lim : c → ℝ`. -/
noncomputable def lim : c →ₗ[ℝ] ℝ where
  toFun x := x.2.choose
  map_add' x y := tendsto_nhds_unique (x + y).2.choose_spec
    (x.2.choose_spec.add y.2.choose_spec)
  map_smul' t x := tendsto_nhds_unique (t • x).2.choose_spec (x.2.choose_spec.const_smul t)

theorem lim_spec (x : c) : Tendsto (fun n => x.1 n) atTop (𝓝 (lim x)) := x.2.choose_spec

theorem lim_eq {x : c} {a : ℝ} (h : Tendsto (fun n => x.1 n) atTop (𝓝 a)) : lim x = a :=
  tendsto_nhds_unique (lim_spec x) h

/-- `c₀` as a subspace of `c`. -/
noncomputable def c0' : Submodule ℝ c := (c0 ℝ).comap c.subtype

theorem c0_le_c : c0 ℝ ≤ c := fun _ h => ⟨0, h⟩

instance : Fact (IsClosed (c0' : Set c)) := ⟨isClosed_c0.preimage continuous_subtypeVal⟩

theorem ker_lim : LinearMap.ker lim = c0' := by
  ext x
  rw [LinearMap.mem_ker]
  exact ⟨fun h => show Tendsto (fun n => x.1 n) atTop (𝓝 0) from h ▸ lim_spec x, lim_eq⟩

/-- The constant sequences. -/
def const (a : ℝ) : Bdd ℝ := ⟨fun _ => a, memℓp_infty ⟨‖a‖, by rintro _ ⟨n, rfl⟩; exact le_rfl⟩⟩

theorem lim_surjective : Function.Surjective lim := fun a =>
  ⟨⟨const a, a, tendsto_const_nhds⟩, lim_eq tendsto_const_nhds⟩

theorem lim_eq_zero {x : c} (h : x ∈ c0') : lim x = 0 := LinearMap.mem_ker.1 (ker_lim ▸ h)

/-- The linear map `c/c₀ → ℝ` induced by `lim`. -/
noncomputable def limQ : Q c0' →ₗ[ℝ] ℝ := (existsUnique_lift fun _ => lim_eq_zero).choose

theorem limQ_q (x : c) : limQ (q c0' x) = lim x :=
  LinearMap.congr_fun (existsUnique_lift fun _ => lim_eq_zero).choose_spec.1 x

/-- It is bijective, because `lim` is surjective with the kernel `c₀`. -/
theorem limQ_bijective : Function.Bijective limQ := by
  constructor
  · refine (injective_iff_map_eq_zero limQ).2 fun ξ h => ?_
    obtain ⟨x, rfl⟩ := q_surjective ξ
    rw [limQ_q, ← LinearMap.mem_ker, ker_lim] at h
    exact q_eq_zero_iff.2 h
  · intro a
    obtain ⟨x, hx⟩ := lim_surjective a
    exact ⟨q c0' x, (limQ_q x).trans hx⟩

/-- The linear bijection `c/c₀ → ℝ`. -/
noncomputable def limIso : Q c0' ≃ₗ[ℝ] ℝ := LinearEquiv.ofBijective limQ limQ_bijective

theorem limIso_q (x : c) : limIso (q c0' x) = lim x := limQ_q x

/-- If `xₙ → a`, then `|xₙ| → |a|` and `limsup |xₙ| = |a|`. -/
theorem limsupAbs_of_tendsto {x : Bdd ℝ} {a : ℝ} (h : Tendsto (fun n => x n) atTop (𝓝 a)) :
    limsupAbs x = |a| := by
  have h' : Tendsto (fun n => |x n|) atTop (𝓝 |a|) := h.abs
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_tendsto_of_tendsto h' (tendsto_limsupAbs x)
      (Eventually.of_forall fun n => le_tailSup x le_rfl))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h'.eventually (gt_mem_nhds (lt_add_of_pos_right |a| hε)))
  exact (limsupAbs_le x N).trans (ciSup_le fun n => (hN (N + n) (by omega)).le)

/-- The class of `x ∈ c` has the same norm in `c/c₀` as in `ℓ^∞/c₀`. -/
theorem norm_class' (x : c) : ‖q c0' x‖ = ‖q (c0 ℝ) x.1‖ := by
  change len _ = len _
  rw [len_q, len_q]
  exact Equiv.iInf_congr
    ⟨fun u => ⟨u.1.1, u.2⟩, fun u => ⟨⟨u.1, c0_le_c u.2⟩, u.2⟩, fun _ => rfl, fun _ => rfl⟩
    fun _ => rfl

theorem norm_limIso (ξ : Q c0') : ‖limIso ξ‖ = ‖ξ‖ := by
  obtain ⟨x, rfl⟩ := q_surjective ξ
  rw [limIso_q, norm_class', norm_class, limsupAbs_of_tendsto (lim_spec x), Real.norm_eq_abs]

/-! ## Part (c) -/

/-- The number `t`, shaved off to absolute value at most `L`. -/
noncomputable def shave (L t : ℝ) : ℝ := if |t| ≤ L then t else if 0 < t then L else -L

theorem abs_shave {L : ℝ} (hL : 0 ≤ L) (t : ℝ) : |shave L t| ≤ L := by
  unfold shave
  split_ifs with h1 h2
  · exact h1
  · rw [abs_of_nonneg hL]
  · rw [abs_neg, abs_of_nonneg hL]

/-- `|uₙ| = max(|xₙ| - L, 0)`. -/
theorem abs_sub_shave (L t : ℝ) : |t - shave L t| = max (|t| - L) 0 := by
  unfold shave
  split_ifs with h1 h2
  · rw [sub_self, abs_zero, max_eq_right (by linarith)]
  · rw [abs_of_pos h2] at h1 ⊢
    rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  · rw [abs_of_nonpos (not_lt.1 h2)] at h1 ⊢
    rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring

/-- The sequence `y`: the terms of `x`, shaved off at `L = limsup |xₙ|`. -/
noncomputable def shaved (x : Bdd ℝ) : Bdd ℝ :=
  ⟨fun n => shave (limsupAbs x) (x n), memℓp_infty ⟨limsupAbs x, by
    rintro _ ⟨n, rfl⟩; exact abs_shave (limsupAbs_nonneg x) _⟩⟩

theorem sub_shaved_mem (x : Bdd ℝ) : x - shaved x ∈ c0 ℝ := by
  change Tendsto (fun n => x n - shave (limsupAbs x) (x n)) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_limsupAbs x).eventually
    (gt_mem_nhds (lt_add_of_pos_right (limsupAbs x) hε)))
  refine ⟨N, fun n hn => ?_⟩
  have h : |x n| < limsupAbs x + ε := (le_tailSup x hn).trans_lt (hN N le_rfl)
  rw [Real.dist_0_eq_abs, abs_sub_shave]
  exact max_lt (by linarith) hε

/-- Part (c): the distance is attained at `u = x - y`. -/
theorem attained (x : Bdd ℝ) : ‖x - (x - shaved x)‖ = ‖q (c0 ℝ) x‖ := by
  rw [norm_class]
  refine le_antisymm ?_ (le_norm_sub (sub_shaved_mem x))
  rw [sub_sub_cancel]
  exact lp.norm_le_of_forall_le (limsupAbs_nonneg x) fun n => abs_shave (limsupAbs_nonneg x) _

/-- `x.ana.operators.far-from-zero.solution`. The numbers `sup_{n > N} |xₙ|` have a limit
`limsup |xₙ|`. (a) It is the norm of `x + c₀` in `ℓ^∞/c₀`. (b) `x + c₀ ↦ lim xₙ` is a linear
bijection `c/c₀ → ℝ` that preserves norms; the norm of `c/c₀` is that of `ℓ^∞/c₀`.
(c) The distance of `x` from `c₀` is always attained. -/
theorem far_from_zero :
    (∀ x : Bdd ℝ, Tendsto (fun N => ⨆ n, ‖x (N + n)‖) atTop (𝓝 (limsupAbs x)) ∧
      ‖q (c0 ℝ) x‖ = limsupAbs x) ∧
    (∃ Φ : Q c0' ≃ₗ[ℝ] ℝ,
      (∀ (x : c) (a : ℝ), Tendsto (fun n => x.1 n) atTop (𝓝 a) → Φ (q c0' x) = a) ∧
      (∀ ξ, ‖Φ ξ‖ = ‖ξ‖) ∧ ∀ x : c, ‖q c0' x‖ = ‖q (c0 ℝ) x.1‖) ∧
    ∀ x : Bdd ℝ, ∃ u ∈ c0 ℝ, ‖x - u‖ = ‖q (c0 ℝ) x‖ :=
  ⟨fun x => ⟨tendsto_limsupAbs x, norm_class x⟩,
    ⟨limIso, fun x _ h => (limIso_q x).trans (lim_eq h), norm_limIso, norm_class'⟩,
    fun x => ⟨_, sub_shaved_mem x, attained x⟩⟩

end Arche.Lessons.First.W5Operators.FarFromZero

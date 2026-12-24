import Arche.Lessons.VectorBundles.Complement
import Mathlib.Topology.Order.IntermediateValue

/-! `top.bundles.homotopy.proof`: along a cylinder over a compact Hausdorff space a vector bundle
does not change. -/

namespace Arche.Lessons.VectorBundles.Homotopy

open Set Topology Matrix Shared VBundle Cocycles Projections
open scoped Matrix.Norms.L2Operator unitInterval

universe u v w t

variable {K : Type t} [RCLike K] {X : Type u} [TopologicalSpace X] {Y : Type w}
  [TopologicalSpace Y] {N : ℕ}

/-! ### Step 1: the cylinder -/

/-- The map `y ↦ (y, t)`. -/
def slice (Y : Type w) [TopologicalSpace Y] (t : I) : C(Y, Y × I) :=
  ⟨fun y => (y, t), by fun_prop⟩

/-- The pullback of `E_p` along `h` is `E_{p ∘ h}`. -/
def pullProj (p : C(X, Matrix (Fin N) (Fin N) K)) (hp : ∀ x, p x * p x = p x) (h : C(Y, X)) :
    Iso ((proj p hp).pull h) (proj (p.comp h) fun y => hp (h y)) where
  lin y := LinearEquiv.refl K (fix (p (h y)))
  cont := proj_continuous_iff.2 ⟨((proj p hp).pull h).cont_base,
    (proj_continuous_iff.1 (continuous_pull_total (proj p hp) h)).2⟩
  cont_symm := by
    have hi := proj_continuous_iff (p := p.comp h) (hp := fun y => hp (h y)).1 continuous_id
    exact pull_continuous_iff.2 ⟨hi.1, proj_continuous_iff.2 ⟨h.continuous.comp hi.1, hi.2⟩⟩

/-- For an orthogonal projection `q` the matrix `2q - 1` preserves the norm, so `‖2q - 1‖ ≤ 1`. -/
lemma norm_two_mul_sub_one_le {q : Matrix (Fin N) (Fin N) K} (h2 : q * q = q) (hs : qᴴ = q) :
    ‖2 * q - 1‖ ≤ 1 := by
  have h1 : (2 * q - 1)ᴴ * (2 * q - 1) = 1 := by
    rw [two_mul, conjTranspose_sub, conjTranspose_add, hs, conjTranspose_one]
    simp only [sub_mul, add_mul, mul_sub, mul_add, h2, one_mul, mul_one]
    abel
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine le_of_eq ?_
  change ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) (2 * q - 1) v‖ = ‖v‖
  have h3 : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) (2 * q - 1))
      (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) (2 * q - 1) v) = v := by
    have := congrArg (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K)) h1
    rw [map_mul, map_one] at this
    have hstar : Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) (2 * q - 1)ᴴ =
        ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) (2 * q - 1)) :=
      map_star (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K)) _
    rw [hstar] at this
    exact DFunLike.congr_fun this v
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := K),
    ← inner_self_eq_norm_sq (𝕜 := K), ← ContinuousLinearMap.adjoint_inner_left, h3]

/-- The times `t` near `s` have `‖p(y, t) - p(y, s)‖ < 1` for all `y` together: the other times are
the image of a closed set under the projection along the compact space `Y`. -/
lemma eventually_near [CompactSpace Y] (p : C(Y × I, Matrix (Fin N) (Fin N) K)) (s : I) :
    ∀ᶠ t in 𝓝 s, ∀ y, ‖p (y, t) - p (y, s)‖ < 1 := by
  let A : Set (Y × I) := {z | 1 ≤ ‖p z - p (z.1, s)‖}
  have hA : IsClosed A := isClosed_le continuous_const
    (p.continuous.sub (p.continuous.comp (continuous_fst.prodMk continuous_const))).norm
  have hB : IsClosed (Prod.snd '' A) := isClosedMap_snd_of_compactSpace A hA
  have hs : s ∉ Prod.snd '' A := by
    rintro ⟨⟨y, _⟩, h, rfl⟩
    have h : 1 ≤ ‖p (y, _) - p (y, _)‖ := h
    rw [sub_self, norm_zero] at h
    exact absurd h (by norm_num)
  filter_upwards [hB.isOpen_compl.mem_nhds hs] with t ht y
  exact not_le.1 fun h => ht ⟨(y, t), h, rfl⟩

/-- The bundles `F_t` for near times are isomorphic. -/
lemma eventually_isom [CompactSpace Y] [T2Space Y] (F : VBundle.{w, v} K (Y × I)) (s : I) :
    ∀ᶠ t in 𝓝 s, Isom (F.pull (slice Y t)) (F.pull (slice Y s)) := by
  obtain ⟨N, ⟨p, hp, hs, hF⟩, -⟩ := VectorBundles.Complement.complement F
  have hFt : ∀ t, Isom (F.pull (slice Y t)) (proj (p.comp (slice Y t)) fun y => hp (y, t)) :=
    fun t => (hF.pull (slice Y t)).trans ⟨pullProj p hp (slice Y t)⟩
  filter_upwards [eventually_near p s] with t ht
  refine ((hFt t).trans (isom_of_near _ _ _ _ fun y => ?_)).trans (hFt s).symm
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (norm_two_mul_sub_one_le (hp (y, s)) (hs (y, s)))).trans_lt (ht y)

open Classical in
/-- `top.bundles.homotopy.proof`, part (a). -/
theorem cylinder [CompactSpace Y] [T2Space Y] (F : VBundle.{w, v} K (Y × I)) :
    Isom (F.pull (slice Y 0)) (F.pull (slice Y 1)) := by
  -- the function that is `1` for `F_t ≅ F_0` and `0` otherwise
  let χ : I → ℝ := fun t => if Isom (F.pull (slice Y t)) (F.pull (slice Y 0)) then 1 else 0
  have hχ : IsLocallyConstant χ := (IsLocallyConstant.iff_eventually_eq χ).2 fun s => by
    filter_upwards [eventually_isom F s] with t ht
    exact if_congr ⟨fun h => ht.symm.trans h, fun h => ht.trans h⟩ rfl rfl
  have h0 : χ 0 = 1 := ite_eq_left (Isom.refl _)
  by_contra h
  have h1 : χ 1 = 0 := ite_eq_right fun h' => h h'.symm
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : I) 0 hχ.continuous
    (show (1 / 2 : ℝ) ∈ Icc (χ 1) (χ 0) by rw [h0, h1]; norm_num)
  by_cases h' : Isom (F.pull (slice Y t)) (F.pull (slice Y 0))
  · rw [show χ t = 1 from ite_eq_left h'] at ht; norm_num at ht
  · rw [show χ t = 0 from ite_eq_right h'] at ht; norm_num at ht

/-! ### Step 2: homotopic maps -/

/-- `top.bundles.homotopy.proof`, part (b). -/
theorem homotopic [CompactSpace Y] [T2Space Y] {f g : C(Y, X)} (h : f.Homotopic g)
    (E : VBundle.{u, v} K X) : Isom (E.pull f) (E.pull g) := by
  obtain ⟨H⟩ := h
  let h' : C(Y × I, X) := ⟨fun z => H (z.2, z.1), H.continuous.comp continuous_swap⟩
  have h0 : h'.comp (slice Y 0) = f := ContinuousMap.ext fun y => H.apply_zero y
  have h1 : h'.comp (slice Y 1) = g := ContinuousMap.ext fun y => H.apply_one y
  have e0 : Isom (E.pull f) ((E.pull h').pull (slice Y 0)) :=
    (Isom.of_eq h0.symm).trans ⟨pullComp E h' (slice Y 0)⟩
  have e1 : Isom (E.pull g) ((E.pull h').pull (slice Y 1)) :=
    (Isom.of_eq h1.symm).trans ⟨pullComp E h' (slice Y 1)⟩
  exact (e0.trans (cylinder (E.pull h'))).trans e1.symm

/-! ### Step 3: contractible spaces -/

/-- The pullback along the constant map with the value `x₀` is `Y × E_{x₀}`. -/
lemma isTrivial_pull_const (E : VBundle.{u, v} K X) (x₀ : X) :
    (E.pull (ContinuousMap.const Y x₀)).IsTrivial := by
  obtain ⟨U, -, hx, k, ⟨φ⟩⟩ := E.exists_frame x₀
  let c : C(Y, X) := ContinuousMap.const Y x₀
  have ψ : (E.pull c).FrameOn (c ⁻¹' U) k := pullFrame c φ
  exact ⟨k, Isom.symm ⟨isoOfFrame (ψ.restrict fun _ _ => hx)⟩⟩

/-- `top.bundles.homotopy.proof`, part (c). -/
theorem isTrivial_of_contraction [CompactSpace Y] [T2Space Y] {y₀ : Y}
    (h : (ContinuousMap.id Y).Homotopic (ContinuousMap.const Y y₀)) (E : VBundle.{w, v} K Y) :
    E.IsTrivial := by
  obtain ⟨k, hk⟩ := isTrivial_pull_const (Y := Y) E y₀
  exact ⟨k, (Isom.symm ⟨pullId E⟩).trans ((homotopic h E).trans hk)⟩

/-- `top.bundles.homotopy.proof`: parts (a), (b) and (c). -/
theorem homotopy (K : Type t) [RCLike K] (Y : Type w) [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] :
    (∀ F : VBundle.{w, v} K (Y × I), Isom (F.pull (slice Y 0)) (F.pull (slice Y 1))) ∧
    (∀ (X : Type u) [TopologicalSpace X] (f g : C(Y, X)), f.Homotopic g →
      ∀ E : VBundle.{u, v} K X, Isom (E.pull f) (E.pull g)) ∧
    ∀ y₀ : Y, (ContinuousMap.id Y).Homotopic (ContinuousMap.const Y y₀) →
      ∀ E : VBundle.{w, v} K Y, E.IsTrivial :=
  ⟨cylinder, fun _ _ _ _ h => homotopic h, fun _ => isTrivial_of_contraction⟩

end Arche.Lessons.VectorBundles.Homotopy

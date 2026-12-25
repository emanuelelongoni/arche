import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option autoImplicit false

namespace Arche.Developments.StickAndTable.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.nearest.shadow.stick-and-table`, stated in the problem
"One shadow after another".
-/

section General

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- `P` is the orthogonal projection onto `U`: for every `v` the vector `P v` lies in `U`, and
`v - P v` is perpendicular to `U`. -/
def IsProjOnto (P : V →ₗ[𝕜] V) (U : Submodule 𝕜 V) : Prop :=
  ∀ v, P v ∈ U ∧ ∀ u ∈ U, inner 𝕜 (v - P v) u = 0

/-- The orthogonal projection onto a subspace of finite dimension exists and is unique. -/
theorem existsUnique_proj (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U] :
    ∃! P : V →ₗ[𝕜] V, IsProjOnto P U := by
  refine ⟨U.starProjection.toLinearMap, fun v => ⟨U.starProjection_apply_mem v,
    fun u hu => U.starProjection_inner_eq_zero v u hu⟩, fun P hP => ?_⟩
  ext v
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hP v).1 (hP v).2).symm

variable {P Q : V →ₗ[𝕜] V} {U W : Submodule 𝕜 V}

/-- The projection keeps each vector of its subspace. -/
theorem IsProjOnto.apply_of_mem (hP : IsProjOnto P U) {u : V} (hu : u ∈ U) : P u = u := by
  have h := (hP u).2 (u - P u) (U.sub_mem hu (hP u).1)
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 h)).symm

/-- A projection can be moved to the other side of the inner product. -/
theorem IsProjOnto.symm (hP : IsProjOnto P U) (v w : V) :
    inner 𝕜 (P v) w = inner 𝕜 v (P w) := by
  have h1 := (hP v).2 (P w) (hP w).1
  have h2 := (hP w).2 (P v) (hP v).1
  rw [inner_sub_left, sub_eq_zero] at h1 h2
  rw [h1, ← inner_conj_symm, h2, inner_conj_symm]

/-- If `P Q` projects onto `X`, then `P Q = Q P`. -/
theorem comm_of_proj (hP : IsProjOnto P U) (hQ : IsProjOnto Q W) {X : Submodule 𝕜 V}
    (h : IsProjOnto (P ∘ₗ Q) X) : P ∘ₗ Q = Q ∘ₗ P := by
  ext v
  refine ext_inner_right 𝕜 fun w => ?_
  rw [h.symm]
  simp only [LinearMap.comp_apply]
  rw [hQ.symm, hP.symm]

/-- If `P Q = Q P`, then `P Q` projects onto the intersection. -/
theorem proj_inf (hP : IsProjOnto P U) (hQ : IsProjOnto Q W) (h : P ∘ₗ Q = Q ∘ₗ P) :
    IsProjOnto (P ∘ₗ Q) (U ⊓ W) := by
  refine fun v => ⟨⟨(hP _).1, ?_⟩, fun u hu => ?_⟩
  · rw [h]
    exact (hQ _).1
  · rw [inner_sub_left, LinearMap.comp_apply, hP.symm, hP.apply_of_mem hu.1, hQ.symm,
      hQ.apply_of_mem hu.2, sub_self]

/-- An operator projects onto at most one subspace. -/
theorem IsProjOnto.unique {X Y : Submodule 𝕜 V} (hX : IsProjOnto P X) (hY : IsProjOnto P Y) :
    X = Y :=
  le_antisymm (fun x hx => hX.apply_of_mem hx ▸ (hY x).1)
    (fun y hy => hY.apply_of_mem hy ▸ (hX y).1)

end General

/-- The claim `m5`. -/
theorem certificate {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] :
    -- a subspace of finite dimension has exactly one orthogonal projection
    (∀ U : Submodule 𝕜 V, FiniteDimensional 𝕜 U → ∃! P : V →ₗ[𝕜] V, IsProjOnto P U) ∧
    (∀ (U W : Submodule 𝕜 V) (P Q : V →ₗ[𝕜] V), IsProjOnto P U → IsProjOnto Q W →
      -- if `U` is contained in `W`, then `P Q = P` and `Q P = P`
      (U ≤ W → P ∘ₗ Q = P ∧ Q ∘ₗ P = P) ∧
      -- `P Q` is an orthogonal projection if and only if `P Q = Q P`
      ((∃ X, IsProjOnto (P ∘ₗ Q) X) ↔ P ∘ₗ Q = Q ∘ₗ P) ∧
      -- and then it projects onto the intersection and onto no other subspace
      (P ∘ₗ Q = Q ∘ₗ P → ∀ X, IsProjOnto (P ∘ₗ Q) X ↔ X = U ⊓ W)) ∧
    -- the first axis and the line of (1, 1) in the real plane
    (∀ P Q : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      IsProjOnto P (Submodule.span ℝ {!₂[1, 0]}) → IsProjOnto Q (Submodule.span ℝ {!₂[1, 1]}) →
      P ∘ₗ Q ≠ Q ∘ₗ P) := by
  refine ⟨fun U _ => existsUnique_proj U, fun U W P Q hP hQ => ⟨fun hUW => ?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · have h : Q ∘ₗ P = P := by
      ext v
      exact hQ.apply_of_mem (hUW (hP v).1)
    refine ⟨?_, h⟩
    ext v
    refine ext_inner_right 𝕜 fun w => ?_
    rw [LinearMap.comp_apply, hP.symm, hQ.symm, ← LinearMap.comp_apply, h, hP.symm]
  · rintro ⟨X, hX⟩
    exact comm_of_proj hP hQ hX
  · exact fun h => ⟨_, proj_inf hP hQ h⟩
  · rintro h X
    constructor
    · exact fun hX => hX.unique (proj_inf hP hQ h)
    · rintro rfl
      exact proj_inf hP hQ h
  · intro P Q hP hQ h
    -- `Q (1, 0)` is a multiple of `(1, 1)`, and it lies on the first axis too, so it is 0
    have hP1 : P !₂[1, 0] = !₂[1, 0] := hP.apply_of_mem (Submodule.mem_span_singleton_self _)
    have h1 : P (Q !₂[1, 0]) = Q !₂[1, 0] := by
      have := LinearMap.congr_fun h !₂[1, 0]
      rwa [LinearMap.comp_apply, LinearMap.comp_apply, hP1] at this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hQ !₂[1, 0]).1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hP (Q !₂[1, 0])).1
    rw [h1, ← ha] at hb
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hb
    have ha0 : a = 0 := by simpa using h2.symm
    have h3 := (hQ !₂[1, 0]).2 _ (Submodule.mem_span_singleton_self _)
    rw [← ha, ha0] at h3
    simp [PiLp.inner_apply, Fin.sum_univ_two] at h3

end Arche.Developments.StickAndTable.Claim5

import Mathlib

namespace Arche.Lessons.CertFour.LinEuclidean.InnerProducts
open ComplexConjugate

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- An inner product in the linear-first convention, on a real or complex vector space: linear in the
first variable, conjugate symmetric, and with `⟨v, v⟩` real and positive for `v ≠ 0`. -/
structure IsInner (B : V → V → 𝕜) : Prop where
  add_left : ∀ u v w, B (u + v) w = B u w + B v w
  smul_left : ∀ (c : 𝕜) v w, B (c • v) w = c * B v w
  conj_symm : ∀ v w, B w v = conj (B v w)
  pos : ∀ v, v ≠ 0 → ∃ r : ℝ, 0 < r ∧ B v v = r

namespace IsInner
variable {B : V → V → 𝕜} (h : IsInner B)
include h

lemma zero_left (w : V) : B 0 w = 0 := by simpa using h.smul_left 0 0 w

lemma sub_left (u v w : V) : B (u - v) w = B u w - B v w := by
  rw [sub_eq_add_neg, ← neg_one_smul 𝕜 v, h.add_left, h.smul_left]; ring

lemma eq_zero {v : V} (hv : B v v = 0) : v = 0 := by
  by_contra hne
  obtain ⟨r, hr, e⟩ := h.pos v hne
  rw [hv] at e
  exact hr.ne' (by exact_mod_cast e.symm)

lemma zero_right (w : V) : B w 0 = 0 := by rw [h.conj_symm, h.zero_left, map_zero]

lemma add_right (w u v : V) : B w (u + v) = B w u + B w v := by
  rw [h.conj_symm (u + v), h.add_left, map_add, ← h.conj_symm, ← h.conj_symm]

lemma smul_right (c : 𝕜) (w v : V) : B w (c • v) = conj c * B w v := by
  rw [h.conj_symm (c • v), h.smul_left, map_mul, ← h.conj_symm]
end IsInner

/-- grp.linear.inner-product-from-basis.proof-coordinate-sum -/
theorem innerFromBasis [FiniteDimensional 𝕜 V] {ι : Type*} [DecidableEq ι] (b : Module.Basis ι 𝕜 V) :
    ∃ B : V → V → 𝕜, IsInner B ∧ ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite ι
  -- the coordinate sum
  refine ⟨fun v w => ∑ i, b.repr v i * conj (b.repr w i), ⟨fun u v w => ?_, fun c v w => ?_,
    fun v w => ?_, fun v hv => ?_⟩, fun i j => ?_⟩
  · simp [add_mul, Finset.sum_add_distrib]
  · simp [Finset.mul_sum, mul_assoc]
  · simp [map_sum, mul_comm]
  · refine ⟨∑ i, ‖b.repr v i‖ ^ 2, ?_, ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
        by_contra! h0
        exact hv (b.repr.map_eq_zero_iff.1 (Finsupp.ext h0))
      exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ i, by positivity⟩
    · push_cast
      exact Finset.sum_congr rfl fun i _ => RCLike.mul_conj _
  · simp only [Module.Basis.repr_self]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Finsupp.single_apply, Ne.symm hij]
    · intro k _ hk; simp [Finsupp.single_apply, Ne.symm hk]
    · simp

/-- grp.linear.orthogonal-complement-decomposition.proof-solve-the-gram-system -/
theorem orthogonalDecomposition [FiniteDimensional 𝕜 V] {B : V → V → 𝕜} (h : IsInner B)
    (W : Submodule 𝕜 V) (v : V) :
    ∃! p : V × V, p.1 ∈ W ∧ (∀ w ∈ W, B p.2 w = 0) ∧ v = p.1 + p.2 := by
  -- a basis of `W`, and the linear map from the coefficients of `w` to the list `⟨w, wⱼ⟩`
  let b := Module.finBasis 𝕜 W
  let w (c : Fin (Module.finrank 𝕜 W) → 𝕜) : W := ∑ i, c i • b i
  have w_add (c d) : w (c + d) = w c + w d := by simp [w, add_smul, Finset.sum_add_distrib]
  have w_smul (a : 𝕜) (c) : w (a • c) = a • w c := by simp [w, Finset.smul_sum, smul_smul]
  let Γ : (Fin (Module.finrank 𝕜 W) → 𝕜) →ₗ[𝕜] (Fin (Module.finrank 𝕜 W) → 𝕜) :=
    { toFun := fun c j => B (w c) (b j)
      map_add' := fun c d => funext fun j => by simp [w_add, h.add_left]
      map_smul' := fun a c => funext fun j => by simp [w_smul, h.smul_left] }
  -- orthogonal to the basis means orthogonal to `W`
  have orth (u : V) (hu : ∀ j, B u (b j) = 0) (x : V) (hx : x ∈ W) : B u x = 0 := by
    have key (y : W) : B u y = 0 := by
      induction b.mem_span y using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hu j
      | zero => exact h.zero_right u
      | add y z _ _ hy hz => rw [Submodule.coe_add, h.add_right, hy, hz, add_zero]
      | smul a y _ hy => rw [Submodule.coe_smul, h.smul_right, hy, mul_zero]
    exact key ⟨x, hx⟩
  -- the kernel is zero: such a vector is orthogonal to itself
  have zero (x : V) (hx : x ∈ W) (h0 : ∀ j, B x (b j) = 0) : x = 0 :=
    h.eq_zero (orth x h0 x hx)
  have inj : Function.Injective Γ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have w0 : w c = 0 := Subtype.ext (zero _ (w c).2 fun j => congrFun hc j)
    exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent c w0)
  -- equal finite dimensions, so the map is onto
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 inj fun j => B v (b j)
  refine ⟨(w c, v - w c), ⟨(w c).2, orth _ fun j => ?_, by simp⟩, ?_⟩
  · rw [h.sub_left, sub_eq_zero]; exact (congrFun hc j).symm
  · rintro ⟨x, u⟩ ⟨hx, hu, hv⟩
    dsimp only at hx hu hv
    have e : x - w c = 0 := by
      refine zero _ (W.sub_mem hx (w c).2) fun j => ?_
      have e1 : B (w c) (b j) = B v (b j) := congrFun hc j
      rw [h.sub_left, e1, hv, h.add_left, hu _ (b j).2]; ring
    have e' : x = w c := sub_eq_zero.1 e
    exact Prod.ext e' (by rw [hv, e']; simp)

end Arche.Lessons.CertFour.LinEuclidean.InnerProducts

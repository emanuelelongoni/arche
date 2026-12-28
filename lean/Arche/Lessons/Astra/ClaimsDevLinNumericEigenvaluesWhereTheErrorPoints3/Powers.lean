import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.Powers

open Filter Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The scaled iterate of a vector with no faster components converges
to its component in the selected eigendirection. -/
lemma scaled (b : Module.Basis ι ℂ E) (i : ι)
    (A : E →ₗ[ℂ] E) (l : ι → ℂ) (eig : ∀ a, A (b a) = l a • b a)
    (nz : l i ≠ 0) (z : E) (dominates : ∀ a, a ≠ i → b.repr z a ≠ 0 → ‖l a‖ < ‖l i‖) :
    Tendsto (fun k : ℕ => ((l i)^k)⁻¹ • (A^k) z) atTop (𝓝 (b.repr z i • b i)) := by
  classical
  have step (a : ι) (k : ℕ) : (A^k) (b a) = (l a)^k • b a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, eig, smul_smul, pow_succ]
  let term (a : ι) (k : ℕ) := ((l a / l i)^k * b.repr z a) • b a
  have decomp (k : ℕ) : ((l i)^k)⁻¹ • (A^k) z = ∑ a, term a k := by
    conv_lhs => rw [← b.sum_repr z, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [term, map_smul, step, smul_smul, div_eq_mul_inv]
    ring_nf
  have lim (a : ι) :
      Tendsto (term a) atTop (𝓝 (if a = i then b.repr z i • b i else 0)) := by
    by_cases ha : a = i
    · subst a
      simp [term, div_self nz]
    rw [ite_eq_right ha]
    by_cases h : b.repr z a = 0
    · simp [term, h]
    have small : ‖l a / l i‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one (norm_pos_iff.mpr nz)).mpr (dominates a ha h)
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).mul_const
      (b.repr z a)).smul_const (b a)
  simp_rw [decomp]
  simpa using tendsto_finsetSum Finset.univ fun a _ => lim a

lemma span_iff (u v : E) (P : Submodule ℂ E) :
    Submodule.span ℂ {u,v} ≤ P ↔ u ∈ P ∧ v ∈ P := by
  rw [Submodule.span_le]
  constructor
  · intro h
    exact ⟨h (by simp),h (by simp)⟩
  · rintro ⟨hu,hv⟩ t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact hu
    · exact hv

/-- Two eliminations of the leading coordinates, with invertible scalings,
preserve the span at every iterate. -/
theorem powers (b : Module.Basis ι ℂ E) (i j : ι) (ij : i ≠ j)
    (A : E →ₗ[ℂ] E) (l : ι → ℂ) (eig : ∀ a, A (b a) = l a • b a)
    (nz : ∀ a, l a ≠ 0) (gap : ‖l j‖ < ‖l i‖)
    (rest : ∀ a, a ≠ i → a ≠ j → ‖l a‖ < ‖l j‖) (x y : E)
    (det : b.repr x i * b.repr y j - b.repr y i * b.repr x j ≠ 0) :
    ∃ u v : ℕ → E, Tendsto u atTop (𝓝 (b i)) ∧ Tendsto v atTop (𝓝 (b j)) ∧
      ∀ k, Submodule.span ℂ {u k, v k} = Submodule.span ℂ {(A^k) x, (A^k) y} := by
  let D := b.repr x i * b.repr y j - b.repr y i * b.repr x j
  have nd : D ≠ 0 := det
  let z := b.repr y j • x - b.repr x j • y
  let w := b.repr x i • y - b.repr y i • x
  have zi : b.repr z i = D := by simp [z,D]; ring
  have wj : b.repr w j = D := by simp [w,D]
  have wi : b.repr w i = 0 := by simp [w,mul_comm]
  let u (k : ℕ) := D⁻¹ • (((l i)^k)⁻¹ • (A^k) z)
  let v (k : ℕ) := D⁻¹ • (((l j)^k)⁻¹ • (A^k) w)
  refine ⟨u,v,?_,?_,fun k => ?_⟩
  · have h := scaled b i A l eig (nz i) z (by
      intro a ha _
      by_cases hj : a = j
      · rwa [hj]
      exact (rest a ha hj).trans gap)
    rw [zi] at h
    simpa only [inv_smul_smul₀ nd] using h.const_smul D⁻¹
  · have h := scaled b j A l eig (nz j) w (by
      intro a ha h
      exact rest a (by rintro rfl; exact h wi) ha)
    rw [wj] at h
    simpa only [inv_smul_smul₀ nd] using h.const_smul D⁻¹
  · apply le_antisymm
    · rw [span_iff]
      let P := Submodule.span ℂ {(A^k) x,(A^k) y}
      obtain ⟨hx,hy⟩ := (span_iff _ _ P).mp le_rfl
      simp only [u,v,z,w,map_sub,map_smul]
      exact ⟨P.smul_mem _ (P.smul_mem _ (P.sub_mem (P.smul_mem _ hx) (P.smul_mem _ hy))),
        P.smul_mem _ (P.smul_mem _ (P.sub_mem (P.smul_mem _ hy) (P.smul_mem _ hx)))⟩
    · rw [span_iff]
      let P := Submodule.span ℂ {u k, v k}
      obtain ⟨hu,hv⟩ := (span_iff _ _ P).mp le_rfl
      have hz : (A^k) z ∈ P := by
        simpa only [u, smul_inv_smul₀ nd, smul_inv_smul₀ (pow_ne_zero k (nz i))] using
          P.smul_mem ((l i)^k) (P.smul_mem D hu)
      have hw : (A^k) w ∈ P := by
        simpa only [v, smul_inv_smul₀ nd, smul_inv_smul₀ (pow_ne_zero k (nz j))] using
          P.smul_mem ((l j)^k) (P.smul_mem D hv)
      have hx : b.repr x i • z + b.repr x j • w = D • x := by
        unfold z w D
        module
      have hy : b.repr y i • z + b.repr y j • w = D • y := by
        unfold z w D
        module
      have combine (a c : ℂ) (s : E) (hs : a • z + c • w = D • s) : (A^k) s ∈ P := by
        have e : a • (A^k) z + c • (A^k) w = D • (A^k) s := by
          rw [← map_smul, ← map_smul, ← map_add, hs, map_smul]
        have h := P.add_mem (P.smul_mem a hz) (P.smul_mem c hw)
        rw [e] at h
        simpa only [inv_smul_smul₀ nd] using P.smul_mem D⁻¹ h
      exact ⟨combine _ _ _ hx,combine _ _ _ hy⟩

end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints3.Powers

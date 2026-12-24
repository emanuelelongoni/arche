import Arche.Lessons.HopfAlgebras.Shared

/-! # The antipode reverses products and coproducts -/

namespace Arche.Lessons.HopfAlgebras.Antipode

open TensorProduct Coalgebra Shared HopfAlgebra

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- `g(a ⊗ b) = S(b) S(a)`. -/
noncomputable def reversed (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] :
    H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ TensorProduct.map (antipode k) (antipode k) ∘ₗ
    (TensorProduct.comm k H H).toLinearMap

@[simp] lemma reversed_tmul (a b : H) :
    reversed k H (a ⊗ₜ b) = antipode k b * antipode k a := by simp [reversed]

/-- `Δ(a ⊗ b) = ∑ (a₁ ⊗ b₁) ⊗ (a₂ ⊗ b₂)`, inserted into a convolution. -/
lemma conv_tmul (F G : H ⊗[k] H →ₗ[k] H) (a b : H) :
    conv F G (a ⊗ₜ b) = ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
      F ((ℛ k a).left i ⊗ₜ (ℛ k b).left j) * G ((ℛ k a).right i ⊗ₜ (ℛ k b).right j) := by
  rw [conv_apply, TensorProduct.comul_tmul]
  conv_lhs => rw [← (ℛ k a).eq, ← (ℛ k b).eq]
  simp [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  rw [Finset.sum_comm]

/-- `∑ a₁b₁ ⊗ a₂b₂ = Δ(ab)`. -/
lemma comul_mul_sum (a b : H) :
    ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
      ((ℛ k a).left i * (ℛ k b).left j) ⊗ₜ[k] ((ℛ k a).right i * (ℛ k b).right j)
      = comul (a * b) := by
  rw [Bialgebra.comul_mul]
  conv_rhs => rw [← (ℛ k a).eq, ← (ℛ k b).eq]
  simp [Finset.sum_mul_sum]

/-- Step 1, first line: `(f * m)(a ⊗ b) = ∑ S(a₁b₁) a₂b₂ = ε(ab) 1`. -/
lemma left_inverse_mul :
    conv (antipode k ∘ₗ LinearMap.mul' k H) (LinearMap.mul' k H) = unit k (H ⊗[k] H) H := by
  refine TensorProduct.ext' fun a b => ?_
  have h := LinearMap.congr_fun (antipode_conv_id (k := k) (H := H)) (a * b)
  rw [conv_apply, ← comul_mul_sum] at h
  rw [conv_tmul]
  simpa [mul_comm] using h

/-- Step 1, second line: `(m * g)(a ⊗ b) = ∑ a₁b₁S(b₂)S(a₂) = ε(b) ∑ a₁S(a₂) = ε(a)ε(b) 1`. -/
lemma right_inverse_mul :
    conv (LinearMap.mul' k H) (reversed k H) = unit k (H ⊗[k] H) H := by
  refine TensorProduct.ext' fun a b => ?_
  have ha := LinearMap.congr_fun (id_conv_antipode (k := k) (H := H)) a
  have hb := LinearMap.congr_fun (id_conv_antipode (k := k) (H := H)) b
  rw [conv_repr _ _ (ℛ k a)] at ha
  rw [conv_repr _ _ (ℛ k b)] at hb
  simp only [LinearMap.id_apply, unit_apply] at ha hb
  rw [conv_tmul]
  calc _ = ∑ i ∈ (ℛ k a).index, (ℛ k a).left i *
        (∑ j ∈ (ℛ k b).index, (ℛ k b).left j * antipode k ((ℛ k b).right j)) *
          antipode k ((ℛ k a).right i) := by
        simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = algebraMap k H (counit b) *
        ∑ i ∈ (ℛ k a).index, (ℛ k a).left i * antipode k ((ℛ k a).right i) := by
        rw [hb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Algebra.commutes, mul_assoc]
    _ = _ := by
        rw [ha, unit_apply, TensorProduct.counit_tmul, ← map_mul]
        simp [mul_comm]

/-- Part (a). -/
theorem antipode_mul_rev (a b : H) : antipode k (a * b) = antipode k b * antipode k a := by
  simpa using LinearMap.congr_fun (inverse_unique left_inverse_mul right_inverse_mul) (a ⊗ₜ[k] b)

/-- For `h = 1` the condition for the antipode is `S(1) 1 = 1`. -/
theorem antipode_unit : antipode k (1 : H) = 1 := by
  have h := LinearMap.congr_fun (antipode_conv_id (k := k) (H := H)) 1
  simpa only [conv_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply, unit_apply,
    Bialgebra.counit_one, map_one, mul_one] using h

/-- `g(h) = ∑ S(h₂) ⊗ S(h₁)`. -/
noncomputable def swapped (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] :
    H →ₗ[k] H ⊗[k] H :=
  TensorProduct.map (antipode k) (antipode k) ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ comul

lemma swapped_repr {ι : Type*} {h : H} (r : Coalgebra.Repr k h ι) :
    swapped k H h = ∑ i ∈ r.index, antipode k (r.right i) ⊗ₜ[k] antipode k (r.left i) := by
  simp [swapped, ← r.eq]

/-- `a ↦ a ⊗ 1` and `a ↦ 1 ⊗ a`. -/
noncomputable abbrev inl (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] :
    H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
noncomputable abbrev inr (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] :
    H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight

/-- Step 2, first line: `(f * Δ)(h) = Δ(∑ S(h₁) h₂) = ε(h) 1 ⊗ 1`. -/
lemma left_inverse_comul :
    conv (comul ∘ₗ antipode k) (comul (R := k) (A := H)) = unit k H (H ⊗[k] H) := by
  have h := algHom_conv (Bialgebra.comulAlgHom k H) (antipode k) LinearMap.id
  rw [antipode_conv_id, algHom_unit] at h
  exact h.symm

/-- `Δ(h) = ∑ (h₁ ⊗ 1)(1 ⊗ h₂)`. -/
lemma comul_eq_conv :
    (comul : H →ₗ[k] H ⊗[k] H) = conv (inl k H).toLinearMap (inr k H).toLinearMap := by
  ext h
  rw [conv_repr _ _ (ℛ k h)]
  simp [(ℛ k h).eq]

/-- `∑ S(h₂) ⊗ S(h₁) = ∑ (1 ⊗ S(h₁))(S(h₂) ⊗ 1)`. -/
lemma swapped_eq_conv :
    swapped k H = conv ((inr k H).toLinearMap ∘ₗ antipode k)
      ((inl k H).toLinearMap ∘ₗ antipode k) := by
  ext h
  rw [conv_repr _ _ (ℛ k h), swapped_repr (ℛ k h)]
  simp

/-- Step 2, second line: in `∑ h₁S(h₄) ⊗ h₂S(h₃)` the two inner factors give `ε(h₂) 1`, then the
two outer ones give `ε(h) 1`. -/
lemma right_inverse_comul :
    conv (comul (R := k) (A := H)) (swapped k H) = unit k H (H ⊗[k] H) := by
  have hr : conv (inr k H).toLinearMap ((inr k H).toLinearMap ∘ₗ antipode k)
      = unit k H (H ⊗[k] H) := by
    have h := algHom_conv (inr k H) LinearMap.id (antipode k)
    rw [id_conv_antipode, algHom_unit] at h
    exact h.symm
  have hl : conv (inl k H).toLinearMap ((inl k H).toLinearMap ∘ₗ antipode k)
      = unit k H (H ⊗[k] H) := by
    have h := algHom_conv (inl k H) LinearMap.id (antipode k)
    rw [id_conv_antipode, algHom_unit] at h
    exact h.symm
  rw [comul_eq_conv, swapped_eq_conv, conv_assoc, ← conv_assoc (inr k H).toLinearMap, hr,
    unit_conv, hl]

/-- Part (b), for every way to write `Δ(h)`. -/
theorem comul_antipode_rev {ι : Type*} {h : H} (r : Coalgebra.Repr k h ι) :
    comul (R := k) (antipode k h)
      = ∑ i ∈ r.index, antipode k (r.right i) ⊗ₜ[k] antipode k (r.left i) := by
  rw [← swapped_repr r]
  exact LinearMap.congr_fun (inverse_unique left_inverse_comul right_inverse_comul) h

/-- `ε(S(h)) = ∑ ε(S(h₁)) ε(h₂) = ε(∑ S(h₁) h₂) = ε(h)`. -/
theorem counit_antipode_eq (h : H) : counit (R := k) (antipode k h) = counit h := by
  have h1 := LinearMap.congr_fun (antipode_conv_id (k := k) (H := H)) h
  rw [conv_repr _ _ (ℛ k h)] at h1
  have h2 := congrArg (counit (R := k)) h1
  simp only [map_sum, Bialgebra.counit_mul, LinearMap.id_apply, unit_apply,
    Bialgebra.counit_algebraMap] at h2
  rw [← h2]
  conv_lhs => rw [← sum_smul_counit (ℛ k h)]
  simp [mul_comm, -counit_antipode]

/-- Step 3. If `∑ S(h₂) h₁ = ε(h) 1` for all `h`, then `S² = id`. -/
theorem square_of_reversed
    (hS : ∀ h : H, ∑ i ∈ (ℛ k h).index, antipode k ((ℛ k h).right i) * (ℛ k h).left i
      = algebraMap k H (counit h)) (h : H) : antipode k (antipode k h) = h := by
  have right : conv (antipode k) (antipode k ∘ₗ antipode k) = unit k H H := by
    ext h
    have h1 := congrArg (antipode k) (hS h)
    rw [conv_repr _ _ (ℛ k h)]
    simpa [antipode_mul_rev, Algebra.algebraMap_eq_smul_one, antipode_unit] using h1
  exact (LinearMap.congr_fun (inverse_unique id_conv_antipode right) h).symm

/-- **ring.hopf.antipode.proof.** The antipode reverses products and coproducts, it respects `1`
and the counit, and its square is the identity if `H` is commutative or cocommutative. -/
theorem antipode_rules (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] :
    ((∀ a b : H, antipode k (a * b) = antipode k b * antipode k a) ∧ antipode k (1 : H) = 1) ∧
    ((∀ h : H, comul (R := k) (antipode k h) = ∑ i ∈ (ℛ k h).index,
        antipode k ((ℛ k h).right i) ⊗ₜ[k] antipode k ((ℛ k h).left i)) ∧
      ∀ h : H, counit (R := k) (antipode k h) = counit h) ∧
    (((∀ a b : H, a * b = b * a) ∨
        ∀ h : H, TensorProduct.comm k H H (comul h) = comul h) →
      ∀ h : H, antipode k (antipode k h) = h) := by
  refine ⟨⟨antipode_mul_rev, antipode_unit⟩,
    ⟨fun h => comul_antipode_rev _, counit_antipode_eq⟩, ?_⟩
  rintro (hc | hc)
  · refine square_of_reversed fun h => ?_
    have h1 := LinearMap.congr_fun (id_conv_antipode (k := k) (H := H)) h
    rw [conv_repr _ _ (ℛ k h)] at h1
    simpa [hc (antipode k _) _] using h1
  · refine square_of_reversed fun h => ?_
    have h1 := LinearMap.congr_fun (antipode_conv_id (k := k) (H := H)) h
    rw [conv_apply, ← hc h, ← (ℛ k h).eq] at h1
    simpa using h1

end Arche.Lessons.HopfAlgebras.Antipode

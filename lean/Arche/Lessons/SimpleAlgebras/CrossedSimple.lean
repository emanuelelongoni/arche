import Arche.Lessons.SimpleAlgebras.CrossedAlgebra

/-! Crossed products are central simple algebras in which `L` is its own centraliser: the second half of
step 1 of `ring.simple-algebras.crossed.proof`. -/

namespace Arche.Lessons.SimpleAlgebras.CrossedSimple
open Module CrossedAlgebra
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (c : FactorSet K L)

lemma incl_mul_apply (y : L) (z : Crossed c) (ρ) : (incl c y * z) ρ = y * z ρ := by
  induction z using induct c with
  | h0 => simp
  | ha z z' h h' => rw [mul_add, coeffAdd, h, h', coeffAdd, mul_add]
  | h σ x =>
    rw [incl_mono]
    by_cases h : ρ = σ
    · subst h; simp
    · simp [mono_ne c h]

lemma mul_incl_apply (y : L) (z : Crossed c) (ρ) : (z * incl c y) ρ = z ρ * ρ y := by
  induction z using induct c with
  | h0 => simp
  | ha z z' h h' => rw [add_mul, coeffAdd, h, h', coeffAdd, add_mul]
  | h σ x =>
    rw [mono_eq, mul_assoc, u_incl, ← mul_assoc, ← map_mul, ← mono_eq, ← mono_eq]
    by_cases h : ρ = σ
    · subst h; simp
    · simp [mono_ne c h]

/-- An element of `A_c` commutes with `L` exactly if it lies in `L`: from `x_σ(σ(y) - y) = 0`. -/
theorem commutes_iff (z : Crossed c) : (∀ y, incl c y * z = z * incl c y) ↔ ∃ x, incl c x = z := by
  constructor
  · intro h
    refine ⟨z 1 * c.1 1 1, ?_⟩
    rw [← mono_one]
    ext σ
    by_cases hσ : σ = 1
    · subst hσ; simp
    · obtain ⟨y,hy⟩ : ∃ y, σ y ≠ y := by
        by_contra e
        push Not at e
        exact hσ (AlgEquiv.ext e)
      have := congrFun (h y) σ
      rw [incl_mul_apply, mul_incl_apply] at this
      have : z σ * (σ y - y) = 0 := by linear_combination -this
      rw [mono_ne c hσ, (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hy)]
  · rintro ⟨x,rfl⟩ y
    rw [← map_mul, ← map_mul, mul_comm]

instance : FiniteDimensional K (Crossed c) := inferInstanceAs (FiniteDimensional K ((L ≃ₐ[K] L) → L))

theorem dim [IsGalois K L] : finrank K (Crossed c) = finrank K L ^ 2 := by
  change finrank K ((L ≃ₐ[K] L) → L) = _
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, smul_eq_mul, pow_two]

/-- An element of `L` that commutes with all `u_σ` is in `K`. -/
instance central [IsGalois K L] : Algebra.IsCentral K (Crossed c) where
  out := by
    intro z hz
    rw [Subalgebra.mem_center_iff] at hz
    obtain ⟨x,rfl⟩ := (commutes_iff c z).mp fun y => hz _
    obtain ⟨k,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x).mpr fun σ => by
      have := hz (u c σ)
      rw [u_incl] at this
      exact (incl c).toRingHom.injective ((u_unit c σ).mul_right_cancel this)
    exact Algebra.mem_bot.mpr ⟨k, ((incl c).commutes k).symm⟩

lemma mul_u_apply (z : Crossed c) (τ ρ) : (z * u c τ) ρ = z (ρ*τ⁻¹) * c.1 (ρ*τ⁻¹) τ := by
  rw [coeffMul, Finset.sum_eq_single (ρ*τ⁻¹) (fun π _ h => ?_) (by simp)]
  · have : (ρ*τ⁻¹)⁻¹*ρ = τ := by group
    rw [this]; simp [u]
  · rw [u, mono_ne c (fun e => h (by rw [← e]; group))]; simp

/-- A two-sided ideal contains with `z ≠ 0` also `1`, by an element with the least number of nonzero
coefficients. -/
instance simple : IsSimpleRing (Crossed c) := by
  classical
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  by_cases hI : I = ⊥
  · exact .inl hI
  right
  obtain ⟨x,hx,h0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI)
  let supp (z : Crossed c) : Finset (L ≃ₐ[K] L) := {σ | z σ ≠ 0}
  have ex : ∃ n : ℕ, ∃ z ∈ I, z ≠ 0 ∧ (supp z).card = n :=
    ⟨_, x, hx, fun h => h0 (h.symm ▸ TwoSidedIdeal.zero_mem _), rfl⟩
  obtain ⟨v,hv,vn,hm⟩ := Nat.find_spec ex
  obtain ⟨σ,hσ⟩ : ∃ σ, v σ ≠ 0 := by
    by_contra e
    push Not at e
    exact vn (coeffExt c e)
  -- After multiplication by a symbol the coefficient at `1` is not `0`.
  let z := v * u c σ⁻¹
  have hz : z ∈ I := I.mul_mem_right _ _ hv
  have za (ρ) : z ρ = v (ρ*σ) * c.1 (ρ*σ) σ⁻¹ := by
    have := mul_u_apply c v σ⁻¹ ρ
    rwa [inv_inv] at this
  have zc : (supp z).card ≤ (supp v).card := by
    refine Finset.card_le_card_of_injOn (· * σ) (fun ρ hρ => ?_) (mul_left_injective σ).injOn
    simp only [supp, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hρ ⊢
    exact left_ne_zero_of_mul ((za ρ).symm.trans_ne hρ)
  have z1 : z 1 ≠ 0 := by
    rw [za, one_mul]
    exact mul_ne_zero hσ (Units.ne_zero _)
  have only (τ) (hτ : τ ≠ 1) : z τ = 0 := by
    by_contra ht
    obtain ⟨y,hy⟩ : ∃ y, τ y ≠ y := by
      by_contra e
      push Not at e
      exact hτ (AlgEquiv.ext e)
    let w := incl c y * z - z * incl c y
    have hw (ρ) : w ρ = z ρ * (y - ρ y) := by
      simp only [w, coeffSub, incl_mul_apply, mul_incl_apply]; ring
    have hwI : w ∈ I := I.sub_mem (I.mul_mem_left _ _ hz) (I.mul_mem_right _ _ hz)
    have hw0 : w ≠ 0 := fun e => by
      have := (hw τ).symm.trans (congrFun e τ)
      exact mul_ne_zero ht (sub_ne_zero.mpr hy.symm) this
    have sub : supp w ⊂ supp z := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨1, by simpa [supp] using z1, by simp [supp, hw]⟩
      · intro ρ hρ
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, hw] at hρ ⊢
        exact left_ne_zero_of_mul hρ
    exact (Nat.find_min' ex ⟨w,hwI,hw0,rfl⟩).not_gt
      (lt_of_lt_of_le (Finset.card_lt_card sub) (zc.trans_eq hm))
  have e : z = incl c (z 1 * c.1 1 1) := by
    rw [← mono_one]
    ext τ
    by_cases hτ : τ = 1
    · subst hτ; simp
    · rw [only τ hτ, mono_ne c hτ]
  obtain ⟨w,hw⟩ := ((IsUnit.mk0 _ (mul_ne_zero z1 (c.1 1 1).ne_zero)).map (incl c)).exists_left_inv
  exact I.eq_top (hw ▸ I.mul_mem_left w _ (e ▸ hz))

end Arche.Lessons.SimpleAlgebras.CrossedSimple

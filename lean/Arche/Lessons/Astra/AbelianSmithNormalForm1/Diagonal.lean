import Arche.Lessons.ModulesPid.Smith

namespace Arche.Lessons.Astra.AbelianSmithNormalForm1.Diagonal
open Matrix Module
variable {m n : ℕ}

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ
abbrev Vec (n : ℕ) := Fin n → ℤ

private lemma imageD {R : Type*} [CommRing R]
    (D : Matrix (Fin m) (Fin n) R) (d : Fin n → R)
    (tail : ∀ j : Fin n, m ≤ j.val → d j = 0)
    (diag : ∀ i j, D i j = if i.val = j.val then d j else 0)
    (v : Fin n → R) :
    (∃ x, x ᵥ* D = v) ↔ ∀ j, d j ∣ v j := by
  constructor
  · rintro ⟨x,rfl⟩ j
    rw [vecMul,dotProduct]
    apply Finset.dvd_sum
    intro i _
    rw [diag]
    split <;> simp
  · intro h
    choose c hc using h
    refine ⟨fun i => if hi : i.val < n then c ⟨i.val,hi⟩ else 0,?_⟩
    funext j
    rw [hc,vecMul,dotProduct]
    by_cases hj : j.val < m
    · rw [Finset.sum_eq_single (⟨j.val,hj⟩ : Fin m)]
      · simp [diag,mul_comm]
      · intro i _ hi
        have ne : i.val ≠ j.val := fun e => hi (Fin.ext e)
        simp [diag,ne]
      · simp
    · simp [diag,tail j (le_of_not_gt hj)]

private lemma image {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin n) R)
    (P : Matrix (Fin m) (Fin m) R) (Q : Matrix (Fin n) (Fin n) R)
    (d : Fin n → R) (hp : IsUnit P) (hq : IsUnit Q)
    (tail : ∀ j : Fin n, m ≤ j.val → d j = 0)
    (diag : ∀ i j, (P*A*Q) i j = if i.val = j.val then d j else 0)
    (v : Fin n → R) :
    (∃ x, x ᵥ* A = v) ↔ ∀ j, d j ∣ (v ᵥ* Q) j := by
  rw [← imageD _ _ tail diag]
  obtain ⟨U,rfl⟩ := hp
  obtain ⟨W,rfl⟩ := hq
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨x ᵥ* U⁻¹.val,?_⟩
    rw [← vecMul_vecMul,← vecMul_vecMul,vecMul_vecMul x U⁻¹.val U.val,Units.inv_mul,vecMul_one]
  · rintro ⟨x,h⟩
    refine ⟨x ᵥ* U.val,?_⟩
    rw [← vecMul_vecMul,← vecMul_vecMul] at h
    simpa only [vecMul_vecMul _ W.val W⁻¹.val,Units.mul_inv,vecMul_one] using
      congrArg (fun w => w ᵥ* W⁻¹.val) h

def psi (Q : Mat n n) (d : Fin n → ℤ) : Vec n →ₗ[ℤ] ((j : Fin n) → ZMod (d j).natAbs) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun v j => ((v ᵥ* Q) j : ZMod (d j).natAbs)
    map_zero' := by ext j; simp
    map_add' := by intro x y; ext j; simp [add_vecMul] }

private lemma surj (Q : Mat n n) (d : Fin n → ℤ) (hq : IsUnit Q) :
    Function.Surjective (psi Q d) := by
  obtain ⟨U,rfl⟩ := hq
  intro y
  choose w hw using fun j => ZMod.intCast_surjective (y j)
  refine ⟨w ᵥ* U⁻¹.val,?_⟩
  funext j
  change (((w ᵥ* U⁻¹.val ᵥ* U.val) j : ℤ) : ZMod (d j).natAbs) = _
  rw [vecMul_vecMul,Units.inv_mul,vecMul_one,hw]

variable (A : Mat m n) (P : Mat m m) (Q : Mat n n) (d : Fin n → ℤ)
    (hp : IsUnit P) (hq : IsUnit Q) (tail : ∀ j : Fin n, m ≤ j.val → d j = 0)
    (diag : ∀ i j, (P*A*Q) i j = if i.val = j.val then d j else 0)
include hp hq tail diag

private theorem kernel : LinearMap.ker (psi Q d) = LinearMap.range A.vecMulLinear := by
  ext v
  rw [LinearMap.mem_ker,LinearMap.mem_range,funext_iff]
  simp only [vecMulLinear_apply,image A P Q d hp hq tail diag]
  apply forall_congr'
  intro j
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).trans Int.natAbs_dvd

theorem readOff : Nonempty (((Fin n → ℤ) ⧸ LinearMap.range A.vecMulLinear) ≃ₗ[ℤ]
    ((j : Fin n) → ZMod (d j).natAbs)) := by
  rw [← kernel A P Q d hp hq tail diag]
  exact ⟨LinearMap.quotKerEquivOfSurjective _ (surj Q d hq)⟩


/-- All nonzero entries of an arbitrary rectangular diagonal, in their original positions.
A zero entry gives a free coordinate, since ZMod 0 is ℤ. -/
theorem coordinates :
    (∃ b : Basis (Fin n) ℤ (Vec n), (∀ i, b i = Q⁻¹.row i) ∧
      ∃ c : Basis {j // d j ≠ 0} ℤ (LinearMap.range A.vecMulLinear),
        ∀ i, (c i).val = d i.val • b i.val) ∧
    (∀ v j, psi Q d v j = ((v ᵥ* Q) j : ZMod (d j).natAbs)) ∧
    Function.Surjective (psi Q d) ∧
    LinearMap.ker (psi Q d) = LinearMap.range A.vecMulLinear ∧
    Nonempty ((Vec n ⧸ LinearMap.range A.vecMulLinear) ≃ₗ[ℤ]
      ((j : Fin n) → ZMod (d j).natAbs)) := by
  refine ⟨?_,fun _ _ => rfl,surj Q d hq,kernel A P Q d hp hq tail diag,
    readOff A P Q d hp hq tail diag⟩
  have hq' := (Matrix.isUnit_iff_isUnit_det Q).mp hq
  let e : Vec n ≃ₗ[ℤ] Vec n := LinearEquiv.ofLinear Q⁻¹.vecMulLinear Q.vecMulLinear
    (by ext v; simp [vecMul_vecMul,Q.mul_nonsing_inv hq'])
    (by ext v; simp [vecMul_vecMul,Q.nonsing_inv_mul hq'])
  let b := (Pi.basisFun ℤ (Fin n)).map e
  have hb (i : Fin n) : b i = Q⁻¹.row i := by
    rw [Basis.map_apply,Pi.basisFun_apply]
    exact (single_vecMul Q⁻¹ i 1).trans (one_smul _ _)
  refine ⟨b,hb,?_⟩
  let f := fun j : {j // d j ≠ 0} => d j.val • b j.val
  have ind : LinearIndependent ℤ f := by
    exact (b.linearIndependent.comp Subtype.val Subtype.val_injective).smul_of_isRightRegular
      (w := fun j : {j // d j ≠ 0} => d j.val) fun j _ _ h => mul_right_cancel₀ j.property h
  have span : Submodule.span ℤ (Set.range f) = LinearMap.range A.vecMulLinear := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [LinearMap.mem_range]
      simp only [vecMulLinear_apply,image A P Q d hp hq tail diag]
      intro j
      have id : b i.val ᵥ* Q = Pi.single i.val 1 := by
        change e.symm (e ((Pi.basisFun ℤ (Fin n)) i.val)) = _
        rw [e.symm_apply_apply,Pi.basisFun_apply]
      simp only [f,smul_vecMul,id,Pi.smul_apply,Pi.single_apply]
      split
      · rename_i he
        subst j
        simp
      · simp
    · intro v hv
      obtain ⟨x,hx⟩ := LinearMap.mem_range.mp hv
      have div := (image A P Q d hp hq tail diag v).mp ⟨x,hx⟩
      have repr : v = ∑ j, (v ᵥ* Q) j • b j := by
        simp_rw [hb]
        exact ((vecMul_eq_sum (v ᵥ* Q) Q⁻¹).symm.trans (by
          rw [vecMul_vecMul,Q.mul_nonsing_inv hq',vecMul_one])).symm
      rw [repr]
      apply Submodule.sum_mem
      intro j _
      obtain ⟨a,ha⟩ := div j
      rw [ha,mul_comm,mul_smul]
      by_cases hj : d j = 0
      · simp [hj]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
  refine ⟨(Basis.span ind).map (LinearEquiv.ofEq _ _ span),?_⟩
  intro j
  rw [Basis.map_apply,Basis.span_apply]
  rfl

#check Int.natAbs_prod
#check Int.isUnit_iff_natAbs_eq
#check Int.isUnit_iff_natAbs_eq_one
#check Finset.prod_ne_zero_iff
#check ZMod.natCard_zmod
#check Nat.card_zmod
#check Nat.card_pos
#check Nat.card_pos_iff
#check Matrix.rank_le_card_width

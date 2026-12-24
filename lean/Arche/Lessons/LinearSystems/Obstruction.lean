import Mathlib
import Arche.Lessons.LinearSystems.Rank

open Matrix Module Submodule Arche.Lessons.LinearSystems.Rank Arche.Lessons.LinearSystems.Reduction Arche.Pivots
open scoped Classical
noncomputable section
namespace Arche.Lessons.LinearSystems.Obstruction
variable {K : Type*} [Field K] {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)

lemma necessary (sol : ∃ v, A *ᵥ v = b) (y : Fin m → K) (hy : y ᵥ* A = 0) :
    y ⬝ᵥ b = 0 := by
  obtain ⟨v,rfl⟩ := sol
  rw [dotProduct_mulVec,hy,zero_dotProduct]

lemma normalize (y : Fin m → K) (hy : y ᵥ* A = 0) (hne : y ⬝ᵥ b ≠ 0) :
    ∃ z, z ᵥ* A = 0 ∧ z ⬝ᵥ b = 1 := by
  refine ⟨(y ⬝ᵥ b)⁻¹ • y, ?_, ?_⟩
  · rw [smul_vecMul,hy,smul_zero]
  · rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ hne]

/-- lin.systems.obstruction.proof-by-elimination, including the fixed tests. -/
theorem elimination :
    ((∃ v, A *ᵥ v = b) ↔ ∀ y, y ᵥ* A = 0 → y ⬝ᵥ b = 0) ∧
    ∃ P : (Matrix (Fin m) (Fin m) K)ˣ, Reduced (P.val * A) ∧
      ((rows (P.val * A))ᶜ).card = m - r A ∧
      (∀ i ∉ rows (P.val * A), P.val i ᵥ* A = 0) ∧
      ∀ c, (∃ v, A *ᵥ v = c) ↔ ∀ i ∉ rows (P.val * A), P.val i ⬝ᵥ c = 0 := by
  have one := necessary A
  obtain ⟨P,h⟩ := eliminate A
  have two (i) (hi : i ∉ rows (P.val * A)) : P.val i ᵥ* A = 0 :=
    funext (zeroRow _ _ hi)
  have three (c : Fin m → K) (hc : ∀ i ∉ rows (P.val * A), P.val i ⬝ᵥ c = 0) :
      ∃ v, A *ᵥ v = c := by
    obtain ⟨v,hv⟩ := (readOff _ h (P.val *ᵥ c)).1.mpr hc
    exact ⟨v,(same A P v c).mpr hv⟩
  refine ⟨⟨one b,fun test => three b fun i hi => test _ (two i hi)⟩,
    P,h,?_,two,fun c => ⟨fun sol i hi => one c sol _ (two i hi),three c⟩⟩
  rw [Finset.card_compl,Fintype.card_fin,(rankSteps A P h).1]

lemma separate (U : Submodule K (Fin m → K)) (out : b ∉ U) :
    ∃ f : (Fin m → K) →ₗ[K] K, U ≤ LinearMap.ker f ∧ f b = 1 := by
  obtain ⟨s,sub,sp,li⟩ := exists_linearIndependent K (U : Set (Fin m → K))
  rw [Submodule.span_eq] at sp
  have independent : LinearIndepOn K id s := li
  have larger : LinearIndepOn K id (insert b s) :=
    independent.insert (by simpa [sp] using out)
  let B := Basis.extend larger
  have inc := larger.subset_extend (Set.subset_univ _)
  let j : ↥(larger.extend (Set.subset_univ _)) := ⟨b,inc (Set.mem_insert _ _)⟩
  have bj : B j = b := Basis.extend_apply_self _ _
  refine ⟨B.coord j,?_,(congrArg (B.coord j) bj.symm).trans (by simp [Basis.coord_apply])⟩
  rw [← sp,Submodule.span_le]
  intro x hx
  let i : ↥(larger.extend (Set.subset_univ _)) := ⟨x,inc (Set.mem_insert_of_mem _ hx)⟩
  have ij : i ≠ j := by
    intro e
    have eq : x = b := congrArg Subtype.val e
    exact out (eq ▸ sub hx)
  have bi : B i = x := Basis.extend_apply_self _ _
  change B.coord j x = 0
  rw [← bi]
  simp [Basis.coord_apply,Ne.symm ij]

/-- lin.systems.obstruction.proof-by-a-functional -/
theorem functional :
    ((∃ v, A *ᵥ v = b) ↔ ∀ y, y ᵥ* A = 0 → y ⬝ᵥ b = 0) ∧
    ((¬ ∃ v, A *ᵥ v = b) → ∃ y, y ᵥ* A = 0 ∧ y ⬝ᵥ b = 1) := by
  have one := necessary A b
  have cert (out : ¬ ∃ v, A *ᵥ v = b) : ∃ y, y ᵥ* A = 0 ∧ y ⬝ᵥ b = 1 := by
    obtain ⟨f,van,unit⟩ := separate b (LinearMap.range A.mulVecLin) out
    let y := fun i => f (Pi.single i 1)
    have rep (w : Fin m → K) : y ⬝ᵥ w = f w := by
      have expand : ∑ i, w i • (Pi.single i 1 : Fin m → K) = w := by
        ext j
        simp [Finset.sum_apply,Pi.single_apply]
      conv => rhs; rw [← expand,map_sum]
      simp [dotProduct,y,mul_comm]
    have zero (v : Fin n → K) : (y ᵥ* A) ⬝ᵥ v = 0 := by
      rw [← dotProduct_mulVec,rep]
      exact van (show A *ᵥ v ∈ LinearMap.range A.mulVecLin from ⟨v,rfl⟩)
    refine ⟨y,?_,(rep b).trans unit⟩
    funext i
    simpa [dotProduct,Pi.single_apply] using zero (Pi.single i 1)
  refine ⟨⟨one,?_⟩,cert⟩
  intro test
  by_contra out
  obtain ⟨y,hy,hb⟩ := cert out
  exact one_ne_zero (hb.symm.trans (test y hy))

end Arche.Lessons.LinearSystems.Obstruction

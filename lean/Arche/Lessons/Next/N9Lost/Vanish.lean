import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Tactic

/-!
# When is a sum of tensors zero?

Certificate for `mod.lost.vanish.proof`.  The route is that of the prose: go up to a free module,
use that the kernel after tensoring comes from the relations, and compare coefficients.  The
criterion for vanishing tensors in Mathlib is not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Lost.Vanish

open TensorProduct

variable {R B M : Type*} [CommRing R] [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M]

/-- Step 1: the condition is enough. -/
theorem enough {n p q : ℕ} (b : Fin n → B) (m : Fin n → M) (b' : Fin p → B) (z : Fin q → M)
    (c : Fin (n + p) → Fin q → R)
    (hm : ∀ i, Fin.append m (fun _ => 0) i = ∑ j, c i j • z j)
    (hb : ∀ j, ∑ i, c i j • Fin.append b b' i = 0) :
    ∑ i, b i ⊗ₜ[R] m i = 0 := by
  calc ∑ i, b i ⊗ₜ[R] m i
      = ∑ i : Fin (n + p), Fin.append b b' i ⊗ₜ[R] Fin.append m (fun _ => 0) i := by
        simp [Fin.sum_univ_add]
    _ = ∑ i, Fin.append b b' i ⊗ₜ[R] ∑ j, c i j • z j := by simp_rw [hm]
    _ = ∑ j, (∑ i, c i j • Fin.append b b' i) ⊗ₜ[R] z j := by
        simp_rw [tmul_sum, sum_tmul, tmul_smul, smul_tmul']
        exact Finset.sum_comm
    _ = 0 := by simp [hb]

/-- The map `π` from the free module with a basis element for each index `i ≤ n` and one more for
each element of `B`. -/
noncomputable def cover {n : ℕ} (b : Fin n → B) : ((Fin n ⊕ B) →₀ R) →ₗ[R] B :=
  Finsupp.linearCombination R (Sum.elim b id)

theorem cover_surjective {n : ℕ} (b : Fin n → B) : Function.Surjective (cover (R := R) b) :=
  fun x => ⟨Finsupp.single (Sum.inr x) 1, by simp [cover]⟩

/-- Step 2: over the free module the sum comes from the relations `L = ker π`. -/
theorem from_relations {n : ℕ} (b : Fin n → B) (m : Fin n → M)
    (h : ∑ i, b i ⊗ₜ[R] m i = 0) :
    ∃ (q : ℕ) (l : Fin q → (Fin n ⊕ B) →₀ R) (z : Fin q → M), (∀ j, cover b (l j) = 0) ∧
      ∑ i, Finsupp.single (Sum.inl i) (1 : R) ⊗ₜ[R] m i = ∑ j, l j ⊗ₜ[R] z j := by
  have hex : Function.Exact ((LinearMap.ker (cover (R := R) b)).subtype.rTensor M)
      ((cover (R := R) b).rTensor M) :=
    rTensor_exact M (LinearMap.exact_subtype_ker_map _) (cover_surjective b)
  have h0 : (cover (R := R) b).rTensor M
      (∑ i, Finsupp.single (Sum.inl i) (1 : R) ⊗ₜ[R] m i) = 0 := by
    simpa [cover] using h
  obtain ⟨u, hu⟩ := (hex _).mp h0
  obtain ⟨q, l, z, rfl⟩ := exists_sum_tmul_eq u
  exact ⟨q, fun j => l j, z, fun j => (l j).2, by simpa using hu.symm⟩

omit [AddCommGroup B] [Module R B] in
/-- Step 3, the coefficients: an element of `F ⊗ M` is `∑ ε ⊗ m_ε` in only one way. -/
theorem coefficients {n q : ℕ} (m : Fin n → M) (l : Fin q → (Fin n ⊕ B) →₀ R) (z : Fin q → M)
    (h : ∑ i, Finsupp.single (Sum.inl i) (1 : R) ⊗ₜ[R] m i = ∑ j, l j ⊗ₜ[R] z j)
    (e : Fin n ⊕ B) : Sum.elim m (fun _ => 0) e = ∑ j, l j e • z j := by
  classical
  have := congrArg (fun t => finsuppScalarLeft R M (Fin n ⊕ B) t e) h
  simp only [map_sum, sum_apply, finsuppScalarLeft_apply_tmul_apply] at this
  rw [← this]
  cases e <;> simp [Finsupp.single_apply, ite_smul]

/-- `mod.lost.vanish.proof`: a sum `b₁ ⊗ m₁ + … + bₙ ⊗ mₙ` is zero if and only if, with further
elements of `B` whose right factor is `0`, the right factors are combinations of common elements
`z_j` so that the left factors cancel. -/
theorem vanish {n : ℕ} (b : Fin n → B) (m : Fin n → M) :
    ∑ i, b i ⊗ₜ[R] m i = 0 ↔
      ∃ (p q : ℕ) (b' : Fin p → B) (z : Fin q → M) (c : Fin (n + p) → Fin q → R),
        (∀ i, Fin.append m (fun _ => 0) i = ∑ j, c i j • z j) ∧
        ∀ j, ∑ i, c i j • Fin.append b b' i = 0 := by
  classical
  refine ⟨fun h => ?_, fun ⟨p, q, b', z, c, hm, hb⟩ => enough b m b' z c hm hb⟩
  obtain ⟨q, l, z, hl, hz⟩ := from_relations b m h
  have hco := coefficients m l z hz
  -- the finitely many further basis elements that occur in some `l j`
  let T : Finset B := Finset.univ.biUnion fun j => (l j).support.toRight
  let t : Fin T.card → B := fun k => (T.equivFin.symm k : B)
  refine ⟨T.card, q, t, z,
    fun i j => l j (Fin.append (fun i => Sum.inl i) (fun k => Sum.inr (t k)) i), ?_, fun j => ?_⟩
  · intro i
    rw [← hco]
    induction i using Fin.addCases <;> simp
  · have hsup : (l j).support ⊆ Finset.univ.disjSum T := by
      intro e he
      cases e with
      | inl i => simp
      | inr x =>
        simp only [Finset.inr_mem_disjSum, T, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨j, by simpa using he⟩
    have h1 := hl j
    rw [cover, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hsup _ (by simp), Finset.sum_disjSum] at h1
    rw [Fin.sum_univ_add, ← h1]
    simp only [Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr, id]
    congr 1
    rw [← Finset.sum_coe_sort T]
    exact Equiv.sum_comp T.equivFin.symm fun x : T => l j (Sum.inr (x : B)) • (x : B)

end Arche.Lessons.Next.N9Lost.Vanish

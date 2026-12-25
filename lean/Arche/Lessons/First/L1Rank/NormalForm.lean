import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# The normal form of a linear map with two free bases

The rank of a linear map is `finrank K (range T)`, the dimension of its image.
-/

namespace Arche.Lessons.First.L1Rank.NormalForm

open LinearMap Module

variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]

/-- A finite independent family can be completed to a basis; the indices of the new vectors are
numbered. This is the completion that the prose takes from `lin.bases.finite-selection`. -/
lemma complete [FiniteDimensional K Y] {r l : ℕ} (hm : finrank K Y = r + l) {u : Fin r → Y}
    (hu : LinearIndependent K u) :
    ∃ c : Basis (Fin r ⊕ Fin l) K Y, ∀ i, c (.inl i) = u i := by
  classical
  let B := Basis.sumExtend hu
  have : Finite (Fin r ⊕ Basis.sumExtendIndex hu) := Module.Finite.finite_basis B
  have : Finite (Basis.sumExtendIndex hu) := Finite.sum_right (Fin r)
  let _ := Fintype.ofFinite (Basis.sumExtendIndex hu)
  have card : Fintype.card (Basis.sumExtendIndex hu) = l := by
    have h := finrank_eq_card_basis B
    rw [Fintype.card_sum, Fintype.card_fin, hm] at h
    omega
  let e := Fintype.equivFinOfCardEq card
  refine ⟨B.reindex ((Equiv.refl _).sumCongr e), fun i => ?_⟩
  rw [Basis.reindex_apply]
  simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_symm,
    Equiv.refl_apply, B, Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
  rfl

/-- Step 1, with the indices `1, …, r` and the later ones kept apart. -/
lemma two_bases [FiniteDimensional K V] [FiniteDimensional K Y] (T : V →ₗ[K] Y) {r k l : ℕ}
    (hr : finrank K (range T) = r) (hn : finrank K V = r + k) (hm : finrank K Y = r + l) :
    ∃ (b : Basis (Fin r ⊕ Fin k) K V) (c : Basis (Fin r ⊕ Fin l) K Y),
      (∀ i, T (b (.inl i)) = c (.inl i)) ∧ ∀ i, T (b (.inr i)) = 0 := by
  -- A basis of the image, completed to a basis of `Y`.
  let w := finBasisOfFinrankEq K (range T) hr
  have hw : LinearIndependent K fun i => (w i : Y) :=
    w.linearIndependent.map' (range T).subtype (Submodule.ker_subtype _)
  obtain ⟨c, hc⟩ := complete hm hw
  -- Originals, and a basis of the kernel, which has `n - r` vectors.
  choose u hu using fun i => mem_range.mp (w i).2
  have dim : finrank K (ker T) = k := by
    have := T.finrank_range_add_finrank_ker
    omega
  let z := finBasisOfFinrankEq K (ker T) dim
  let f : Fin r ⊕ Fin k → V := Sum.elim u fun i => (z i : V)
  -- Applying `T` to a relation kills the first coefficients, and then the others vanish too.
  have ind : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fintype.sum_sum_type] at ha
    simp only [f, Sum.elim_inl, Sum.elim_inr] at ha
    have first : ∀ i, a (.inl i) = 0 := by
      apply Fintype.linearIndependent_iff.mp hw fun i => a (.inl i)
      have := congrArg T ha
      simpa only [map_add, map_sum, map_smul, hu, mem_ker.mp (z _).2, smul_zero,
        Finset.sum_const_zero, add_zero, map_zero] using this
    have hz : LinearIndependent K fun i => (z i : V) :=
      z.linearIndependent.map' (ker T).subtype (Submodule.ker_subtype _)
    have second : ∀ i, a (.inr i) = 0 := by
      apply Fintype.linearIndependent_iff.mp hz fun i => a (.inr i)
      simpa only [first, zero_smul, Finset.sum_const_zero, zero_add] using ha
    rintro (i | i)
    · exact first i
    · exact second i
  -- `n` independent vectors form a basis.
  let b := basisOfLinearIndependentOfCardEqFinrank' f ind (by simp [hn])
  have hb : ⇑b = f := coe_basisOfLinearIndependentOfCardEqFinrank' f ind _
  refine ⟨b, c, fun i => ?_, fun i => ?_⟩
  · rw [hb, hc]; exact hu i
  · rw [hb]; exact mem_ker.mp (z i).2

/-- Step 2, the first direction: `Q` sends the image of `T` onto the image of `Q T P`. -/
lemma rank_equiv (T : V →ₗ[K] Y) (P : V ≃ₗ[K] V) (Q : Y ≃ₗ[K] Y) :
    finrank K (range (Q.toLinearMap ∘ₗ T ∘ₗ P.toLinearMap)) = finrank K (range T) := by
  have im : range (Q.toLinearMap ∘ₗ T ∘ₗ P.toLinearMap) = (range T).map Q.toLinearMap := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨T (P v), ⟨P v, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨P.symm v, by simp⟩
  rw [im]
  exact LinearEquiv.finrank_map_eq Q _

/-- Step 3: coordinates in `c` send the image of `T` onto the image of the matrix. -/
lemma rank_matrix {n m : ℕ} (b : Basis (Fin n) K V) (c : Basis (Fin m) K Y) (T : V →ₗ[K] Y) :
    finrank K (range T) = (toMatrix b c T).rank := by
  have im : (range T).map c.equivFun.toLinearMap = range (toMatrix b c T).mulVecLin := by
    ext y
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨b.repr v, by
        rw [Matrix.mulVecLin_apply, toMatrix_mulVec_repr]; rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨T (b.equivFun.symm x), ⟨_, rfl⟩, ?_⟩
      have h := toMatrix_mulVec_repr b c T (b.equivFun.symm x)
      have hx : ⇑(b.repr (b.equivFun.symm x)) = x := b.equivFun.apply_symm_apply x
      rw [hx] at h
      rw [Matrix.mulVecLin_apply, h]; rfl
  rw [← Matrix.finrank_range_mulVecLin, ← im]
  exact (LinearEquiv.finrank_map_eq c.equivFun _).symm

/-- Certifies `lin.factor.normal-form.proof`: parts (a), (b) and (c). The indices run through
`0, …, n - 1` and `0, …, m - 1`, so `i ≤ r` in the prose is `i < r` here. -/
theorem normal_form [FiniteDimensional K V] [FiniteDimensional K Y] {n m : ℕ}
    (hn : finrank K V = n) (hm : finrank K Y = m) :
    (∀ (T : V →ₗ[K] Y) (r : ℕ), finrank K (range T) = r →
      r ≤ n ∧ r ≤ m ∧ ∃ (b : Basis (Fin n) K V) (c : Basis (Fin m) K Y),
        (∀ (i : Fin n) (j : Fin m), (i : ℕ) = j → (i : ℕ) < r → T (b i) = c j) ∧
        (∀ i : Fin n, r ≤ i → T (b i) = 0) ∧
        toMatrix b c T =
          Matrix.of fun (j : Fin m) (i : Fin n) => if (j : ℕ) = i ∧ (i : ℕ) < r then 1 else 0) ∧
    (∀ S T : V →ₗ[K] Y,
      (∃ (P : V ≃ₗ[K] V) (Q : Y ≃ₗ[K] Y), S = Q.toLinearMap ∘ₗ T ∘ₗ P.toLinearMap) ↔
        finrank K (range S) = finrank K (range T)) ∧
    (∀ (b : Basis (Fin n) K V) (c : Basis (Fin m) K Y) (T : V →ₗ[K] Y),
      finrank K (range T) = (toMatrix b c T).rank) := by
  have sizes : ∀ T : V →ₗ[K] Y, ∃ k l, n = finrank K (range T) + k ∧
      m = finrank K (range T) + l := by
    intro T
    have h₁ := T.finrank_range_add_finrank_ker
    have h₂ := (range T).finrank_le
    exact ⟨n - finrank K (range T), m - finrank K (range T), by omega, by omega⟩
  refine ⟨?_, ?_, rank_matrix⟩
  · -- (a)
    rintro T r hr
    obtain ⟨k, l, ek, el⟩ := sizes T
    rw [hr] at ek el
    subst ek el
    obtain ⟨b, c, h₁, h₂⟩ := two_bases T hr hn hm
    have first : ∀ (i : Fin (r + k)) (j : Fin (r + l)), (i : ℕ) = j → (i : ℕ) < r →
        T (b.reindex finSumFinEquiv i) = c.reindex finSumFinEquiv j := by
      intro i j hij hi
      have ei : i = Fin.castAdd k ⟨i, hi⟩ := rfl
      have ej : j = Fin.castAdd l ⟨i, hi⟩ := Fin.ext hij.symm
      rw [ei, ej]
      simp only [Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd]
      exact h₁ _
    have second : ∀ i : Fin (r + k), r ≤ i → T (b.reindex finSumFinEquiv i) = 0 := by
      intro i hi
      have ei : i = Fin.natAdd r ⟨i - r, by omega⟩ := Fin.ext (by simp; omega)
      rw [ei]
      simp only [Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd]
      exact h₂ _
    refine ⟨by omega, by omega, b.reindex finSumFinEquiv, c.reindex finSumFinEquiv,
      first, second, ?_⟩
    ext j i
    rw [toMatrix_apply, Matrix.of_apply]
    by_cases hi : (i : ℕ) < r
    · rw [first i ⟨i, by omega⟩ rfl hi, Basis.repr_self, Finsupp.single_apply]
      simp only [Fin.ext_iff, hi, and_true]
    · rw [second i (by omega)]
      simp [hi]
  · -- (b)
    intro S T
    constructor
    · rintro ⟨P, Q, rfl⟩
      exact rank_equiv T P Q
    · intro h
      obtain ⟨k, l, ek, el⟩ := sizes T
      obtain ⟨b, c, h₁, h₂⟩ := two_bases T rfl (hn.trans ek) (hm.trans el)
      obtain ⟨b', c', h₁', h₂'⟩ := two_bases S h (hn.trans ek) (hm.trans el)
      -- `P` sends `b'` to `b`, and `Q` sends `c` to `c'`.
      refine ⟨b'.equiv b (Equiv.refl _), c.equiv c' (Equiv.refl _), b'.ext ?_⟩
      rintro (i | i)
      · simp [h₁, h₁']
      · simp [h₂, h₂']

end Arche.Lessons.First.L1Rank.NormalForm

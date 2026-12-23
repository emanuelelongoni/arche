import Mathlib

namespace Arche.Lessons.CountingAlgebra.ReedSolomon
open Finset Polynomial
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}

noncomputable def encode (a : Fin n → F) (k : ℕ) :
    degreeLT F k →ₗ[F] (Fin n → F) where
  toFun f i := eval (a i) f.val
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

omit [Fintype F] in
private lemma separation (hkn : k ≤ n) (a : Fin n → F) (ha : Function.Injective a)
    (f g : degreeLT F k) (h : f ≠ g) :
    n-k+1 ≤ hammingDist (encode a k f) (encode a k g) := by
  let p := f.val - g.val
  have hp : p ≠ 0 := sub_ne_zero.mpr (fun e => h (Subtype.ext e))
  have hd : p.natDegree < k := by
    have H := mem_degreeLT.mp ((f-g).property)
    change p.degree < k at H
    rw [degree_eq_natDegree hp] at H
    exact_mod_cast H
  let U := univ.filter fun i => encode a k f i = encode a k g i
  have hsub : U.image a ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset,mem_roots hp, IsRoot.def]
    exact (eval_sub ..).trans (sub_eq_zero.mpr (mem_filter.mp hi).2)
  have hc := card_le_card hsub
  rw [card_image_of_injective _ ha] at hc
  have hu := hc.trans (p.roots.toFinset_card_le.trans p.card_roots')
  have H := card_filter_add_card_filter_not (s := univ)
    (fun i => encode a k f i = encode a k g i)
  rw [card_univ,Fintype.card_fin] at H
  change #U + hammingDist (encode a k f) (encode a k g) = n at H
  omega

/-- comb.algebraic.reed-solomon.proof. A root count gives injectivity and separation,
and a product over the first k−1 positions attains the distance. -/
theorem code (a : Fin n → F) (ha : Function.Injective a) (hk : 1 ≤ k) (hkn : k ≤ n) :
    let E := encode a k
    Module.finrank F (LinearMap.range E) = k ∧
    Nat.card (LinearMap.range E) = Fintype.card F ^ k ∧
    (∀ x ∈ LinearMap.range E, ∀ y ∈ LinearMap.range E, x ≠ y → n-k+1 ≤ hammingDist x y) ∧
    (∃ x ∈ LinearMap.range E, x ≠ 0 ∧ hammingDist x 0 = n-k+1) ∧
    Nat.card (LinearMap.range E) = Fintype.card F ^ (n-(n-k+1)+1) := by
  intro E
  have inj : Function.Injective E := by
    intro f g e
    by_contra h
    have H := separation hkn a ha f g h
    rw [show encode a k f = encode a k g from e,hammingDist_self] at H
    omega
  have dim : Module.finrank F (LinearMap.range E) = k := by
    rw [LinearMap.finrank_range_of_inj inj, (degreeLTEquiv F k).finrank_eq]
    simp
  have size : Nat.card (LinearMap.range E) = Fintype.card F ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := F), dim, Nat.card_eq_fintype_card]
  refine ⟨dim,size,?_,?_,by rwa [show n-(n-k+1)+1 = k by omega]⟩
  · rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩ h
    exact separation hkn a ha f g (fun e => h (congrArg E e))
  let U := univ.filter fun i : Fin n => i.val < k-1
  have hu : #U = k-1 := by
    rw [show U = Iio (⟨k-1, by omega⟩ : Fin n) by ext; simp [U,Fin.lt_def]]
    simp
  let p := ∏ i ∈ U, (X-C (a i))
  have hd : p.natDegree = k-1 := by
    simp [p,natDegree_prod_of_monic (h := fun i _ => monic_X_sub_C (a i)),hu]
  let f : degreeLT F k := ⟨p, mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast
    (show p.natDegree < k by omega)))⟩
  have zeros : univ.filter (fun i => E f i = (0 : Fin n → F) i) = U := by
    ext i
    change i ∈ univ.filter (fun j => eval (a j) p = 0) ↔ _
    simp [p,eval_prod,prod_eq_zero_iff,sub_eq_zero,ha.eq_iff]
  have H := card_filter_add_card_filter_not (s := univ) (fun i => E f i = (0 : Fin n → F) i)
  rw [zeros,hu,card_univ,Fintype.card_fin] at H
  change k-1 + hammingDist (E f) 0 = n at H
  exact ⟨E f,⟨f,rfl⟩,hammingDist_pos.mp (by omega),by omega⟩

end Arche.Lessons.CountingAlgebra.ReedSolomon

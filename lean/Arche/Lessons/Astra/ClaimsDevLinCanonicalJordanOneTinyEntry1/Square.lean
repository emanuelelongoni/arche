import Arche.Lessons.Operator.Chains

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry1.Square
open Module LinearMap Arche.Lessons.Operator.Chains

noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def Block (J : End K V) (z : K) (m : ℕ) : Prop :=
  ∃ v : V, ((J - z • 1)^m) v = 0 ∧ ∃ b : Basis (Fin m) K V,
    ∀ j, b j = ((J - z • 1)^j.val) v

def Two (J : End K V) (z : K) (m n : ℕ) : Prop :=
  ∃ v w : V, ((J - z • 1)^m) v = 0 ∧ ((J - z • 1)^n) w = 0 ∧
    ∃ b : Basis (Fin m ⊕ Fin n) K V,
      (∀ j, b (.inl j) = ((J - z • 1)^j.val) v) ∧
      (∀ j, b (.inr j) = ((J - z • 1)^j.val) w)

private lemma single [FiniteDimensional K V] (J : End K V) (z : K) (m : ℕ)
    (hm : 0 < m) (h : IsNilpotent (J - z • 1))
    (r : ∀ k : ℕ, finrank K (range ((J - z • 1)^k)) = m - k) :
    Block J z m := by
  obtain ⟨I,fi,l,v,p,stop,b,hb⟩ := throughImage _ h
  have hc := (lengths _ l v stop b hb 0).1
  simp only [r] at hc
  have cp : count l (0+1) = Fintype.card I := by
    simp [count, show ∀ i, 1 ≤ l i from p]
  rw [cp] at hc
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card I = 1 by omega)
  let e : Fin (l i) ≃ Idx l := Equiv.ofBijective (fun j => ⟨i,j⟩) (by
    constructor
    · exact fun j k h => by simpa using h
    · rintro ⟨t,j⟩
      obtain rfl := hi t
      exact ⟨j,rfl⟩)
  have eq : l i = m := by
    have hd := r 0
    rw [pow_zero,show range (1 : End K V) = ⊤ from range_id] at hd
    simpa [finrank_eq_card_basis (b.reindex e.symm)] using hd
  rw [← eq]
  exact ⟨v i,stop i,b.reindex e.symm, fun j => by rw [Basis.reindex_apply,Equiv.symm_symm]; exact hb i j⟩

private def split_basis (m : ℕ) : (Fin ((m+1)/2) ⊕ Fin (m/2)) ≃ Fin m := by
  let f : Fin ((m+1)/2) ⊕ Fin (m/2) → Fin m := Sum.elim
    (fun i => ⟨2*i.val,by omega⟩) (fun i => ⟨2*i.val+1,by omega⟩)
  apply Equiv.ofBijective f
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (i|i) (j|j) h <;> simp [f] at h ⊢ <;> omega
  · simp; omega

theorem square (J : End K V) (z : K) (m : ℕ) (hm : 2 ≤ m) (h : Block J z m) :
    (2*z ≠ 0 → Block (J^2) (z^2) m ∧
      ∀ k : ℕ, finrank K (range ((J^2 - z^2 • 1)^k)) = m-k) ∧
    (2*z = 0 → Two (J^2) (z^2) ((m+1)/2) (m/2)) := by
  obtain ⟨v,stop,b,hb⟩ := h
  let : FiniteDimensional K V := Module.Finite.of_basis b
  let N := J - z • 1
  let U := (2*z) • (1 : End K V) + N
  have factor : J^2 - z^2 • 1 = N*U := by
    ext x
    simp [U,N,sq,two_mul,add_smul,smul_smul]
    module
  have vanish (k : ℕ) (hk : m ≤ k) : (N^k) v = 0 := by
    rw [show k = k-m+m by omega,pow_add,mul_apply_eq_comp,show (N^m) v = 0 from stop,map_zero]
  constructor
  · intro hz
    have nil : N^m = 0 := by
      apply b.ext
      intro j
      rw [hb]
      change (N^m) ((N^j.val) v) = 0
      rw [← mul_apply_eq_comp,← pow_add]
      exact vanish _ (by omega)
    have comm := (Commute.one_right N).smul_right (2*z)
    have hu : IsUnit U := by
      apply (show IsNilpotent N from ⟨m,nil⟩).isUnit_add_left_of_commute _ comm
      rw [← Algebra.algebraMap_eq_smul_one]
      exact hz.isUnit.map _
    have hp (k : ℕ) : (J^2 - z^2 • 1)^k = N^k * U^k := by
      rw [factor,(comm.add_right (Commute.refl N)).mul_pow]
    have hr (k : ℕ) : finrank K (range ((J^2 - z^2 • 1)^k)) = m-k := by
      rw [hp]
      change finrank K (range ((N^k).comp (U^k))) = _
      rw [range_comp_of_range_eq_top _ (range_eq_top.mpr ((End.isUnit_iff _).mp (hu.pow k)).2)]
      let e := (Equiv.sigmaEquivProd Unit (Fin m)).trans (Equiv.uniqueProd _ _)
      have ht := tailRank N (fun _ : Unit => m) (fun _ => v) (fun _ => stop)
        (b.reindex e.symm) (fun _ j => by rw [Basis.reindex_apply,Equiv.symm_symm]; exact hb j) k
      simpa using ht
    exact ⟨single _ _ m (by omega) ⟨m,by rw [hp,nil,zero_mul]⟩ hr,hr⟩
  · intro hz
    have reduce : J^2 - z^2 • 1 = N^2 := by rw [factor]; simp [U,hz,sq]
    let e := split_basis m
    refine ⟨v,N v,?_,?_,b.reindex e.symm,?_,?_⟩
    · rw [reduce,← pow_mul]
      exact vanish _ (by omega)
    · rw [reduce,← pow_mul,← mul_apply_eq_comp,← pow_succ]
      exact vanish _ (by omega)
    · intro j
      rw [Basis.reindex_apply,Equiv.symm_symm,hb,reduce,← pow_mul]
      rfl
    · intro j
      rw [Basis.reindex_apply,Equiv.symm_symm,hb,reduce,← pow_mul,← mul_apply_eq_comp,← pow_succ]
      rfl

end
end Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry1.Square

import Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Shared

namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Swaps
open Shared Equiv Arche.Lessons.CertFour.LinIwasawa
open scoped Classical

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma excluded (e : L ≃ Fin 6) (a b : Fin 6) (hab : a ≠ b) :
    swap a b ∉ H e := by
  rintro ⟨g,eq⟩
  let S : Finset (Fin 6) := ({a,b} : Finset (Fin 6))ᶜ
  obtain ⟨f⟩ : Nonempty (Fin 3 ↪ ↥S) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; simp [S,Finset.card_compl,hab])
  let T : Line.Triple F := (f.trans (Function.Embedding.subtype _)).trans e.symm.toEmbedding
  have fix : g • T = T := by
    ext i
    apply e.injective
    change e (g • T i) = e (T i)
    have h : (f i).val ≠ a ∧ (f i).val ≠ b := by simpa [S] using (f i).property
    rw [← at_point,eq,show e (T i) = (f i).val from e.apply_symm_apply _,
      swap_apply_of_ne_of_ne h.1 h.2]
  rw [Line.eq_one_of_smul fix,map_one] at eq
  exact hab ((congrArg (fun p : G => p a) eq).trans (swap_apply_left a b))

lemma moves (e : L ≃ Fin 6) (t : G) (ht : t.IsSwap) (q : X e) : theta e t q ≠ q := by
  obtain ⟨a,b,hab,rfl⟩ := ht
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  intro h
  have hm : g⁻¹ * (swap a b * g) ∈ H e := QuotientGroup.eq.mp h.symm
  rw [← mul_assoc,mul_swap_eq_swap_mul,mul_assoc,inv_mul_cancel,mul_one] at hm
  exact excluded e _ _ ((g⁻¹).injective.ne hab) hm

lemma triple {α : Type} [DecidableEq α] [Fintype α] (n : Nat.card α = 6)
    (p : Perm α) (sq : p^2 = 1) (h : ∀ i, p i ≠ i) :
    p.cycleType = {2,2,2} := by
  have eq := Perm.cycleType_of_pow_prime_eq_one sq
  have sz := p.sum_cycleType
  have full : p.supportFinset = Finset.univ := Finset.eq_univ_of_forall fun i =>
    Perm.mem_supportFinset_iff.mpr (h i)
  rw [eq,Multiset.sum_replicate,smul_eq_mul,full,Finset.card_univ,← Nat.card_eq_fintype_card,n] at sz
  rw [eq,show p.cycleType.card = 3 by omega]
  rfl

noncomputable local instance cosetType (e : L ≃ Fin 6) : Fintype (X e) := Fintype.ofFinite _

theorem certificate :
    Nonempty (L ≃ Fin 6) ∧ ∀ e : L ≃ Fin 6,
    (H e).index = 6 ∧
    (∀ t : G, t.IsSwap → (∀ q, theta e t q ≠ q) ∧ (theta e t).cycleType = {2,2,2}) ∧
    (Function.Bijective (theta e) → ∀ b : X e ≃ Fin 6, ∃ α : MulAut G,
      α.toMonoidHom = b.permCongrHom.toMonoidHom.comp (theta e) ∧
      (∀ t : G, t.IsSwap → (α t).cycleType = {2,2,2}) ∧
      α ∉ MonoidHom.range MulAut.conj) := by
  refine ⟨numbered,fun e => ⟨idx e,fun t ht => ⟨moves e t ht,?_⟩,?_⟩⟩
  · apply triple (idx e) _ _ (moves e t ht)
    obtain ⟨a,b,_,rfl⟩ := ht
    rw [← map_pow,sq,swap_mul_self,map_one]
  intro bij b
  let α := (MulEquiv.ofBijective (theta e) bij).trans b.permCongrHom
  have tr (t : G) (ht : t.IsSwap) : (α t).cycleType = {2,2,2} := by
    apply triple (Nat.card_fin 6)
    · obtain ⟨x,y,_,rfl⟩ := ht
      rw [← map_pow,sq,swap_mul_self,map_one]
    intro i
    obtain ⟨q,rfl⟩ := b.surjective i
    change b (theta e t (b.symm (b q))) ≠ b q
    rw [b.symm_apply_apply]
    exact b.injective.ne (moves e t ht q)
  refine ⟨α,rfl,tr,?_⟩
  rintro ⟨σ,hσ⟩
  have h := tr (swap 0 1) ⟨0,1,by decide,rfl⟩
  rw [← hσ,MulAut.conj_apply,Perm.cycleType_conj] at h
  exact (by decide : (swap (0 : Fin 6) 1).cycleType ≠ {2,2,2}) h

end Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Swaps

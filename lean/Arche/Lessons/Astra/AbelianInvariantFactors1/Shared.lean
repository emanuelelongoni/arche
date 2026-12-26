import Arche.Lessons.Astra.AbelianInvariantFactors1.Peel
import Arche.Lessons.Astra.AbelianInvariantFactors1.Exponent
namespace Arche.Lessons.Astra.AbelianInvariantFactors1.Shared
open Arche.Lessons.CertFour.AbFinite.InvariantFactors Monoid
noncomputable section

variable {G : Type*} [CommGroup G] {r : ℕ} (d : Fin r → ℕ)

lemma total (e : G ≃* ∀ i, C (d i)) : Nat.card G = ∏ i, d i := by
  rw [Nat.card_congr e.toEquiv,Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => Nat.card_zmod _

lemma inside (e : G ≃* ∀ i, C (d i)) :
    ∃ B : Fin r → Subgroup G, (∀ i, IsCyclic (B i) ∧ Nat.card (B i) = d i) ∧
      Function.Bijective (fun b : ∀ i, B i => ∏ i, (b i : G)) := by
  let f (i : Fin r) : C (d i) →* G :=
    e.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun j => C (d j)) i)
  have inj (i : Fin r) : Function.Injective (f i) := by
    intro x y he
    have eq : Pi.mulSingle (M := fun j => C (d j)) i x = Pi.mulSingle i y := e.symm.injective he
    simpa using congrFun eq i
  let D (i : Fin r) : C (d i) ≃* (f i).range := MonoidHom.ofInjective (inj i)
  refine ⟨fun i => (f i).range,fun i => ⟨isCyclic_of_surjective (D i) (D i).surjective,
    (Nat.card_congr (D i).symm.toEquiv).trans (Nat.card_zmod _)⟩,?_⟩
  let t := Equiv.piCongrRight (fun i => (D i).symm.toEquiv)
  have eq : (fun b : ∀ i, (f i).range => ∏ i, (b i : G)) = t.trans e.symm.toEquiv := by
    funext b
    change _ = e.symm (t b)
    have h : (∏ i, Pi.mulSingle i (t b i)) = t b := Finset.univ_prod_mulSingle _
    rw [← h,map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (MonoidHom.apply_ofInjective_symm (inj i) (b i)).symm
  rw [eq]
  exact Equiv.bijective _

lemma last (dd : ∀ i j, i ≤ j → d i ∣ d j) (e : G ≃* ∀ i, C (d i))
    (i : Fin r) (hi : ∀ j, j ≤ i) : exponent G = d i := by
  rw [exponent_eq_of_mulEquiv e]
  apply Nat.dvd_antisymm
  · apply exponent_dvd_iff_forall_pow_eq_one.mpr
    intro x
    funext j
    change x j ^ d i = 1
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact (orderOf_dvd_natCard (x j)).trans ((show Nat.card (C (d j)) = d j from
      Nat.card_zmod _).symm ▸ dd j i (hi j))
  · have eq : exponent (C (d i)) = d i := IsCyclic.exponent_eq_card.trans (Nat.card_zmod _)
    rw [← eq]
    apply exponent_dvd_of_monoidHom (MonoidHom.mulSingle (fun j => C (d j)) i)
    intro x y h
    simpa using congrFun h i

theorem consequences (hd : ∀ i, 1 < d i) (dd : ∀ i j, i ≤ j → d i ∣ d j)
    (e : G ≃* ∀ i, C (d i)) :
    (∃ B : Fin r → Subgroup G, (∀ i, IsCyclic (B i) ∧ Nat.card (B i) = d i) ∧
      Function.Bijective (fun b : ∀ i, B i => ∏ i, (b i : G))) ∧
    Nat.card G = ∏ i, d i ∧ (Nat.card G = 1 ↔ r = 0) ∧
    (∀ i, (∀ j, j ≤ i) → exponent G = d i) := by
  refine ⟨inside d e,total d e,?_,last d dd e⟩
  rw [total d e]
  constructor
  · intro h
    by_contra hr
    let i : Fin r := ⟨0,Nat.pos_of_ne_zero hr⟩
    have a := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    rw [h] at a
    exact (hd i).ne (Nat.eq_one_of_dvd_one a).symm
  · rintro rfl
    simp

theorem splitCertificate : (type_of% (@Exponent.exists_chain)) ∧ (type_of% (@Peel.unique)) ∧
    (type_of% (@consequences)) := ⟨@Exponent.exists_chain,@Peel.unique,@consequences⟩
end
end Arche.Lessons.Astra.AbelianInvariantFactors1.Shared

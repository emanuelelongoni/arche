import Arche.Lessons.Astra.AbelianPGroups1.External
import Arche.Lessons.Astra.AbelianPGroups1.Combine
import Arche.Lessons.CertFour.AbFinite.MaximalOrderSplits

namespace Arche.Lessons.Astra.AbelianPGroups1.Induction

open Subgroup Arche.Lessons.CertFour.AbFinite Shared

variable {A : Type*} [CommGroup A] {m : ℕ}

def Internal (u : Fin m → A) : Prop :=
  Function.Bijective (fun x : (∀ i, zpowers (u i)) => ∏ i, (x i : A))

def join (a : A) {X : Subgroup A} (v : Fin m → X) : Fin (m+1) → A :=
  Fin.cons a fun i => (v i : A)

lemma multiply (a : A) {X : Subgroup A} (v : Fin m → X)
    (h : InternalProduct (zpowers a) X) (hv : Internal v) :
    Internal (join a v) := by
  let u := join a v
  let tail (i : Fin m) : zpowers (v i) ≃ zpowers (u i.succ) := by
    have eq : u i.succ = (v i : A) := Fin.cons_succ ..
    refine Equiv.ofBijective (fun x => ⟨(x.val : A),?_⟩) ?_
    · rw [eq]
      obtain ⟨k,hk⟩ := mem_zpowers_iff.mp x.property
      exact mem_zpowers_iff.mpr ⟨k,by rw [← hk];rfl⟩
    · constructor
      · intro x y e
        exact Subtype.ext (Subtype.ext (congrArg (fun z : zpowers (u i.succ) => (z : A)) e))
      · rintro ⟨x,hx⟩
        rw [eq] at hx
        obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hx
        exact ⟨⟨v i ^ k,zpow_mem (mem_zpowers _) _⟩,rfl⟩
  have coe (i : Fin m) (x : zpowers (v i)) : (tail i x : A) = x.val := by
    rfl
  let e : zpowers a × (∀ i, zpowers (v i)) ≃ (∀ i, zpowers (u i)) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight tail)).trans (Fin.consEquiv (fun i => ↥(zpowers (u i))))
  have eq : (fun x : (∀ i, zpowers (u i)) => ∏ i, (x i : A)) ∘ e =
      (fun x : zpowers a × X => (x.1 : A) * (x.2 : A)) ∘
      Prod.map id (fun y : (∀ i, zpowers (v i)) => ∏ i, (y i : X)) := by
    funext x
    rw [Function.comp_apply,Fin.prod_univ_succ]
    have he (i : Fin m) : e x i.succ = tail i (x.2 i) :=
      Fin.cons_succ (α := fun i => ↥(zpowers (u i))) x.1 (fun i => tail i (x.2 i)) i
    simp only [he,coe,Function.comp_apply,Prod.map_fst,Prod.map_snd,id_eq]
    exact congrArg (fun y => (x.1 : A) * y) (map_prod X.subtype (fun i => (x.2 i : X)) Finset.univ).symm
  unfold Internal
  change Function.Bijective (fun x : (∀ i, zpowers (u i)) => ∏ i, (x i : A))
  rw [← Function.Bijective.of_comp_iff _ e.bijective,eq]
  exact h.bijective.comp (Function.bijective_id.prodMap hv)

theorem sorted (A : Type*) [CommGroup A] [Finite A] (p : ℕ) (hp : p.Prime) (hA : IsPGroup p A)
    (a : A) (large : ∀ x : A, orderOf x ≤ orderOf a) :
    ∃ (m : ℕ) (u : Fin m → A), Internal u ∧ Antitone (orderOf ∘ u) ∧
      (∀ i, 1 < orderOf (u i)) ∧ (m = 0 ↔ Subsingleton A) ∧
      ∀ h : 0 < m, u ⟨0,h⟩ = a := by
  induction h : Nat.card A using Nat.strong_induction_on generalizing A with
  | _ N ih =>
    rcases subsingleton_or_nontrivial A with hs|ht
    · exact ⟨0,Fin.elim0,⟨fun _ _ _ => Subsingleton.elim _ _,
        fun x => ⟨1,Subsingleton.elim _ _⟩⟩,fun i => i.elim0,fun i => i.elim0,
        iff_of_true rfl hs,fun h => by omega⟩
    have big : 1 < orderOf a := by
      obtain ⟨x,hx⟩ := exists_ne (1 : A)
      have := large x
      have := orderOf_pos x
      have := mt orderOf_eq_one_iff.mp hx
      omega
    obtain ⟨X,hX⟩ := MaximalOrderSplits.by_largest_subgroup A p hp hA a large
    have small : Nat.card X < N := by
      rw [← h,← hX.card,Nat.card_zpowers]
      exact lt_mul_of_one_lt_left Nat.card_pos big
    obtain ⟨b,hb⟩ := Finite.exists_max (orderOf : X → ℕ)
    obtain ⟨m,v,hv,ho,gt,_⟩ := ih _ small X (hA.to_subgroup X) b hb rfl
    refine ⟨m+1,join a v,multiply a v hX hv,?_,?_,?_,fun _ => rfl⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero => exact large _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim ((not_le.mpr i.succ_pos) hij)
        | succ j =>
          simp only [Function.comp_apply,join,Fin.cons_succ,Subgroup.orderOf_coe]
          exact ho (Fin.succ_le_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero => exact big
      | succ i => simpa only [join,Fin.cons_succ,Subgroup.orderOf_coe] using gt i
    · exact iff_of_false (Nat.succ_ne_zero _) (not_subsingleton A)

universe u

theorem certificate :
    (∀ (A : Type u) [CommGroup A] [Finite A] (p : ℕ), p.Prime → IsPGroup p A →
      ∀ a : A, (∀ x : A, orderOf x ≤ orderOf a) →
        ∃ (m : ℕ) (v : Fin m → A) (e : Fin m → ℕ),
          Internal v ∧ Antitone (orderOf ∘ v) ∧ (∀ i, 1 < orderOf (v i)) ∧
          (m = 0 ↔ Subsingleton A) ∧ (∀ h : 0 < m, v ⟨0,h⟩ = a) ∧
          Antitone e ∧ (∀ i, 0 < e i ∧ orderOf (v i) = p ^ e i) ∧
          Nonempty (A ≃* (∀ i, Multiplicative (ZMod (p ^ e i)))) ∧
          p ^ (∑ i, e i) = Nat.card A) ∧
    (∀ (A : Type u) [CommGroup A] [Finite A],
      ∃ (ι : Type) (_ : Fintype ι) (v : ι → A), (∀ i, IsPrimePow (orderOf (v i))) ∧
        Function.Bijective (fun x : (∀ i, zpowers (v i)) => ∏ i, (x i : A))) := by
  constructor
  · intro A _ _ p hp hA a large
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨m,v,hv,ho,hgt,h0,h1⟩ := sorted A p hp hA a large
    choose e he using fun i => IsPGroup.iff_orderOf.mp hA (v i)
    refine ⟨m,v,e,hv,ho,hgt,h0,h1,?_,fun i => ⟨?_,he i⟩,External.external hv e he⟩
    · intro i j hij
      rw [← Nat.pow_le_pow_iff_right hp.one_lt,← he,← he]
      exact ho hij
    · by_contra! h
      have hi := hgt i
      rw [he,Nat.eq_zero_of_le_zero h,pow_zero] at hi
      exact lt_irrefl _ hi
  · apply Combine.combine
    intro B _ _ p hp hB
    obtain ⟨a,large⟩ := Finite.exists_max (orderOf : B → ℕ)
    obtain ⟨m,v,hv,_,gt,_⟩ := sorted B p hp hB a large
    refine ⟨m,v,fun i => ?_,hv⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨e,he⟩ := IsPGroup.iff_orderOf.mp hB (v i)
    refine ⟨p,e,hp.prime,?_,he.symm⟩
    have hi := gt i
    by_contra! h
    rw [he,Nat.eq_zero_of_le_zero h,pow_zero] at hi
    exact lt_irrefl _ hi

end Arche.Lessons.Astra.AbelianPGroups1.Induction

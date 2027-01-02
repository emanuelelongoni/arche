import Mathlib

namespace Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Successive

noncomputable section

open Finset
open scoped Classical

variable {A B X ι : Type}

abbrev Rooted (A X : Type) [Zero A] [LinearOrder X] :=
  {e : A ≃ X // ∀ j, e 0 ≤ e j}

lemma rooted_card [Zero A] [Fintype A] [Fintype X] [LinearOrder X]
    (h : Fintype.card X = Fintype.card A) :
    Nat.card (Rooted A X) = (Fintype.card A - 1).factorial := by
  let b := (Fintype.equivOfCardEq h.symm) (0 : A)
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image (Finset.univ : Finset X) id
    ⟨b,Finset.mem_univ _⟩
  let f : ({0} : Set A) ≃ ({m} : Set X) :=
    (Equiv.Set.singleton.{1} _).trans (Equiv.Set.singleton _).symm
  have he (e : A ≃ X) : (∀ j, e 0 ≤ e j) ↔ ∀ x : ({0} : Set A), e x = f x := by
    constructor
    · intro he x
      obtain ⟨x,hx⟩ := x
      change x = 0 at hx
      subst x
      change e 0 = m
      exact le_antisymm (by simpa using he (e.symm m)) (hm _ (Finset.mem_univ _))
    · intro he j
      have hm' : e 0 = m := he ⟨0,rfl⟩
      rw [hm']
      exact hm _ (Finset.mem_univ _)
  let d := (Equiv.subtypeEquiv (Equiv.refl _) he).trans (Equiv.Set.compl f)
  rw [Nat.card_congr d,Nat.card_eq_fintype_card]
  have hc : Fintype.card ↥(({0} : Set A)ᶜ) = Fintype.card ↥(({m} : Set X)ᶜ) := by
    rw [Fintype.card_compl_set,Fintype.card_compl_set,h]; simp
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hc)]
  rw [Fintype.card_compl_set]; simp

variable [Fintype A]

abbrev Supports (A X : Type) [Fintype A] := ↥(Set.powersetCard X (Fintype.card A))
abbrev Choices (A B X : Type) [Fintype A] :=
  Σ s : Supports A X, (A ≃ ↥(s.val : Set X)) × (B ≃ ↥(s.val : Set X)ᶜ)

def glue : Choices A B X → (A ⊕ B ≃ X)
  | ⟨s,a,b⟩ => (Equiv.sumCongr a b).trans (Equiv.Set.sumCompl (s.val : Set X))

lemma glue_range (s : Supports A X) (x : (A ≃ ↥(s.val : Set X)) × (B ≃ ↥(s.val : Set X)ᶜ)) :
    Set.range (fun i => glue (A := A) (B := B) ⟨s,x⟩ (Sum.inl i)) = (s.val : Set X) := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    exact (x.1 j).property
  · intro hi
    exact ⟨x.1.symm ⟨i,hi⟩,congrArg Subtype.val (x.1.apply_symm_apply ⟨i,hi⟩)⟩

lemma glue_inj : Function.Injective (glue (A := A) (B := B) (X := X)) := by
  rintro ⟨s,x⟩ ⟨t,y⟩ h
  have eq : s = t := by
    apply Subtype.ext
    apply Finset.coe_injective
    rw [← glue_range s x,← glue_range t y,h]
  subst t
  suffices x = y by rw [this]
  apply Prod.ext
  · exact Equiv.ext (fun i => Subtype.ext (DFunLike.congr_fun h (Sum.inl i)))
  · exact Equiv.ext (fun i => Subtype.ext (DFunLike.congr_fun h (Sum.inr i)))

lemma glue_sur : Function.Surjective (glue (A := A) (B := B) (X := X)) := by
  intro e
  let f (i : A) := e (Sum.inl i)
  have fi : Function.Injective f := e.injective.comp Sum.inl_injective
  let s : Supports A X := ⟨Finset.univ.image f,by rw [Set.powersetCard.mem_iff,
    Finset.card_image_of_injective _ fi,Finset.card_univ]⟩
  have mem (x : X) : x ∈ (s.val : Set X) ↔ ∃ i, e (Sum.inl i) = x := by
    simp [s,f]
  let a := (Equiv.ofInjective f fi).trans (Set.equivOfEq (show Set.range f = (s.val : Set X)
    from Set.ext (fun x => (mem x).symm)))
  have cmp (x : X) : x ∈ (s.val : Set X)ᶜ ↔ ∃ i, e (Sum.inr i) = x := by
    obtain ⟨i,rfl⟩ := e.surjective x
    rw [Set.mem_compl_iff,mem]
    cases i <;> simp
  let b := (Equiv.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)).trans
    (Set.equivOfEq (show Set.range (fun i => e (Sum.inr i)) = (s.val : Set X)ᶜ
      from Set.ext (fun x => (cmp x).symm)))
  exact ⟨⟨s,a,b⟩,Equiv.ext (by rintro (i|i) <;> rfl)⟩

abbrev Slots (l : ι → ℕ) := Σ i : ι, ZMod (l i + 1)

abbrev Filling (l : ι → ℕ) (X : Type) [LinearOrder X] :=
  {e : Slots l ≃ X // ∀ i j, e ⟨i,0⟩ ≤ e ⟨i,j⟩}

def blocks (l : Option ι → ℕ) :
    Slots l ≃ ZMod (l none + 1) ⊕ Slots (fun i => l (some i)) where
  toFun
  | ⟨none,j⟩ => Sum.inl j
  | ⟨some i,j⟩ => Sum.inr ⟨i,j⟩
  invFun
  | .inl j => ⟨none,j⟩
  | .inr ⟨i,j⟩ => ⟨some i,j⟩
  left_inv := by rintro ⟨_|i,j⟩ <;> rfl
  right_inv := by rintro (j|⟨i,j⟩) <;> rfl

variable [LinearOrder X]

def arrange (l : Option ι → ℕ) :
    (Σ s : Supports (ZMod (l none + 1)) X,
      Rooted (ZMod (l none + 1)) ↥(s.val : Set X) ×
      Filling (fun i => l (some i)) ↥(s.val : Set X)ᶜ) ≃ Filling l X := by
  let A := ZMod (l none + 1)
  let B := Slots (fun i => l (some i))
  let E : Choices A B X ≃ (Slots l ≃ X) :=
    (Equiv.ofBijective glue ⟨glue_inj,glue_sur⟩).trans
      (Equiv.equivCongr (blocks l).symm (Equiv.refl X))
  let P (x : Choices A B X) :=
    (∀ j, x.2.1 0 ≤ x.2.1 j) ∧ (∀ i j, x.2.2 ⟨i,0⟩ ≤ x.2.2 ⟨i,j⟩)
  let F : {x : Choices A B X // P x} ≃ Filling l X := by
    refine Equiv.subtypeEquiv E ?_
    rintro ⟨s,a,b⟩
    constructor
    · rintro ⟨ha,hb⟩ (_|i) j
      · exact ha j
      · exact hb i j
    · intro h
      exact ⟨h none,fun i => h (some i)⟩
  refine Equiv.trans ?_ F
  exact {
    toFun := fun ⟨s,⟨a,ha⟩,⟨b,hb⟩⟩ => ⟨⟨s,a,b⟩,ha,hb⟩
    invFun := fun ⟨⟨s,a,b⟩,ha,hb⟩ => ⟨s,⟨a,ha⟩,⟨b,hb⟩⟩
    left_inv := by intro; rfl
    right_inv := by intro; rfl }

def reindex (e : A ≃ B) (l : B → ℕ) : Filling l X ≃ Filling (fun i => l (e i)) X := by
  let d : Slots (fun i => l (e i)) ≃ Slots l := Equiv.sigmaCongrLeft (β := fun i => ZMod (l i + 1)) e
  refine Equiv.subtypeEquiv (Equiv.equivCongr d.symm (Equiv.refl X)) ?_
  intro f
  constructor
  · intro h i j
    exact h (e i) j
  · intro h i
    obtain ⟨i,rfl⟩ := e.surjective i
    exact h i

def Count (ι : Type) [Fintype ι] := ∀ (Y : Type) [Fintype Y] [LinearOrder Y] (l : ι → ℕ),
  Fintype.card Y = ∑ i, (l i + 1) →
  Nat.card (Filling l Y) * (∏ i, (l i + 1)) = (Fintype.card Y).factorial

lemma step [Fintype ι] (ih : Count ι) : Count (Option ι) := by
  intro Y _ _ l h
  rw [Fintype.sum_option] at h
  let k := l none + 1
  let r (i : ι) := l (some i)
  let N := Fintype.card Y
  let T := Supports (ZMod k) Y
  let d := ∏ i, (r i + 1)
  have he : N = k + ∑ i, (r i + 1) := h
  have nT : Fintype.card T = N.choose k := by
    rw [← Nat.card_eq_fintype_card,Set.powersetCard.card,ZMod.card,Nat.card_eq_fintype_card]
  let W (s : T) := Rooted (ZMod k) ↥(s.val : Set Y) × Filling r ↥(s.val : Set Y)ᶜ
  have nw (s : T) : Nat.card (W s) * (k*d) = k.factorial * (N-k).factorial := by
    let V := (s.val : Set Y)
    have hs : Fintype.card ↥V = Fintype.card (ZMod k) := by
      exact (Fintype.card_coe s.val).trans s.property
    have hc : Fintype.card ↥Vᶜ = N - k := by
      rw [Fintype.card_compl_set,hs,ZMod.card]
    have hr : Fintype.card ↥Vᶜ = ∑ i, (r i + 1) := by rw [hc,he,Nat.add_sub_cancel_left]
    have hr' : Nat.card (Filling r ↥Vᶜ) * d = (N-k).factorial :=
      (ih ↥Vᶜ r hr).trans (congrArg Nat.factorial hc)
    have root : Nat.card (Rooted (ZMod k) ↥V) * k = k.factorial := by
      rw [rooted_card hs,ZMod.card,mul_comm]
      exact (Nat.factorial_succ (l none)).symm
    rw [Nat.card_prod,mul_mul_mul_comm,root,hr']
  rw [Fintype.prod_option,Nat.card_congr (arrange (X := Y) l).symm]
  change Nat.card (Sigma W) * (k*d) = N.factorial
  rw [Nat.card_sigma,Finset.sum_mul]
  simp_rw [nw]
  rw [Finset.sum_const,Finset.card_univ,nT,smul_eq_mul,← mul_assoc]
  exact Nat.choose_mul_factorial_mul_factorial (by omega)

theorem card {ι X : Type} [Fintype ι] [Fintype X] [LinearOrder X] (l : ι → ℕ)
    (h : Fintype.card X = ∑ i, (l i + 1)) :
    Nat.card {e : ((Σ i : ι, ZMod (l i + 1)) ≃ X) // ∀ i j, e ⟨i,0⟩ ≤ e ⟨i,j⟩} *
      (∏ i, (l i+1)) = (Fintype.card X).factorial := by
  suffices all : ∀ (I : Type) [Fintype I], Count I from all ι X l h
  apply Fintype.induction_empty_option (P := Count)
  · intro I J _ e ih Y _ _ f hf
    let := Fintype.ofEquiv J e.symm
    rw [Nat.card_congr (reindex (X := Y) e f),← e.prod_comp (fun j => f j + 1)]
    exact ih Y _ (hf.trans (e.sum_comp _).symm)
  · intro Y _ _ f hf
    simp at hf
    have : IsEmpty Y := Fintype.card_eq_zero_iff.mp hf
    have e : Filling f Y ≃ (Slots f ≃ Y) :=
      Equiv.subtypeUnivEquiv (fun _ i => isEmptyElim i)
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,
      Fintype.card_equiv (Equiv.equivEmpty _ |>.trans (Equiv.equivEmpty _).symm)]
    simp
  · intro I _ ih
    exact step ih


end
end Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Successive

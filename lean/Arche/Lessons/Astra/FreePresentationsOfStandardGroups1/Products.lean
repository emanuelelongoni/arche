import Mathlib

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Products

open PresentedGroup SemidirectProduct
open scoped SemidirectProduct

noncomputable section

variable {X Y : Type*}
variable (R : Set (FreeGroup X)) (S : Set (FreeGroup Y))
variable (φ : PresentedGroup S →* MulAut (PresentedGroup R))
variable (w : X → Y → FreeGroup X)

def twist (x : X) (y : Y) : FreeGroup (X ⊕ Y) :=
  FreeGroup.of (.inr y) * FreeGroup.of (.inl x) * (FreeGroup.of (.inr y))⁻¹ *
    (FreeGroup.map Sum.inl (w x y))⁻¹

def relations (rev : Bool) : Set (FreeGroup (X ⊕ Y)) :=
  FreeGroup.map Sum.inl '' R ∪ FreeGroup.map Sum.inr '' S ∪
    {t | ∃ x y, t = if rev then (twist w x y)⁻¹ else twist w x y}

def direct : Set (FreeGroup (X ⊕ Y)) :=
  FreeGroup.map Sum.inl '' R ∪ FreeGroup.map Sum.inr '' S ∪
    {t | ∃ x : X, ∃ y : Y, t = FreeGroup.of (.inl x) * FreeGroup.of (.inr y) *
      (FreeGroup.of (.inl x))⁻¹ * (FreeGroup.of (.inr y))⁻¹}

def Words : Prop := ∀ x y, PresentedGroup.mk R (w x y) = φ (of y) (of x)

variable (T : Set (FreeGroup (X ⊕ Y)))

def Forms : Prop :=
  (∀ p : PresentedGroup T, ∃ u : FreeGroup X, ∃ v : FreeGroup Y,
    p = PresentedGroup.mk T (FreeGroup.map Sum.inl u) * PresentedGroup.mk T (FreeGroup.map Sum.inr v)) ∧
  (∀ (u u' : FreeGroup X) (v v' : FreeGroup Y),
    PresentedGroup.mk T (FreeGroup.map Sum.inl u) * PresentedGroup.mk T (FreeGroup.map Sum.inr v) =
    PresentedGroup.mk T (FreeGroup.map Sum.inl u') * PresentedGroup.mk T (FreeGroup.map Sum.inr v') ↔
      PresentedGroup.mk R u = PresentedGroup.mk R u' ∧ PresentedGroup.mk S v = PresentedGroup.mk S v') ∧
  Nat.card (PresentedGroup T) = Nat.card (PresentedGroup R) * Nat.card (PresentedGroup S)

def Model : Prop :=
  ∃ e : PresentedGroup T ≃* PresentedGroup R ⋊[φ] PresentedGroup S,
    (∀ x : X, e (of (.inl x)) = inl (of x)) ∧ (∀ y : Y, e (of (.inr y)) = inr (of y))

private structure Setup where
  θ : PresentedGroup T →* PresentedGroup R ⋊[φ] PresentedGroup S
  α : PresentedGroup R →* PresentedGroup T
  β : PresentedGroup S →* PresentedGroup T
  left : ∀ x, α (of x) = of (.inl x)
  right : ∀ y, β (of y) = of (.inr y)
  lword : ∀ u, α (PresentedGroup.mk R u) = PresentedGroup.mk T (FreeGroup.map Sum.inl u)
  rword : ∀ v, β (PresentedGroup.mk S v) = PresentedGroup.mk T (FreeGroup.map Sum.inr v)
  la : ∀ g, θ (α g) = inl g
  rb : ∀ h, θ (β h) = inr h
  act : ∀ y g, α (φ (of y) g) = β (of y) * α g * (β (of y))⁻¹

private theorem setup (hw : Words R S φ w) (rev : Bool) :
    Nonempty (Setup R S φ (relations R S w rev)) := by
  let T := relations R S w rev
  let f : X ⊕ Y → PresentedGroup R ⋊[φ] PresentedGroup S :=
    Sum.elim (fun x => inl (of x)) (fun y => inr (of y))
  have fl : (FreeGroup.lift f).comp (FreeGroup.map Sum.inl) =
      (inl (φ := φ)).comp (PresentedGroup.mk R) := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
    rfl
  have fr : (FreeGroup.lift f).comp (FreeGroup.map Sum.inr) =
      (inr (φ := φ)).comp (PresentedGroup.mk S) := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
    rfl
  have rel : ∀ t ∈ T, FreeGroup.lift f t = 1 := by
    rintro t ((⟨u,hu,rfl⟩ | ⟨v,hv,rfl⟩) | ⟨x,y,rfl⟩)
    · rw [← MonoidHom.comp_apply,fl,MonoidHom.comp_apply,one_of_mem hu,map_one]
    · rw [← MonoidHom.comp_apply,fr,MonoidHom.comp_apply,one_of_mem hv,map_one]
    · have h : FreeGroup.lift f (twist w x y) = 1 := by
        simp only [twist, map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
        rw [← MonoidHom.comp_apply,fl,MonoidHom.comp_apply,hw x y,inl_aut,map_inv]
        rfl
      split <;> simp [h]
  let θ := PresentedGroup.toGroup rel
  let α : PresentedGroup R →* PresentedGroup T :=
    PresentedGroup.map (FreeGroup.map Sum.inl) (fun u hu => Or.inl (Or.inl ⟨u,hu,rfl⟩))
  let β : PresentedGroup S →* PresentedGroup T :=
    PresentedGroup.map (FreeGroup.map Sum.inr) (fun v hv => Or.inl (Or.inr ⟨v,hv,rfl⟩))
  have l (x : X) : α (of x) = of (.inl x) :=
    congrArg (PresentedGroup.mk T) FreeGroup.map.of
  have r (y : Y) : β (of y) = of (.inr y) :=
    congrArg (PresentedGroup.mk T) FreeGroup.map.of
  have la : θ.comp α = inl := PresentedGroup.ext fun x => by
    rw [MonoidHom.comp_apply,l,show θ = PresentedGroup.toGroup rel from rfl, toGroup.of]
    rfl
  have rb : θ.comp β = inr := PresentedGroup.ext fun y => by
    rw [MonoidHom.comp_apply,r,show θ = PresentedGroup.toGroup rel from rfl, toGroup.of]
    rfl
  refine ⟨⟨θ,α,β,l,r,fun _ => rfl,fun _ => rfl,DFunLike.congr_fun la,DFunLike.congr_fun rb,?_⟩⟩
  intro y
  have eq : α.comp (φ (of y)).toMonoidHom = (MulAut.conj (β (of y))).toMonoidHom.comp α := by
    apply PresentedGroup.ext
    intro x
    have h : PresentedGroup.mk T (if rev then (twist w x y)⁻¹ else twist w x y) = 1 :=
      one_of_mem (Or.inr ⟨x,y,rfl⟩)
    have h' : PresentedGroup.mk T (twist w x y) = 1 := by split at h <;> simpa using h
    rw [twist,map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,map_inv] at h'
    change α (φ (of y) (of x)) = β (of y) * α (of x) * (β (of y))⁻¹
    rw [← hw x y,r,l]
    exact h'.symm
  exact DFunLike.congr_fun eq

variable {R S φ T}

private lemma Setup.value (d : Setup R S φ T) (g : PresentedGroup R) (h : PresentedGroup S) :
    d.θ (d.α g * d.β h) = ⟨g,h⟩ := by
  rw [map_mul,d.la,d.rb,mk_eq_inl_mul_inr]

private lemma Setup.onto (d : Setup R S φ T) : Function.Surjective d.θ := by
  rintro ⟨g,h⟩
  exact ⟨_, d.value g h⟩

private lemma Setup.model (d : Setup R S φ T) (inj : Function.Injective d.θ) : Model R S φ T := by
  refine ⟨MulEquiv.ofBijective d.θ ⟨inj,d.onto⟩, fun x => ?_, fun y => ?_⟩
  · rw [← d.left]; exact d.la _
  · rw [← d.right]; exact d.rb _

private lemma normalForms (d : Setup R S φ T) : Model R S φ T ∧ Forms R S T := by
  have norm : d.α.range.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply (Subgroup.eq_top_iff' _).mpr
    apply PresentedGroup.generated_by
    rintro (x | y)
    · rw [← d.left]
      exact Subgroup.le_normalizer (show d.α (of x) ∈ d.α.range from ⟨_,rfl⟩)
    · rw [← d.right,Subgroup.mem_normalizer_iff]
      intro p
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨_,d.act y g⟩
      · rintro ⟨g,hg⟩
        obtain ⟨u,rfl⟩ := (φ (of y)).surjective g
        rw [d.act] at hg
        exact ⟨u,mul_left_cancel (mul_right_cancel hg)⟩
  have all (p : PresentedGroup T) : ∃ g h, p = d.α g * d.β h := by
    have mem : p ∈ d.α.range ⊔ d.β.range := by
      apply PresentedGroup.generated_by
      rintro (x | y)
      · exact Subgroup.mem_sup_left ⟨_,d.left x⟩
      · exact Subgroup.mem_sup_right ⟨_,d.right y⟩
    obtain ⟨a,⟨g,rfl⟩,b,⟨h,rfl⟩,eq⟩ := Subgroup.mem_sup_of_normal_left.mp mem
    exact ⟨g,h,eq.symm⟩
  have inj : Function.Injective d.θ := by
    apply (injective_iff_map_eq_one _).mpr
    intro p hp
    obtain ⟨g,h,rfl⟩ := all p
    rw [d.value] at hp
    have hg : g = 1 := congrArg SemidirectProduct.left hp
    have hh : h = 1 := congrArg SemidirectProduct.right hp
    rw [hg,hh,map_one,map_one,mul_one]
  refine ⟨d.model inj, fun p => ?_, ?_, ?_⟩
  · obtain ⟨g,h,rfl⟩ := all p
    obtain ⟨u,rfl⟩ := mk_surjective R g
    obtain ⟨v,rfl⟩ := mk_surjective S h
    exact ⟨u,v,by rw [d.lword,d.rword]⟩
  · intro u u' v v'
    rw [← d.lword,← d.rword,← d.lword,← d.rword,← inj.eq_iff,d.value,d.value]
    exact ⟨fun h => ⟨congrArg SemidirectProduct.left h,congrArg SemidirectProduct.right h⟩,
      fun ⟨hl,hr⟩ => by rw [hl,hr]⟩
  · let e := (Equiv.ofBijective _ ⟨inj,d.onto⟩).trans (equivProd (φ := φ))
    rw [Nat.card_congr e,Nat.card_prod]

variable (R S φ)

theorem modelProof (hw : Words R S φ w) :
    (Model R S φ (relations R S w false) ∧ Forms R S (relations R S w false)) ∧
    (∃ e : PresentedGroup (direct R S) ≃* PresentedGroup R × PresentedGroup S,
      (∀ x, e (of (.inl x)) = (of x,1)) ∧ (∀ y, e (of (.inr y)) = (1,of y))) ∧
    Forms R S (direct R S) := by
  refine ⟨normalForms (setup R S φ w hw false).some, ?_⟩
  let v : X → Y → FreeGroup X := fun x _ => FreeGroup.of x
  have hv : Words R S 1 v := fun _ _ => rfl
  have eq : direct R S = relations R S v true := by
    simp only [direct,relations,twist,v,FreeGroup.map.of,ite_true,mul_inv_rev,inv_inv,mul_assoc]
  rw [eq]
  obtain ⟨⟨e,hl,hr⟩,forms⟩ := normalForms (setup R S 1 v hv true).some
  refine ⟨⟨e.trans mulEquivProd, fun x => ?_, fun y => ?_⟩,forms⟩
  · rw [MulEquiv.trans_apply,hl]; rfl
  · rw [MulEquiv.trans_apply,hr]; rfl

theorem inverseProof (hw : Words R S φ w) : Model R S φ (relations R S w false) := by
  let d := (setup R S φ w hw false).some
  let H₀ : Subgroup (PresentedGroup S) := {
    carrier := {h | ∀ g, d.α (φ h g) = d.β h * d.α g * (d.β h)⁻¹}
    one_mem' := by intro g; simp
    mul_mem' := by
      intro h k a b g
      rw [map_mul,MulAut.mul_apply,a,b,map_mul,mul_inv_rev]
      group
    inv_mem' := by
      intro h a g
      have hh := a (φ h⁻¹ g)
      rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply] at hh
      rw [map_inv d.β, hh]
      simp only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [mul_assoc,inv_mul_cancel,mul_one]
  }
  have compat (h : PresentedGroup S) : d.α.comp (φ h).toMonoidHom =
      (MulAut.conj (d.β h)).toMonoidHom.comp d.α := by
    have mem : h ∈ H₀ := generated_by S H₀ (fun y => d.act y) h
    exact DFunLike.ext _ _ mem
  let ψ := SemidirectProduct.lift d.α d.β compat
  have left : ψ.comp d.θ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    rintro (x | y)
    · rw [MonoidHom.comp_apply,← d.left,d.la,MonoidHom.id_apply]
      exact lift_inl _ _ _ _
    · rw [MonoidHom.comp_apply,← d.right,d.rb,MonoidHom.id_apply]
      exact lift_inr _ _ _ _
  have right : Function.RightInverse ψ d.θ := by
    rintro ⟨g,h⟩
    exact d.value g h
  have li : Function.LeftInverse ψ d.θ := DFunLike.congr_fun left
  refine ⟨MulEquiv.ofBijective d.θ ⟨li.injective,right.surjective⟩, fun x => ?_, fun y => ?_⟩
  · rw [← d.left]; exact d.la _
  · rw [← d.right]; exact d.rb _


end
end Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Products

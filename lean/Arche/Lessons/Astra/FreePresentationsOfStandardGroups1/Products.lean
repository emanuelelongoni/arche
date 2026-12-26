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


end
end Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Products

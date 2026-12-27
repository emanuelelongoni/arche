import Arche.Lessons.Astra.ExtensionsSplitExtensions1.Retractions
import Arche.Lessons.Astra.ExtensionsFactorSets1.Split

namespace Arche.Lessons.Astra.ExtensionsCentralExtensions1.Direct

open Arche.Lessons.Astra.ExtensionsSplitExtensions1
open Arche.Lessons.LowDegree.BaerSum
open Arche.Lessons.Astra.ExtensionsFactorSets1.Split
open Equiv
open scoped IsMulCommutative

/-- With this action, Acts S says exactly that the image of the kernel is central. -/
scoped instance trivialAction {Q A : Type*} [Group Q] [AddCommGroup A] : DistribMulAction Q A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

abbrev A3 := alternatingGroup (Fin 3)
abbrev Sym3 := Perm (Fin 3)

def Warning : Prop :=
  ∃ E : GroupExtension A3 Sym3 ℤˣ, E.inl = A3.subtype ∧ E.rightHom = Perm.sign ∧
    Nonempty E.Splitting ∧ ¬ Nonempty (Sym3 ≃* A3 × ℤˣ)

private theorem warning : Warning := by
  let E : GroupExtension A3 Sym3 ℤˣ := {
    inl := A3.subtype
    rightHom := Perm.sign
    inl_injective := A3.subtype_injective
    range_inl_eq_ker_rightHom := A3.range_subtype
    rightHom_surjective := Perm.sign_surjective _ }
  let f : ℤˣ →* Sym3 := {
    toFun := fun x => if x = 1 then 1 else swap 0 1
    map_one' := by simp
    map_mul' := by
      intro x y
      rcases Int.units_eq_one_or x with rfl|rfl <;> rcases Int.units_eq_one_or y with rfl|rfl <;>
        simp }
  refine ⟨E,rfl,rfl,⟨⟨f,?_⟩⟩,?_⟩
  · intro x
    change Perm.sign (if x = 1 then (1 : Sym3) else swap 0 1) = x
    rcases Int.units_eq_one_or x with rfl|rfl <;> simp [Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  · rintro ⟨e⟩
    have : IsMulCommutative A3 :=
      alternatingGroup.isMulCommutative_of_card_le_three (by simp)
    let x := swap (0 : Fin 3) 1
    let y := swap (1 : Fin 3) 2
    have eq : x*y = y*x := by
      apply e.injective
      rw [map_mul,map_mul]
      exact Prod.ext (mul_comm _ _) (mul_comm _ _)
    exact (by decide : (swap (0 : Fin 3) 1 * swap 1 2 : Sym3) 0 ≠ (swap (1 : Fin 3) 2 * swap 0 1 : Sym3) 0)
      (congrArg (fun z : Sym3 => z 0) eq)

variable {A G Q : Type*} [AddCommGroup A] [Group G] [Group Q]
  (S : GroupExtension (Multiplicative A) G Q) [Acts S]

def Conclusion : Prop :=
  (Nonempty S.Splitting ↔ Retractions.Direct S) ∧
  (Nonempty S.Splitting ↔ cls S = 0) ∧
  (∀ K : Subgroup G, S.inl.range.IsComplement' K →
    K.Normal ∧ S.inl.range.Normal ∧
    ∃ e : S.inl.range × K ≃* G, ∀ n k, e (n,k) = (n : G) * (k : G)) ∧ Warning

omit [Acts S] in
private theorem reverse (h : Retractions.Direct S) : Nonempty S.Splitting := by
  obtain ⟨e,_,he⟩ := h
  refine ⟨⟨e.symm.toMonoidHom.comp (MonoidHom.inr _ _),fun q => ?_⟩⟩
  change S.rightHom (e.symm (1,q)) = q
  rw [← he,e.apply_symm_apply]

private theorem finish (forward : Nonempty S.Splitting → Retractions.Direct S)
    (normal : ∀ K : Subgroup G, S.inl.range.IsComplement' K → K.Normal) : Conclusion S := by
  obtain ⟨s,hs⟩ := normalised S
  refine ⟨⟨forward,reverse S⟩, split_iff s hs, fun K h => ⟨normal K h, S.normal_inl_range, ?_⟩,
    warning⟩
  let f : S.inl.range × K → G := fun p => p.1.val * p.2.val
  refine ⟨{ Equiv.ofBijective f h with map_mul' := ?_ }, fun _ _ => rfl⟩
  rintro ⟨a,k⟩ ⟨b,l⟩
  change a.val * b.val * (k.val * l.val) = a.val * k.val * (b.val * l.val)
  have hc := Subgroup.commute_of_normal_of_disjoint _ _ S.normal_inl_range (normal K h)
    h.disjoint _ _ b.property k.property
  simp only [mul_assoc, hc.left_comm]

theorem by_normal : Conclusion S := by
  have normal (K : Subgroup G) (h : S.inl.range.IsComplement' K) : K.Normal := by
    constructor
    intro x hx g
    obtain ⟨⟨a,k⟩,rfl⟩ := (Shared.factors S K h).surjective g
    change S.inl a * k.val * x * (S.inl a * k.val)⁻¹ ∈ K
    rw [mul_inv_rev, mul_assoc (S.inl a), ← mul_assoc, mul_assoc (S.inl a)]
    have hc : S.inl a * (k.val * x * k.val⁻¹) * (S.inl a)⁻¹ = k.val * x * k.val⁻¹ := by
      rw [mul_inv_eq_iff_eq_mul]
      exact (mul_inv_eq_iff_eq_mul.mp (Acts.conj (S := S) (k.val*x*k.val⁻¹) a.toAdd)).symm
    rw [hc]
    exact K.mul_mem (K.mul_mem k.property hx) (K.inv_mem k.property)
  apply finish S _ normal
  rintro ⟨s⟩
  exact Retractions.standard S _ (Section.image S s) (normal _ (Section.image S s))

private theorem coordinates (s : S.Splitting) :
    ∃ e : Multiplicative A × Q ≃* G, ∀ a q, e (a,q) = S.inl a * s q := by
  let f : Multiplicative A × Q →* G := {
    toFun p := S.inl p.1 * s p.2
    map_one' := by simp
    map_mul' := by
      rintro ⟨a,x⟩ ⟨b,y⟩
      have hc : Commute (s x) (S.inl b) :=
        mul_inv_eq_iff_eq_mul.mp (Acts.conj (S := S) (s x) b.toAdd)
      simp only [Prod.fst_mul,Prod.snd_mul,map_mul,mul_assoc,hc.left_comm] }
  have read (a : Multiplicative A) (q : Q) : S.rightHom (f (a,q)) = q := by
    change S.rightHom (S.inl a * s q) = q
    rw [map_mul,S.rightHom_inl,one_mul,s.rightHom_splitting]
  have hi : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    obtain rfl : x = y := (read a x).symm.trans ((congrArg S.rightHom h).trans (read b y))
    exact Prod.ext (S.inl_injective (mul_right_cancel (show S.inl a * s x = S.inl b * s x from h))) rfl
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨a,ha⟩ := kernel S (e := g * (s (S.rightHom g))⁻¹)
      (by rw [map_mul,map_inv,s.rightHom_splitting,mul_inv_cancel])
    exact ⟨(Multiplicative.ofAdd a, S.rightHom g), mul_inv_eq_iff_eq_mul.mp ha.symm |>.symm⟩
  exact ⟨MulEquiv.ofBijective f ⟨hi,hs⟩,fun _ _ => rfl⟩

theorem by_coordinates : Conclusion S := by
  apply finish
  · rintro ⟨s⟩
    obtain ⟨e,he⟩ := coordinates S s
    refine ⟨e.symm,fun n => e.symm_apply_eq.mpr (by rw [he,map_one,mul_one]),?_⟩
    intro g
    obtain ⟨⟨a,q⟩,rfl⟩ := e.surjective g
    rw [e.symm_apply_apply,he,map_mul,S.rightHom_inl,one_mul,s.rightHom_splitting]
  · intro K hK
    let s := Section.split S hK
    obtain ⟨e,he⟩ := coordinates S s
    let f := (MonoidHom.fst (Multiplicative A) Q).comp e.symm.toMonoidHom
    have eq : K = f.ker := by
      rw [← Section.range_split S hK]
      ext g
      constructor
      · rintro ⟨x,rfl⟩
        change (e.symm (s x)).1 = 1
        rw [show s x = e (1,x) by rw [he,map_one,one_mul],e.symm_apply_apply]
      · obtain ⟨⟨a,q⟩,rfl⟩ := e.surjective g
        change (e.symm (e (a,q))).1 = 1 → _
        rw [e.symm_apply_apply]
        intro ha
        change a = 1 at ha
        exact ⟨q,by rw [he,ha,map_one,one_mul]; rfl⟩
    rw [eq]
    infer_instance

end Arche.Lessons.Astra.ExtensionsCentralExtensions1.Direct

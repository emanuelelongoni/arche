import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Eight
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.CountTrans
import Arche.Lessons.Astra.LinearPslSimple1.Orders

namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Involutions

open Arche.Lessons.Astra.LinearTransvections1
open Arche.Lessons.Astra.LinearPslSimple1
open Arche.Lessons.CertFour.LinBasics.Centre
open Module Matrix Subgroup Conjugate CountTrans Properties
open scoped MatrixGroups

noncomputable section
variable {F : Type*} [Field F] [Finite F]

def proj (F : Type*) [Field F] : SL(3,F) →* PSL(3,F) :=
  QuotientGroup.mk' (center SL(3,F))

lemma sizes (h : Nat.card F = 4) : Nat.card SL(3,F) = 60480 ∧
    Nat.card (center SL(3,F)) = 3 ∧ Nat.card PSL(3,F) = 20160 := by
  have z := ((byTransvections F 3 (by decide)).2.2 inferInstance).2
  have q := (Orders.formula F (by decide : 2 ≤ 3)).2
  rw [h] at z q
  have m : Nat.card PSL(3,F) * Nat.card (center SL(3,F)) = Nat.card SL(3,F) :=
    (center SL(3,F)).index_mul_card
  refine ⟨m.symm.trans ?_,z.trans (by decide),q.trans (by decide)⟩
  rw [z,q];decide

lemma char (h : Nat.card F = 4) : ringChar F = 2 := by
  let := Fintype.ofFinite F
  exact FiniteField.even_card_iff_char_two.mpr (by rw [← Nat.card_eq_fintype_card,h])

omit [Finite F] in
lemma trans_iff (A : SL(3,F)) : IsTrans A ↔ Proper A.toLin' := by
  constructor
  · rintro ⟨u,f,hf,hu,h,e⟩
    exact ⟨f,u,h,hf,hu,LinearEquiv.ext e⟩
  · rintro ⟨f,u,h,hf,hu,e⟩
    exact ⟨u,f,hf,hu,h,fun x => LinearEquiv.congr_fun e x⟩

lemma trans_order (h : Nat.card F = 4) (A : SL(3,F)) : IsTrans A ↔ orderOf A = 2 := by
  rw [trans_iff,← orderOf_injective SpecialLinearGroup.toLin' SpecialLinearGroup.toLin'_injective A]
  generalize A.toLin' = g
  constructor
  · rintro ⟨f,u,hu,hf,hx,rfl⟩
    exact ((properties (LinearEquiv.transvection hu)).2.2 f u hu hf hx).2.2.2.2.2.2.trans (char h)
  intro o
  obtain ⟨sqg,ne⟩ := orderOf_eq_prime_iff.mp o
  have two : (2 : F) = 0 := by
    have hc : (ringChar F : F) = 0 := ringChar.Nat.cast_ringChar
    rw [char h] at hc
    exact_mod_cast hc
  have sq : N g ^ 2 = 0 := by
    apply LinearMap.ext
    intro x
    have gx : g (g x) = x := LinearEquiv.congr_fun (show g*g = 1 by rw [← _root_.sq,sqg]) x
    have xx (y : V F) : y + y = 0 := by rw [← two_smul F y,two,zero_smul]
    change g (g x - x) - (g x - x) = 0
    rw [map_sub,gx]
    linear_combination (norm := abel) (xx x) - (xx (g x))
  have le : (N g).range ≤ (N g).ker := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.congr_fun sq x
  have dim := (N g).finrank_range_add_finrank_ker
  rw [show finrank F (Fin 3 → F) = 3 by simp] at dim
  have bound := Submodule.finrank_mono le
  have pos : finrank F (N g).range ≠ 0 := by
    intro e
    have zero := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp e)
    exact ne (LinearEquiv.toLinearMap_injective (sub_eq_zero.mp zero))
  have r : finrank F (N g).range = 1 := by omega
  exact ((properties g).1.out 1 3).mpr (And.intro ne (And.intro r sq))

lemma cube (h : Nat.card F = 4) {A : SL(3,F)} (e : proj F A = 1) : A^3 = 1 := by
  have mem : A ∈ center SL(3,F) := (QuotientGroup.eq_one_iff _).mp e
  have o : (⟨A,mem⟩ : center SL(3,F)) ^ Nat.card (center SL(3,F)) = 1 := pow_card_eq_one'
  rw [(sizes h).2.1] at o
  exact congrArg Subtype.val o

lemma imageOrder (h : Nat.card F = 4) (A : Trans F) : orderOf (proj F A.val) = 2 := by
  obtain ⟨sq,ne⟩ := orderOf_eq_prime_iff.mp ((trans_order h _).mp A.property)
  apply orderOf_eq_prime (by rw [← map_pow,sq,map_one])
  intro e
  have c := cube h e
  rw [pow_succ,sq,one_mul] at c
  exact ne c

lemma liftOrder (h : Nat.card F = 4) (x : PSL(3,F)) (ho : orderOf x = 2) :
    ∃ A : Trans F, proj F A.val = x := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk'_surjective (center SL(3,F)) x
  change orderOf (proj F A) = 2 at ho
  obtain ⟨sq,ne⟩ := orderOf_eq_prime_iff.mp ho
  have eq : proj F (A^3) = proj F A := by rw [map_pow,pow_succ,sq,one_mul]
  refine ⟨⟨A^3,(trans_order h _).mpr ?_⟩,eq⟩
  apply orderOf_eq_prime
  · rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact cube h (by rw [map_pow,sq])
  · exact fun e => ne (eq.symm.trans (by rw [e,map_one]))

lemma injOrder (h : Nat.card F = 4) (A B : Trans F)
    (e : proj F A.val = proj F B.val) : A = B := by
  have a := (orderOf_eq_prime_iff.mp ((trans_order h _).mp A.property)).1
  have b := (orderOf_eq_prime_iff.mp ((trans_order h _).mp B.property)).1
  let z := A.val * B.val⁻¹
  have ez : proj F z = 1 := by simp [z,e]
  have cent : z ∈ center SL(3,F) := (QuotientGroup.eq_one_iff _).mp ez
  have cm : Commute z B.val := (mem_center_iff.mp cent B.val).symm
  have ab : z * B.val = A.val := inv_mul_cancel_right _ _
  have z₂ : z^2 = 1 := by rw [← ab,cm.mul_pow,b,mul_one] at a; exact a
  have z₁ := cube h ez
  rw [pow_succ,z₂,one_mul] at z₁
  rwa [z₁,one_mul,eq_comm,Subtype.val_inj] at ab

lemma projective (h : Nat.card F = 4) :
    (∀ x : PSL(3,F), orderOf x = 2 ↔ ∃ A : SL(3,F), IsTrans A ∧ proj F A = x) ∧
    Nat.card {x : PSL(3,F) // orderOf x = 2} = 315 ∧
    ∀ x y : PSL(3,F), orderOf x = 2 → orderOf y = 2 → IsConj x y := by
  let f : Trans F → {x : PSL(3,F) // orderOf x = 2} := fun A => ⟨proj F A.val,imageOrder h A⟩
  have inj : Function.Injective f := fun A B e => injOrder h A B (congrArg Subtype.val e)
  have sur : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨A,e⟩ := liftOrder h x hx
    exact ⟨A,Subtype.ext e⟩
  refine ⟨?_,(Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm.trans (count h).2,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨A,e⟩ := liftOrder h x hx
      exact ⟨A.val,A.property,e⟩
    · rintro ⟨A,ha,rfl⟩
      exact imageOrder h ⟨A,ha⟩
  · intro x y hx hy
    obtain ⟨A,rfl⟩ := liftOrder h x hx
    obtain ⟨B,rfl⟩ := liftOrder h y hy
    exact (proj F).map_isConj (((conjugacy F).1 0 1 (by decide)
      A.val B.val A.property B.property).2.2 le_rfl)

theorem classes (h : Nat.card F = 4) :
    Nat.card SL(3,F) = 60480 ∧ Nat.card (center SL(3,F)) = 3 ∧
    Nat.card PSL(3,F) = 20160 ∧
    (∀ x : PSL(3,F), orderOf x = 2 ↔ ∃ A : SL(3,F), IsTrans A ∧ proj F A = x) ∧
    Nat.card {x : PSL(3,F) // orderOf x = 2} = 315 ∧
    (∀ x y : PSL(3,F), orderOf x = 2 → orderOf y = 2 → IsConj x y) ∧
    Eight.Result ∧ ¬ Nonempty (PSL(3,F) ≃* Eight.A) := by
  obtain ⟨a,b,c⟩ := sizes h
  obtain ⟨d,e,f⟩ := projective h
  refine ⟨a,b,c,d,e,f,Eight.result,?_⟩
  rintro ⟨φ⟩
  obtain ⟨_,_,x,y,hx,hy,n,_⟩ := Eight.result
  have bad := φ.toMonoidHom.map_isConj (f (φ.symm x) (φ.symm y)
    ((φ.symm.orderOf_eq x).trans hx) ((φ.symm.orderOf_eq y).trans hy))
  exact n (by simpa only [MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply] using bad)

end
end Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Involutions

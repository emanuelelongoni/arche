import Arche.Drills.Items.TwoRunsPSquaredQ
import Arche.Drills.Items.TwentyEightGroups

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Models

open Arche.Drills.Items.TwoRunsPSquaredQ SemidirectProduct

abbrev Plane := C 3 × C 3
abbrev b : C 2 := Multiplicative.ofAdd 1

inductive Label
  | cyclic | abelian | polygon | mixed | inverted
  deriving DecidableEq, Fintype

open Label

def K : Label → Type
  | cyclic | polygon => C 9
  | abelian | mixed | inverted => Plane

instance kg : (i : Label) → CommGroup (K i)
  | cyclic => inferInstanceAs (CommGroup (C 9))
  | polygon => inferInstanceAs (CommGroup (C 9))
  | abelian => inferInstanceAs (CommGroup Plane)
  | mixed => inferInstanceAs (CommGroup Plane)
  | inverted => inferInstanceAs (CommGroup Plane)

instance kf : (i : Label) → Fintype (K i)
  | cyclic | polygon => inferInstanceAs (Fintype (C 9))
  | abelian | mixed | inverted => inferInstanceAs (Fintype Plane)

instance kd : (i : Label) → DecidableEq (K i)
  | cyclic | polygon => inferInstanceAs (DecidableEq (C 9))
  | abelian | mixed | inverted => inferInstanceAs (DecidableEq Plane)

def D : MulAut Plane := MulEquiv.prodCongr (MulEquiv.refl _) (MulEquiv.inv _)

def act : (i : Label) → MulAut (K i)
  | cyclic => 1
  | abelian => 1
  | polygon => MulEquiv.inv (C 9)
  | mixed => D
  | inverted => MulEquiv.inv Plane

theorem sqAct (i : Label) : act i ^ 2 = 1 := by
  rw [sq]
  apply MulEquiv.ext
  cases i <;> decide

def action (i : Label) : C 2 →* MulAut (K i) := fromC 2 _ (sqAct i)

abbrev M (i : Label) := K i ⋊[action i] C 2

lemma size (i : Label) : Nat.card (K i) = 9 := by
  cases i <;> simp [K,Plane ]

lemma card (i : Label) : Nat.card (M i) = 18 := by
  rw [Nat.card_congr equivProd,Nat.card_prod,size,card_C]

lemma two (z : C 2) : z = 1 ∨ z = b :=
  or_iff_not_imp_left.mpr (eq_gen_two z)

lemma atB (i : Label) : action i b = act i := fromC_gen 2 _ _

lemma nine (i : Label) (v : K i) : v ^ 9 = 1 := by
  rw [← size i]
  exact pow_card_eq_one'

lemma center_iff (i : Label) (x : M i) :
    x ∈ Subgroup.center (M i) ↔ act i x.left = x.left ∧ ∀ v, action i x.right v = v := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    constructor
    · have e := congrArg SemidirectProduct.left (h (inr b))
      simpa [atB] using e
    · intro v
      have e := congrArg SemidirectProduct.left (h (inl v))
      simp only [mul_left,left_inl,right_inl,map_one,MulAut.one_apply] at e
      rw [mul_comm] at e
      exact (mul_left_cancel e).symm
  · rintro ⟨hl,hr⟩ y
    have e : action i y.right x.left = x.left := by
      rcases two y.right with h|h
      · simp [h]
      · rw [h,atB,hl]
    exact SemidirectProduct.ext (by rw [mul_left,mul_left,e,hr,mul_comm]) (mul_comm _ _)

lemma invol_iff (i : Label) (x : M i) :
    orderOf x = 2 ↔ act i x.left = x.left⁻¹ ∧ x.right = b := by
  rw [orderOf_eq_prime_iff,sq]
  constructor
  · rintro ⟨h,ne⟩
    have eq := congrArg SemidirectProduct.left h
    rw [mul_left,one_left] at eq
    rcases two x.right with a|a
    · simp only [a,map_one,MulAut.one_apply] at eq
      have pow := nine i x.left
      rw [show (9 : ℕ) = 2 * 4 + 1 by decide,pow_succ,pow_mul,sq,eq,one_pow,one_mul] at pow
      exact (ne (SemidirectProduct.ext pow a)).elim
    · rw [a,atB] at eq
      exact ⟨eq_inv_of_mul_eq_one_right eq,a⟩
  · rintro ⟨e,a⟩
    refine ⟨SemidirectProduct.ext ?_ ?_,fun h => ?_⟩
    · rw [mul_left,a,atB,e,mul_inv_cancel,one_left]
    · rw [mul_right,a,one_right]; decide
    · exact (by decide : b ≠ 1) (a.symm.trans (congrArg SemidirectProduct.right h))

lemma center_count (i : Label) :
    Nat.card (Subgroup.center (M i)) =
      Fintype.card {v : K i // act i v = v} *
      Fintype.card {z : C 2 // ∀ v, action i z v = v} := by
  let e : Subgroup.center (M i) ≃ {v : K i // act i v = v} ×
      {z : C 2 // ∀ v, action i z v = v} :=
    { toFun := fun x => (⟨x.val.left,((center_iff i _).mp x.property).1⟩,
          ⟨x.val.right,((center_iff i _).mp x.property).2⟩)
      invFun := fun y => ⟨⟨y.1,y.2⟩,(center_iff i _).mpr ⟨y.1.property,y.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

lemma invol_count (i : Label) :
    Nat.card {x : M i // orderOf x = 2} = Fintype.card {v : K i // act i v = v⁻¹} := by
  let e : {x : M i // orderOf x = 2} ≃ {v : K i // act i v = v⁻¹} :=
    { toFun := fun x => ⟨x.val.left,((invol_iff i _).mp x.property).1⟩
      invFun := fun y => ⟨⟨y,b⟩,(invol_iff i _).mpr ⟨y.property,rfl⟩⟩
      left_inv := fun x => Subtype.ext (SemidirectProduct.ext rfl
        ((invol_iff i _).mp x.property).2.symm)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]

def data : Label → ℕ × ℕ × Bool
  | cyclic => (18,1,false)
  | abelian => (18,1,true)
  | polygon => (1,9,false)
  | mixed => (3,3,true)
  | inverted => (1,9,true)

lemma values (i : Label) :
    Nat.card (Subgroup.center (M i)) = (data i).1 ∧
    Nat.card {x : M i // orderOf x = 2} = (data i).2.1 ∧
    ((∀ v : K i, v ^ 3 = 1) ↔ (data i).2.2 = true) := by
  rw [center_count,invol_count]
  have h (z : C 2) (v : K i) : action i z v = if z = b then act i v else v := by
    rcases two z with rfl|rfl
    · simp [show (1 : C 2) ≠ b by decide]
    · simp [atB]
  have he : {z : C 2 // ∀ v, action i z v = v} ≃
      {z : C 2 // ∀ v, (if z = b then act i v else v) = v} :=
    Equiv.subtypeEquivRight fun z => by simp only [h]
  rw [Fintype.card_congr he]
  cases i <;> decide

abbrev rotations (i : Label) : K i →* M i := inl

lemma sylow (i : Label) :
    (rotations i).range.Normal ∧ Nat.card (rotations i).range = 9 ∧
    Nonempty (K i ≃* (rotations i).range) ∧
    ∀ x : M i, orderOf x = 2 → ∀ v, x * rotations i v * x⁻¹ = rotations i (act i v) := by
  let e := MonoidHom.ofInjective (rotations i) inl_injective
  refine ⟨?_,(Nat.card_congr e.toEquiv).symm.trans (size i),⟨e⟩,?_⟩
  · rw [rotations,range_inl_eq_ker_rightHom]; infer_instance
  intro x hx v
  have t := ((invol_iff i _).mp hx).2
  rw [← inl_left_mul_inr_right x,t,mul_inv_rev]
  change _ = (inl (act i v) : M i)
  rw [← atB,inl_aut,← map_inv,← map_inv]
  let y : M i := inr b
  have c : Commute (inl x.left : M i) (inl (action i b v)) := (Commute.all _ _).map _
  rw [inl_aut] at c
  rw [map_inv,map_inv]
  calc
    _ = inl x.left * (y * inl v * y⁻¹) * (inl x.left)⁻¹ := by unfold y rotations; group
    _ = _ := by rw [show inl x.left * (y * inl v * y⁻¹) = _ from c.eq,mul_assoc,mul_inv_cancel,mul_one]

lemma detect (i : Label) :
    (∀ x : M i, x^9 = 1 → x^3 = 1) ↔ (data i).2.2 = true := by
  rw [← (values i).2.2]
  constructor
  · intro h v
    exact inl_injective (φ := action i) (by rw [map_pow,map_one]; apply h; rw [← map_pow,nine,map_one])
  · intro h x hx
    have r := congrArg (rightHom : M i →* C 2) hx
    rw [map_pow,map_one] at r
    have hr : x.right = 1 := (by decide : ∀ a : C 2, a^9 = 1 → a = 1) _ r
    rw [← inl_left_mul_inr_right x,hr,map_one,mul_one,← map_pow,h,map_one]

theorem different (i j : Label) (e : M i ≃* M j) : i = j := by
  have z : Nat.card (Subgroup.center (M i)) = Nat.card (Subgroup.center (M j)) := by
    refine Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)
    rw [Subgroup.mem_center_iff,Subgroup.mem_center_iff]
    constructor
    · intro h y
      obtain ⟨y,rfl⟩ := e.surjective y
      exact (map_mul e y x).symm.trans ((congrArg e (h y)).trans (map_mul e x y))
    · intro h y
      exact e.injective (by rw [map_mul,map_mul]; exact h (e y))
  rw [(values i).1,(values j).1] at z
  have f (i j : Label) (u : M i ≃* M j) (h : (data i).2.2 = true) : (data j).2.2 = true := by
    apply (detect j).mp
    intro x hx
    obtain ⟨y,rfl⟩ := u.surjective x
    rw [← map_pow,(detect i).mpr h y (u.injective (by rw [map_pow,hx,map_one])),map_one]
  have h := iff_iff_eq.mp (show (data i).2.2 = true ↔ (data j).2.2 = true from
    ⟨f i j e,f j i e.symm⟩)
  clear f e
  cases i <;> cases j <;> simp_all [data]

#check MulEquiv.prodMultiplicative
#check MulEquiv.multiplicativeProd
#check AddEquiv.toMultiplicative
#check MulEquiv.prodMultiplicative
#check SemidirectProduct.congr
#check AddEquiv.prodMultiplicative
#check orderOf_ofAdd
#check ZMod.addOrderOf_one
end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Models

import Mathlib

namespace Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Dicyclic

open QuaternionGroup Subgroup

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

abbrev D := QuaternionGroup 5
abbrev A : D := a 1
abbrev β : D := xa 0
abbrev γ : D := A ^ 2

def word (i : Fin 5) (j : Fin 4) : D := γ^i.val * β^j.val

def Standard : Prop :=
  Nat.card D = 20 ∧ orderOf A = 10 ∧ orderOf β = 4 ∧ β*A*β⁻¹ = A⁻¹ ∧
  closure ({A,β} : Set D) = ⊤ ∧ orderOf γ = 5 ∧ β*γ*β⁻¹ = γ⁻¹ ∧
  ∀ x : D, ∃ i j, x = word i j

theorem standard : Standard := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have words : ∀ x : D, ∃ i j, x = word i j := by decide
  refine ⟨by rw [Nat.card_eq_fintype_card, QuaternionGroup.card], orderOf_a_one,
    orderOf_xa _, by decide, ?_, orderOf_eq_prime (by decide) (by decide), by decide, words⟩
  refine eq_top_iff.mpr ?_
  intro x _
  obtain ⟨i, j, rfl⟩ := words x
  exact mul_mem (pow_mem (pow_mem (subset_closure (by simp : A ∈ ({A,β} : Set D))) 2) _)
    (pow_mem (subset_closure (by simp : β ∈ ({A,β} : Set D))) _)

theorem dic_center :
    (∀ i j, (word i j * γ = γ * word i j ↔ j = 0 ∨ j = 2) ∧
      (word i j * β = β * word i j ↔ i = 0)) ∧
    (∀ x : D, x ∈ center D ↔ x = 1 ∨ x = β^2) ∧ Nat.card (center D) = 2 := by
  have commute : ∀ i j, (word i j * γ = γ * word i j ↔ j = 0 ∨ j = 2) ∧
      (word i j * β = β * word i j ↔ i = 0) := by decide
  have h (x : D) : x ∈ center D ↔ x = 1 ∨ x = β^2 := by
    rw [Subgroup.mem_center_iff]
    constructor
    · obtain ⟨i,j,rfl⟩ := standard.2.2.2.2.2.2.2 x
      intro h
      have hi := (commute i j).2.mp (h β).symm
      rcases (commute i j).1.mp (h γ).symm with hj | hj <;> rw [hi,hj] <;> decide
    · rintro (rfl | rfl) <;> decide
  refine ⟨commute, h, ?_⟩
  have hs : (center D : Set D) = ↑({1,β^2} : Finset D) := by ext x; simp [h]
  change Nat.card (center D : Set D) = 2
  rw [hs]
  refine (Nat.card_eq_finsetCard ({1,β^2} : Finset D)).trans ?_
  decide

def involutions (G : Type*) [Group G] := {g : G // orderOf g = 2}

theorem dic_inv :
    (∀ x : D, orderOf x = 2 ↔ x = β^2) ∧ Nat.card (involutions D) = 1 ∧
    (∀ i j, (word i j)^2 = 1 ↔ i = 0 ∧ (j = 0 ∨ j = 2)) ∧
    (∀ i j, (j = 1 ∨ j = 3) → (word i j)^2 = β^2 ∧ orderOf (word i j) = 4) := by
  have sq : ∀ i j, (word i j)^2 = 1 ↔ i = 0 ∧ (j = 0 ∨ j = 2) := by decide
  have h (x : D) : orderOf x = 2 ↔ x = β^2 := by
    rw [orderOf_eq_prime_iff]
    constructor
    · obtain ⟨i,j,rfl⟩ := standard.2.2.2.2.2.2.2 x
      rintro ⟨he,hne⟩
      obtain ⟨rfl,hj|hj⟩ := (sq i j).mp he
      · rw [hj] at hne
        exact False.elim (hne (by decide))
      · rw [hj]
        decide
    · rintro rfl
      decide
  refine ⟨h, ?_, sq, ?_⟩
  · let E : involutions D ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨β^2, (h _).mpr rfl⟩
        left_inv := fun x => Subtype.ext ((h _).mp x.property).symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr E]
    simp
  · intro i j hj
    have hs := (by decide : ∀ i j, (j = 1 ∨ j = 3) → (word i j)^2 = β^2) i j hj
    refine ⟨hs, orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_⟩
    · exact hs ▸ (by decide : β^2 ≠ 1)
    · change (word i j)^(2*2) = 1
      rw [pow_mul,hs]
      decide


abbrev K := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- All permutations of the five-element field given by an affine formula. -/
def F : Subgroup (Equiv.Perm K) where
  carrier := {f | ∃ c k : K, c ≠ 0 ∧ ∀ x, f x = c*x+k}
  one_mem' := ⟨1,0,one_ne_zero, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨c,k,hc,h⟩ ⟨d,l,hd,h'⟩
    refine ⟨c*d,c*l+k,mul_ne_zero hc hd,fun x => ?_⟩
    change f (g x) = _
    rw [h, h']
    ring
  inv_mem' := by
    rintro f ⟨c,k,hc,h⟩
    refine ⟨c⁻¹,-c⁻¹*k,inv_ne_zero hc, fun x => f.injective ?_⟩
    rw [show f (f⁻¹ x) = x from f.apply_symm_apply x, h]
    field_simp
    ring

def affine (c k : K) (hc : c ≠ 0) : F :=
  ⟨{ toFun := fun x => c*x+k
     invFun := fun y => c⁻¹*(y-k)
     left_inv := fun x => by simp [hc]
     right_inv := fun y => by simp [hc] }, c,k,hc,fun _ => rfl⟩

lemma extF {f g : F} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (Equiv.ext h)

lemma aff_card : Nat.card F = 20 := by
  let m : {c : K // c ≠ 0} × K → F := fun p => affine p.1 p.2 p.1.property
  have bij : Function.Bijective m := by
    constructor
    · rintro ⟨⟨c,hc⟩,k⟩ ⟨⟨d,hd⟩,l⟩ h
      have e : ∀ x, c*x+k = d*x+l := fun x => congrArg (fun f : F => f.val x) h
      have eq : k = l := by simpa using e 0
      exact Prod.ext (Subtype.ext (by simpa [eq] using e 1)) eq
    · rintro ⟨f,c,k,hc,h⟩
      exact ⟨(⟨c,hc⟩,k),extF (fun x => (h x).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective m bij), Nat.card_eq_fintype_card]
  decide

lemma aff_center : center F = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  obtain ⟨c,k,hc,h⟩ := f.property
  have comm (a b : K) (ha : a ≠ 0) : a*k+b = c*b+k := by
    have hh := congrArg (fun g : F => g.val 0)
      ((Subgroup.mem_center_iff.mp hf) (affine a b ha))
    change a*f.val 0+b = f.val (a*0+b) at hh
    simpa [h] using hh
  have eq : c = 1 ∧ k = 0 :=
    (by decide : ∀ c k : K, 1*k+1 = c*1+k → 2*k+0 = c*0+k → c = 1 ∧ k = 0)
      c k (comm 1 1 (by decide)) (comm 2 0 (by decide))
  exact Subgroup.mem_bot.mpr (extF fun x => (h x).trans (by simp [eq.1,eq.2]))

lemma aff_inv (f : F) : orderOf f = 2 ↔ ∀ x, f.val x = -x + f.val 0 := by
  rw [orderOf_eq_prime_iff]
  constructor
  · rintro ⟨hs, hn⟩
    obtain ⟨c,k,hc,h⟩ := f.property
    have hsq (x : K) : c*(c*x+k)+k = x := by
      rw [← h, ← h]
      exact congrArg (fun g : F => g.val x) (show f*f = 1 from pow_two f ▸ hs)
    have hc1 : c = -1 := by
      rcases (by decide : ∀ c k : K, (∀ x, c*(c*x+k)+k = x) →
        c = -1 ∨ (c = 1 ∧ k = 0)) c k hsq with h'|h'
      · exact h'
      · exact False.elim (hn (extF fun x => (h x).trans (by simp [h'.1,h'.2])))
    simp [h,hc1]
  · intro h
    constructor
    · rw [pow_two]
      apply extF
      intro x
      change f.val (f.val x) = x
      rw [h, h]
      ring
    · intro he
      subst f
      exact (by decide : (1 : K) ≠ -1 + 0) (h 1)

lemma aff_count : Nat.card (involutions F) = 5 := by
  let m : K → involutions F := fun k => ⟨affine (-1) k (by decide),
    (aff_inv _).mpr (fun x => by change -1*x+k = -x + (-1*0+k); ring)⟩
  have zero (k : K) : (m k).val.val 0 = k := by change -1*0+k = k; ring
  have bij : Function.Bijective m := by
    constructor
    · intro k l e
      rw [← zero k, ← zero l, e]
    · intro g
      refine ⟨g.val.val 0, Subtype.ext (extF fun x => ?_)⟩
      change -1*x + g.val.val 0 = _
      rw [neg_one_mul]
      exact ((aff_inv _).mp g.property x).symm
  rw [← Nat.card_congr (Equiv.ofBijective m bij), Nat.card_zmod]

/-- The centre test uses the image of the centre under any isomorphism. -/
theorem centres : Standard ∧ Nat.card F = 20 ∧
    center F = ⊥ ∧ Nat.card (center F) = 1 ∧
    (∀ x : D, x ∈ center D ↔ x = 1 ∨ x = β^2) ∧
    Nat.card (center D) = 2 ∧ ¬ Nonempty (F ≃* D) := by
  have c : Nat.card (center F) = 1 := by rw [aff_center, Subgroup.card_bot]
  refine ⟨standard, aff_card, aff_center, c, dic_center.2.1, dic_center.2.2, ?_⟩
  rintro ⟨e⟩
  have h := Nat.card_congr ((center F).equivMapOfInjective e.toMonoidHom e.injective).toEquiv
  have he : (center F).map e.toMonoidHom = center D := Subgroup.map_center_eq e
  rw [c, he, dic_center.2.2] at h
  contradiction

/-- Independently, an isomorphism would induce a bijection on elements of order two. -/
theorem count : Standard ∧ Nat.card F = 20 ∧
    (∀ f : F, orderOf f = 2 ↔ ∀ x, f.val x = -x + f.val 0) ∧
    Nat.card (involutions F) = 5 ∧
    (∀ x : D, orderOf x = 2 ↔ x = β^2) ∧ Nat.card (involutions D) = 1 ∧
    ¬ Nonempty (F ≃* D) := by
  refine ⟨standard, aff_card, aff_inv, aff_count, dic_inv.1, dic_inv.2.1, ?_⟩
  rintro ⟨e⟩
  let E : involutions F ≃ involutions D := e.toEquiv.subtypeEquiv
    (fun x => show orderOf x = 2 ↔ orderOf (e x) = 2 by rw [e.orderOf_eq])
  have h := Nat.card_congr E
  rw [aff_count, dic_inv.2.1] at h
  contradiction

end Arche.Lessons.Astra.ZooSmallNonabelianSemidirectProducts1.Dicyclic

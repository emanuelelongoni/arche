import Mathlib

namespace Arche.Lessons.Products.SemidirectOrderTwelve

open scoped SemidirectProduct
open Multiplicative

local notation "C" n:max => Multiplicative (ZMod n)
local notation "V" => (C 2 × C 2)
local notation "g" => ofAdd (1 : ZMod 3)
local notation "t" => ofAdd (1 : ZMod 4)
local notation "a" => (ofAdd (1 : ZMod 2), (1 : C 2))
local notation "b" => ((1 : C 2), ofAdd (1 : ZMod 2))

set_option maxHeartbeats 1500000

variable {N H : Type} [Group N] [Group H]

/-- Source: grp.products.semidirect-products-of-order-12. Bundle an action table using the inverse acting element. -/
private def bundle (f : H → N → N)
    (hm : ∀ h x y, f h (x * y) = f h x * f h y)
    (hi : ∀ x, f 1 x = x)
    (hp : ∀ h k x, f (h * k) x = f h (f k x)) : H →* MulAut N where
  toFun h := {
    toFun := f h
    invFun := f h⁻¹
    left_inv := fun x => by rw [← hp, inv_mul_cancel, hi]
    right_inv := fun x => by rw [← hp, mul_inv_cancel, hi]
    map_mul' := hm h }
  map_one' := MulEquiv.ext hi
  map_mul' h k := MulEquiv.ext (hp h k)

/-- Source: grp.products.semidirect-products-of-order-12. Extend the proposed images of the two basis elements. -/
private def linear (x y v : V) : V := x ^ v.1.toAdd.val * y ^ v.2.toAdd.val

/-- Source: grp.products.semidirect-products-of-order-12. Every automorphism has this form. -/
private theorem basis (f : MulAut V) (v : V) : f v = linear (f a) (f b) v := by
  have E : ∀ w : V, w = linear a b w := by decide
  conv => lhs; rw [E v]
  simp only [linear, map_mul, map_pow]

/-- Source: grp.products.semidirect-products-of-order-12. Cyclic coordinates. -/
private theorem cyclic {n : ℕ} [NeZero n] (x : C n) :
    ofAdd (1 : ZMod n) ^ x.toAdd.val = x := by
  change ofAdd (x.toAdd.val • (1 : ZMod n)) = x
  rw [nsmul_one, ZMod.natCast_zmod_val]
  rfl

/-- Source: grp.products.semidirect-products-of-order-12. Action of the j-th power of a generator. -/
private theorem iterate {n : ℕ} [NeZero n] (f : C n →* MulAut N) (j : C n) (x : N) :
    f j x = (⇑(f (ofAdd 1)))^[j.toAdd.val] x := by
  conv => lhs; rw [← cyclic j, map_pow]
  generalize j.toAdd.val = k
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Function.iterate_succ_apply]
    exact ih _

/-- Source: grp.products.semidirect-products-of-order-12. The two orientations of the three-cycle are indexed by 1 and 2. -/
private def rotate (v : V) : V := (v.2, v.1 * v.2)

/-- Source: grp.products.semidirect-products-of-order-12. Rows 1 and 2, indexed by the sign on the generator. -/
def byFour (i : Fin 2) : C 4 →* MulAut (C 3) :=
  bundle (fun j x => if i.val * j.toAdd.val % 2 = 0 then x else x⁻¹)
    (by revert i; decide) (by revert i; decide) (by revert i; decide)

/-- Source: grp.products.semidirect-products-of-order-12. Rows 3 and 4, indexed by the two sign bits. -/
def byKlein (i : V) : V →* MulAut (C 3) :=
  bundle (fun v x => if i.1.toAdd * v.1.toAdd + i.2.toAdd * v.2.toAdd = 0 then x else x⁻¹)
    (by revert i; decide) (by revert i; decide) (by revert i; decide)

/-- Source: grp.products.semidirect-products-of-order-12. Rows 6 and 7, indexed by the exponent of the cycle. -/
def onKlein (i : Fin 3) : C 3 →* MulAut V :=
  bundle (fun j x => rotate^[i.val * j.toAdd.val] x)
    (by revert i; decide) (by revert i; decide) (by revert i; decide)


/-- Source: grp.products.semidirect-products-of-order-12. Generator coordinates of a cyclic automorphism. -/
private theorem scalar {n : ℕ} [NeZero n] (f : MulAut (C n)) :
    ⇑f = fun x => f (ofAdd 1) ^ x.toAdd.val := by
  funext x
  conv => lhs; rw [← cyclic x, map_pow]

/-- Source: grp.products.semidirect-products-of-order-12. Three applications of the generator of C3 act trivially. -/
private theorem cube (f : C 3 →* MulAut N) (x : N) : f g (f g (f g x)) = x := by
  change (f g * (f g * f g)) x = x
  rw [← map_mul, ← map_mul, show g * (g * g) = 1 by decide, map_one]
  rfl

/-- Source: grp.products.semidirect-products-of-order-12. Pass from a finite table test to a bijection. -/
private theorem enumerate {I : Type} (p : I → H →* MulAut N)
    (inj : ∀ i j, (∀ h x, p i h x = p j h x) → i = j)
    (sur : ∀ f : H →* MulAut N, ∃ i, ∀ h x, f h x = p i h x) :
    Function.Bijective p := by
  refine ⟨fun i j e => inj i j (fun h x => by rw [e]), fun f => ?_⟩
  obtain ⟨i, hi⟩ := sur f
  exact ⟨i, MonoidHom.ext fun h => MulEquiv.ext fun x => (hi h x).symm⟩

/-- Source: grp.products.semidirect-products-of-order-12. Exact enumeration, including the single action on C4. -/
def ActionList : Prop :=
    Function.Bijective byFour ∧ Function.Bijective byKlein ∧
    Function.Bijective (fun _ : Fin 1 => (1 : C 3 →* MulAut (C 4))) ∧
    Function.Bijective onKlein

/-- Source: grp.products.semidirect-products-of-order-12. All four lists are bijective. -/
theorem actions : ActionList := by
  refine ⟨enumerate _ (by decide) ?_, enumerate _ (by decide) ?_,
    enumerate _ (by decide) ?_, enumerate _ (by decide) ?_⟩
  · intro f
    have test : ∀ u : C 3, u ≠ 1 → ∃ i, ∀ (j : C 4) (x : C 3),
        (fun z : C 3 => u ^ z.toAdd.val)^[j.toAdd.val] x = byFour i j x := by decide
    obtain ⟨i, hi⟩ := test (f t g) ((f t).map_ne_one_iff.mpr (by decide))
    exact ⟨i, fun j x => by rw [iterate, scalar]; exact hi j x⟩
  · intro f
    have test : ∀ u v : C 3, u ≠ 1 → v ≠ 1 → ∃ i, ∀ (w : V) (x : C 3),
        (fun z : C 3 => u ^ z.toAdd.val)^[w.1.toAdd.val]
          ((fun z : C 3 => v ^ z.toAdd.val)^[w.2.toAdd.val] x) = byKlein i w x := by decide
    obtain ⟨i, hi⟩ := test (f a g) (f b g) ((f a).map_ne_one_iff.mpr (by decide))
      ((f b).map_ne_one_iff.mpr (by decide))
    let l : C 2 →* MulAut (C 3) := f.comp (MonoidHom.inl _ _)
    let r : C 2 →* MulAut (C 3) := f.comp (MonoidHom.inr _ _)
    refine ⟨i, fun w x => ?_⟩
    have E : f w = l w.1 * r w.2 := by simp [l, r, ← map_mul, Prod.mk_mul_mk]
    rw [E]
    change l w.1 (r w.2 x) = _
    rw [iterate l, iterate r, scalar (l _), scalar (r _)]
    exact hi w x
  · intro f
    have test : ∀ u : C 4, (fun z : C 4 => u ^ z.toAdd.val)^[3] t = t → u = t := by decide
    have e := cube f t
    rw [scalar (f g)] at e
    have eq : f g t = t := test _ e
    refine ⟨0, fun j x => ?_⟩
    rw [iterate, scalar, eq]
    exact (by decide : ∀ (k : C 3) (y : C 4),
      (fun z : C 4 => t ^ z.toAdd.val)^[k.toAdd.val] y = y) j x
  · intro f
    have test : ∀ u v : V, (linear u v)^[3] a = a →
        (linear u v)^[3] b = b → ∃ i, ∀ (j : C 3) (x : V),
        (linear u v)^[j.toAdd.val] x = onKlein i j x := by decide
    have E : ⇑(f g) = linear (f g a) (f g b) := funext (basis _)
    have ea := cube f a
    have eb := cube f b
    rw [E] at ea eb
    obtain ⟨i, hi⟩ := test (f g a) (f g b) ea eb
    exact ⟨i, fun j x => by rw [iterate, E]; exact hi j x⟩

/-- Source: grp.products.semidirect-products-of-order-12. A multiplicative injection with matching finite cardinalities. -/
private noncomputable def identify {G : Type} [Group G] [Finite G]
    (φ : H →* MulAut N) (f : N → H → G)
    (mul : ∀ x h y k, f (x * φ h y) (h * k) = f x h * f y k)
    (inj : ∀ x h y k, f x h = f y k → x = y ∧ h = k)
    (size : Nat.card (N × H) = Nat.card G) : N ⋊[φ] H ≃* G := by
  let F : N ⋊[φ] H →ₙ* G := ⟨fun p => f p.left p.right, fun p q => mul _ _ _ _⟩
  apply MulEquiv.ofBijective F
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨x,h⟩ ⟨y,k⟩ e
    obtain ⟨rfl,rfl⟩ := inj x h y k e
    rfl
  · exact (Nat.card_congr SemidirectProduct.equivProd).trans size

/-- Source: grp.products.semidirect-products-of-order-12. Row 1. -/
noncomputable def row1 : C 3 ⋊[byFour 0] C 4 ≃* C 12 :=
  identify _ (fun x j => ofAdd (4*x.toAdd.val + 3*j.toAdd.val : ZMod 12))
    (by decide) (by decide) (by simp [Nat.card_eq_fintype_card])

/-- Source: grp.products.semidirect-products-of-order-12. Row 2. -/
noncomputable def row2 : C 3 ⋊[byFour 1] C 4 ≃* QuaternionGroup 3 :=
  identify _ (fun x j => QuaternionGroup.a (2*x.toAdd.val) *
    (QuaternionGroup.xa 0 : QuaternionGroup 3) ^ j.toAdd.val)
    (by decide) (by decide) (by simp [Nat.card_eq_fintype_card, QuaternionGroup.card])

/-- Source: grp.products.semidirect-products-of-order-12. Combine C3 and the first C2 coordinate. -/
private def abelian (x : C 3) (v : V) : C 6 × C 2 :=
  (ofAdd (2*x.toAdd.val + 3*v.1.toAdd.val : ZMod 6), v.2)

/-- Source: grp.products.semidirect-products-of-order-12. Row 3. -/
noncomputable def row3 : C 3 ⋊[byKlein 1] V ≃* C 6 × C 2 :=
  identify _ abelian (by decide) (by decide) (by simp [Nat.card_eq_fintype_card])

/-- Source: grp.products.semidirect-products-of-order-12. Row 4. Use the character as reflection bit and an independent bit for the half-turn. -/
noncomputable def row4 (i : V) (hi : i ≠ 1) : C 3 ⋊[byKlein i] V ≃* DihedralGroup 6 :=
  identify _ (fun x v =>
    let z := if i.1 = 1 then v.1 else v.2
    DihedralGroup.r (2*x.toAdd.val + 3*z.toAdd.val : ZMod 6) *
      (DihedralGroup.sr 0 : DihedralGroup 6) ^
        (i.1.toAdd*v.1.toAdd + i.2.toAdd*v.2.toAdd).val)
    (by revert hi i; decide) (by revert hi i; decide)
    (by simp [Nat.card_eq_fintype_card, DihedralGroup.card])

/-- Source: grp.products.semidirect-products-of-order-12. Row 5. -/
noncomputable def row5 : C 4 ⋊[1] C 3 ≃* C 12 :=
  identify _ (fun j x => ofAdd (4*x.toAdd.val + 3*j.toAdd.val : ZMod 12))
    (by decide) (by decide) (by simp [Nat.card_eq_fintype_card])

/-- Source: grp.products.semidirect-products-of-order-12. Row 6. -/
noncomputable def row6 : V ⋊[onKlein 0] C 3 ≃* C 6 × C 2 :=
  identify _ (fun v x => abelian x v) (by decide) (by decide)
    (by simp [Nat.card_eq_fintype_card])

open Equiv
local notation "A" => alternatingGroup (Fin 4)

/-- Source: grp.products.semidirect-products-of-order-12. The two double transpositions and the acting three-cycle. -/
private def evenWord (i : Fin 3) (v : V) (j : C 3) : A :=
  let p : A := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.mpr (by decide)⟩
  let q : A := ⟨swap 1 2 * swap 0 3, Perm.mem_alternatingGroup.mpr (by decide)⟩
  let c : A := ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.mpr (by decide)⟩
  p ^ v.1.toAdd.val * q ^ v.2.toAdd.val * c ^ (i.val * j.toAdd.val)

/-- Source: grp.products.semidirect-products-of-order-12. Row 7, both orientations. -/
noncomputable def row7 (i : Fin 3) (hi : i ≠ 0) : V ⋊[onKlein i] C 3 ≃* A :=
  identify _ (evenWord i) (by revert hi i; decide) (by revert hi i; decide)
    (by rw [nat_card_alternatingGroup, Nat.card_fin]; simp [Nat.card_eq_fintype_card]; decide)

/-- Source: grp.products.semidirect-products-of-order-12. Enumerate source coordinates for the invariant checks. -/
local instance [Fintype N] [Fintype H] (φ : H →* MulAut N) : Fintype (N ⋊[φ] H) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- Source: grp.products.semidirect-products-of-order-12. Compare both coordinates. -/
local instance [DecidableEq N] [DecidableEq H] (φ : H →* MulAut N) :
    DecidableEq (N ⋊[φ] H) := SemidirectProduct.equivProd.injective.decidableEq

/-- Source: grp.products.semidirect-products-of-order-12. Compare commutativity, exponent dividing six and orders dividing two or three. -/
private theorem separate {G K : Type} [Group G] [Group K]
    (p : N ≃* G) (q : H ≃* K)
    (diff : ¬ (((∀ x y : N, x * y = y * x) ↔ (∀ x y : H, x * y = y * x)) ∧
      ((∀ x : N, x ^ 6 = 1) ↔ (∀ x : H, x ^ 6 = 1)) ∧
      ((∀ x : N, x ^ 2 = 1 ∨ x ^ 3 = 1) ↔ (∀ x : H, x ^ 2 = 1 ∨ x ^ 3 = 1)))) :
    ¬ Nonempty (G ≃* K) := by
  rintro ⟨f⟩
  let e := (p.trans f).trans q.symm
  apply diff
  simp only [e.surjective.forall, ← map_mul, ← map_pow, e.injective.eq_iff,
    map_eq_one_iff e e.injective, iff_self, and_self]

/-- Source: grp.products.semidirect-products-of-order-12. All ten unordered pairs of targets. -/
def PairwiseDistinct : Prop :=
    ¬ Nonempty (C 12 ≃* C 6 × C 2) ∧
    ¬ Nonempty (C 12 ≃* DihedralGroup 6) ∧
    ¬ Nonempty (C 12 ≃* QuaternionGroup 3) ∧
    ¬ Nonempty (C 12 ≃* A) ∧
    ¬ Nonempty (C 6 × C 2 ≃* DihedralGroup 6) ∧
    ¬ Nonempty (C 6 × C 2 ≃* QuaternionGroup 3) ∧
    ¬ Nonempty (C 6 × C 2 ≃* A) ∧
    ¬ Nonempty (DihedralGroup 6 ≃* QuaternionGroup 3) ∧
    ¬ Nonempty (DihedralGroup 6 ≃* A) ∧
    ¬ Nonempty (QuaternionGroup 3 ≃* A)

set_option synthInstance.maxSize 1024 in
/-- Source: grp.products.semidirect-products-of-order-12. Separate the targets using the models in rows 1–4 and 7. -/
theorem distinct : PairwiseDistinct :=
  ⟨separate row1 row3 (by decide),
   separate row1 (row4 a (by decide)) (by decide),
   separate row1 row2 (by decide),
   separate row1 (row7 1 (by decide)) (by decide),
   separate row3 (row4 a (by decide)) (by decide),
   separate row3 row2 (by decide),
   separate row3 (row7 1 (by decide)) (by decide),
   separate (row4 a (by decide)) row2 (by decide),
   separate (row4 a (by decide)) (row7 1 (by decide)) (by decide),
   separate row2 (row7 1 (by decide)) (by decide)⟩

/-- Source: grp.products.semidirect-products-of-order-12. Count the enumerated homomorphisms. -/
theorem counts :
    Nat.card (C 4 →* MulAut (C 3)) = 2 ∧ Nat.card (V →* MulAut (C 3)) = 4 ∧
    Nat.card (C 3 →* MulAut (C 4)) = 1 ∧ Nat.card (C 3 →* MulAut V) = 3 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := actions
  rw [← Nat.card_congr (Equiv.ofBijective _ h₁), ← Nat.card_congr (Equiv.ofBijective _ h₂),
    ← Nat.card_congr (Equiv.ofBijective _ h₃), ← Nat.card_congr (Equiv.ofBijective _ h₄)]
  simp [Nat.card_eq_fintype_card]

/-- Source: grp.products.semidirect-products-of-order-12. The zero characters, inversion, the three kernels and the two cycles. -/
def Labels : Prop :=
  (∀ j x, byFour 0 j x = x) ∧ (∀ x, byFour 1 t x = x⁻¹) ∧
  (∀ v x, byKlein 1 v x = x) ∧
  (∀ i : V, i ≠ 1 → ∀ v, (∀ x, byKlein i v x = x) ↔ v = 1 ∨ v = (i.2, i.1)) ∧
  (∀ j x, onKlein 0 j x = x) ∧
  (onKlein 1 g a = b ∧ onKlein 1 g b = a*b ∧ onKlein 1 g (a*b) = a) ∧
  (onKlein 2 g a = a*b ∧ onKlein 2 g (a*b) = b ∧ onKlein 2 g b = a)

/-- Source: grp.products.semidirect-products-of-order-12. All seven rows for the concrete factors, with uniqueness of target type. -/
theorem modelTable :
    ActionList ∧ Labels ∧
    (Nat.card (C 4 →* MulAut (C 3)) = 2 ∧ Nat.card (V →* MulAut (C 3)) = 4 ∧
     Nat.card (C 3 →* MulAut (C 4)) = 1 ∧ Nat.card (C 3 →* MulAut V) = 3) ∧
    Nonempty (C 3 ⋊[byFour 0] C 4 ≃* C 12) ∧
    Nonempty (C 3 ⋊[byFour 1] C 4 ≃* QuaternionGroup 3) ∧
    Nonempty (C 3 ⋊[byKlein 1] V ≃* C 6 × C 2) ∧
    (∀ i : V, i ≠ 1 → Nonempty (C 3 ⋊[byKlein i] V ≃* DihedralGroup 6)) ∧
    Nonempty (C 4 ⋊[1] C 3 ≃* C 12) ∧
    Nonempty (V ⋊[onKlein 0] C 3 ≃* C 6 × C 2) ∧
    (∀ i : Fin 3, i ≠ 0 → Nonempty (V ⋊[onKlein i] C 3 ≃* A)) ∧
    PairwiseDistinct :=
  ⟨actions, by unfold Labels; (repeat' apply And.intro) <;> decide, counts, ⟨row1⟩, ⟨row2⟩, ⟨row3⟩, fun i h => ⟨row4 i h⟩,
    ⟨row5⟩, ⟨row6⟩, fun i h => ⟨row7 i h⟩, distinct⟩

-- #print axioms modelTable

end Arche.Lessons.Products.SemidirectOrderTwelve

import Arche.Lessons.Cosets.Lagrange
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


/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. Trivial action and Mathlib ZMod.chineseRemainder. -/
private theorem trivialRows :
    Nonempty (C 3 ⋊[byFour 0] C 4 ≃* C 12) ∧
    Nonempty (C 3 ⋊[byKlein 1] V ≃* C 6 × C 2) ∧
    Nonempty (C 4 ⋊[1] C 3 ≃* C 12) ∧
    Nonempty (V ⋊[onKlein 0] C 3 ≃* C 6 × C 2) := by
  have h₁ : byFour 0 = 1 := MonoidHom.ext fun j => MulEquiv.ext fun x => by
    change (if 0 * j.toAdd.val % 2 = 0 then x else x⁻¹) = x
    simp
  have h₂ : byKlein 1 = 1 := MonoidHom.ext fun v => MulEquiv.ext fun x => by
    change (if (0 : ZMod 2) * v.1.toAdd + 0 * v.2.toAdd = 0 then x else x⁻¹) = x
    simp
  have h₃ : onKlein 0 = 1 := MonoidHom.ext fun j => MulEquiv.ext fun x => by
    change rotate^[0 * j.toAdd.val] x = x
    simp
  rw [h₁,h₂,h₃]
  let crt (n : ℕ) (h : Nat.Coprime 3 n) : C 3 × C n ≃* C (3*n) :=
    (MulEquiv.prodMultiplicative _ _).symm.trans (ZMod.chineseRemainder h).toAddEquiv.toMultiplicative.symm
  let e : C 3 × V ≃* C 6 × C 2 := MulEquiv.prodAssoc.symm.trans
    ((crt 2 (by decide)).prodCongr (MulEquiv.refl _))
  exact ⟨⟨SemidirectProduct.mulEquivProd.trans (crt 4 (by decide))⟩,
    ⟨SemidirectProduct.mulEquivProd.trans e⟩,
    ⟨SemidirectProduct.mulEquivProd.trans (MulEquiv.prodComm.trans (crt 4 (by decide)))⟩,
    ⟨SemidirectProduct.mulEquivProd.trans (MulEquiv.prodComm.trans e)⟩⟩

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. Generator uniqueness (grp.homs.homs-from-cyclic). -/
private theorem genExt {n : ℕ} [NeZero n] {f k : C n →* N}
    (h : f (ofAdd 1) = k (ofAdd 1)) : f = k := by
  apply MonoidHom.ext
  intro j
  conv => lhs; rw [← cyclic j, map_pow, h, ← map_pow, cyclic]

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. z4-by-z3. -/
private theorem onlyTrivial : Function.Bijective (fun _ : Fin 1 => (1 : C 3 →* MulAut (C 4))) := by
  -- Mathlib IsCyclic.card_mulAut and pow_card_eq_one'.
  have size : Nat.card (MulAut (C 4)) = 2 := by
    rw [IsCyclic.card_mulAut, Nat.card_eq_fintype_card]
    simp; decide
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun f => ⟨0, Eq.symm (genExt ?_)⟩⟩
  have square : f g ^ 2 = 1 := size ▸ (pow_card_eq_one' (x := f g))
  have third : f g ^ 3 = 1 := by rw [← map_pow, show g ^ 3 = 1 by decide, map_one]
  rw [pow_succ, square, one_mul] at third
  exact third

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. The two units act as identity and inversion. -/
private theorem signs (u : MulAut (C 3)) : u = 1 ∨ u = MulEquiv.inv (C 3) := by
  -- Mathlib IsCyclic.card_mulAut.
  have size : Nat.card (MulAut (C 3)) = 2 := by
    rw [IsCyclic.card_mulAut, Nat.card_eq_fintype_card]
    simp; decide
  have ne : MulEquiv.inv (C 3) ≠ 1 := fun h =>
    (by decide : g⁻¹ ≠ g) (DFunLike.congr_fun h g)
  obtain ⟨_, _, unique⟩ := (Nat.card_eq_two_iff' 1).mp size
  exact or_iff_not_imp_left.mpr fun h => (unique u h).trans (unique _ ne).symm

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. z3-by-z4, prescribe either sign on the generator. -/
private theorem twoSigns : Function.Bijective byFour := by
  have pos : byFour 0 t = 1 := MulEquiv.ext fun _ => rfl
  have neg : byFour 1 t = MulEquiv.inv (C 3) := MulEquiv.ext fun _ => rfl
  have ne : byFour 0 ≠ byFour 1 := fun h =>
    (by decide : g ≠ g⁻¹) (DFunLike.congr_fun (DFunLike.congr_fun h t) g)
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne h).elim | exact (ne h.symm).elim
  · intro f
    rcases signs (f t) with h | h
    · exact ⟨0,genExt (pos.trans h.symm)⟩
    · exact ⟨1,genExt (neg.trans h.symm)⟩


/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. Relators for the second presentation. -/
private def rels₂ : Set (FreeGroup Bool) :=
  let x := FreeGroup.of false
  let y := FreeGroup.of true
  {x^3, y^4, y*x*y⁻¹*(x^2)⁻¹}

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. Mathlib PresentedGroup.toGroup (von Dyck). -/
private theorem dyck₂ (X Y : N) (hx : X^3 = 1) (hy : Y^4 = 1)
    (h : Y*X*Y⁻¹ = X^2) :
    ∃ f : PresentedGroup rels₂ →* N, f (.of false) = X ∧ f (.of true) = Y := by
  let d : Bool → N := fun i => if i then Y else X
  have ok : ∀ r ∈ rels₂, FreeGroup.lift d r = 1 := by
    simp [rels₂,d,hx,hy,h]
  exact ⟨PresentedGroup.toGroup ok, PresentedGroup.toGroup.of ok, PresentedGroup.toGroup.of ok⟩

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. quoted result: grp.classification.dic3-two-presentations, part 2. -/
private theorem dicPresentation :
    Nat.card (PresentedGroup rels₂) = 12 ∧ Nonempty (PresentedGroup rels₂ ≃* QuaternionGroup 3) := by
  let x : PresentedGroup rels₂ := .of false
  let y : PresentedGroup rels₂ := .of true
  have hx : x^3 = 1 := by
    unfold x PresentedGroup.of
    rw [← map_pow]
    exact PresentedGroup.one_of_mem (by simp [rels₂])
  have hy : y^4 = 1 := by
    unfold y PresentedGroup.of
    rw [← map_pow]
    exact PresentedGroup.one_of_mem (by simp [rels₂])
  have h : y*x*y⁻¹ = x^2 := by
    unfold x y PresentedGroup.of
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow]
    exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (by simp [rels₂])
  let S : Set (PresentedGroup rels₂) := {z | ∃ i j : ℕ, z = x^i*y^j}
  let T : Submonoid (PresentedGroup rels₂) := {
    carrier := {z | ∀ w ∈ S, z*w ∈ S}
    one_mem' := fun w hw => by simpa
    mul_mem' := fun {u v} hu hv w hw => by rw [mul_assoc]; exact hu _ (hv w hw) }
  have tx : x ∈ T := by
    rintro _ ⟨i,j,rfl⟩
    exact ⟨i+1,j,by rw [pow_succ', mul_assoc]⟩
  have ty : y ∈ T := by
    rintro _ ⟨i,j,rfl⟩
    refine ⟨2*i,j+1,?_⟩
    rw [pow_mul, ← h, conj_pow, pow_succ']
    group
  have all (z : PresentedGroup rels₂) : z ∈ T := by
    obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective rels₂ z
    induction w with
    | one => rw [map_one]; exact T.one_mem
    | of i => cases i; exact tx; exact ty
    | inv_of i _ =>
      rw [map_inv]
      cases i
      · change x⁻¹ ∈ T
        rw [show x⁻¹ = x^2 from inv_eq_of_mul_eq_one_right (by rw [← pow_succ',hx])]
        exact T.pow_mem tx _
      · change y⁻¹ ∈ T
        rw [show y⁻¹ = y^3 from inv_eq_of_mul_eq_one_right (by rw [← pow_succ',hy])]
        exact T.pow_mem ty _
    | mul u v hu hv => rw [map_mul]; exact T.mul_mem hu hv
  let words := fun p : Fin 3 × Fin 4 => x^p.1.val*y^p.2.val
  have onto : Function.Surjective words := by
    intro z
    have hz : z*1 ∈ S := all z 1 ⟨0,0,by simp⟩
    rw [mul_one] at hz
    obtain ⟨i,j,rfl⟩ := hz
    refine ⟨(⟨i%3,by omega⟩,⟨j%4,by omega⟩),?_⟩
    change x^(i%3)*y^(j%4) = _
    conv => rhs; rw [← Nat.mod_add_div i 3, ← Nat.mod_add_div j 4, pow_add, pow_add,
      pow_mul, pow_mul, hx, hy, one_pow, one_pow, mul_one, mul_one]
  let := Finite.of_surjective words onto
  have bound : Nat.card (PresentedGroup rels₂) ≤ 12 := by
    simpa using Nat.card_le_card_of_surjective words onto
  let X : QuaternionGroup 3 := .a 2
  let Y : QuaternionGroup 3 := .xa 0
  obtain ⟨f, fx, fy⟩ := dyck₂ X Y (by decide) (by decide) (by decide)
  have sur : Function.Surjective f := by
    intro q
    obtain ⟨i,j,eq⟩ := (by decide : ∀ q : QuaternionGroup 3,
      ∃ i : Fin 3, ∃ j : Fin 4, X^i.val*Y^j.val = q) q
    exact ⟨x^i.val*y^j.val, by rw [map_mul,map_pow,map_pow,fx,fy,eq]⟩
  have size : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card,QuaternionGroup.card]
  have eq := bound.antisymm (size ▸ Nat.card_le_card_of_surjective _ sur)
  exact ⟨eq,⟨MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨sur,eq.trans size.symm⟩)⟩⟩


/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. z3-by-z4, apply the presentation to the two generators. -/
private theorem presentedRow : Nonempty (C 3 ⋊[byFour 1] C 4 ≃* QuaternionGroup 3) := by
  let X : C 3 ⋊[byFour 1] C 4 := SemidirectProduct.inl g
  let Y : C 3 ⋊[byFour 1] C 4 := SemidirectProduct.inr t
  have hx : X^3 = 1 := by unfold X; rw [← map_pow, show g^3 = 1 by decide, map_one]
  have hy : Y^4 = 1 := by unfold Y; rw [← map_pow, show t^4 = 1 by decide, map_one]
  -- Mathlib SemidirectProduct.inl_aut is the conjugation rule.
  have conj : Y*X*Y⁻¹ = X^2 := by
    unfold X Y
    rw [← map_inv, ← SemidirectProduct.inl_aut, ← map_pow, show byFour 1 t g = g^2 by decide]
  have generate (p : C 3 ⋊[byFour 1] C 4) :
      X^p.left.toAdd.val*Y^p.right.toAdd.val = p := by
    unfold X Y
    rw [← map_pow SemidirectProduct.inl, ← map_pow SemidirectProduct.inr, cyclic, cyclic, SemidirectProduct.inl_left_mul_inr_right]
  obtain ⟨f,fx,fy⟩ := dyck₂ X Y hx hy conj
  have sur : Function.Surjective f := fun p =>
    ⟨(.of false : PresentedGroup rels₂)^p.left.toAdd.val * (.of true)^p.right.toAdd.val,
      by rw [map_mul,map_pow,map_pow,fx,fy,generate]⟩
  obtain ⟨size,⟨e⟩⟩ := dicPresentation
  have : Finite (PresentedGroup rels₂) := Finite.of_injective _ e.injective
  have same : Nat.card (PresentedGroup rels₂) = Nat.card (C 3 ⋊[byFour 1] C 4) := by
    rw [size,Nat.card_congr SemidirectProduct.equivProd]
    simp [Nat.card_eq_fintype_card]
  exact ⟨(MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨sur,same⟩)).symm.trans e⟩


/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. z3-by-v4. The sign bit vanishes on precisely the named kernel. -/
private theorem kernelLabel (i : V) (hi : i ≠ 1) (v : V) :
    byKlein i v = 1 ↔ v = 1 ∨ v = (i.2,i.1) := by
  have dot : i.1.toAdd*v.1.toAdd + i.2.toAdd*v.2.toAdd = 0 ↔
      v = 1 ∨ v = (i.2,i.1) := by revert v hi i; decide
  rw [← dot]
  constructor
  · intro h
    have e := DFunLike.congr_fun h g
    change (if i.1.toAdd*v.1.toAdd + i.2.toAdd*v.2.toAdd = 0 then g else g⁻¹) = g at e
    split at e
    · assumption
    · exact ((by decide : g⁻¹ ≠ g) e).elim
  · intro h
    apply MulEquiv.ext
    intro x
    change (if i.1.toAdd*v.1.toAdd + i.2.toAdd*v.2.toAdd = 0 then x else x⁻¹) = x
    rw [ite_eq_left h]

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product.
Construct the character directly from the two cosets, then identify its table index. -/
private theorem kernelCharacter (u : V) (hu : u ≠ 1) :
    ∃ χ : V →* MulAut (C 3), byKlein u.swap = χ ∧ ∀ v, χ v = 1 ↔ v = 1 ∨ v = u := by
  let inside (v : V) := v = 1 ∨ v = u
  let : DecidablePred inside := fun v => inferInstanceAs (Decidable (v = 1 ∨ v = u))
  -- The product lies inside exactly when both factors lie on the same side.
  have product (v w : V) : inside (v*w) ↔ (inside v ↔ inside w) := by
    unfold inside
    revert v w hu u
    decide
  let neg := MulEquiv.inv (C 3)
  have ne : neg ≠ 1 := fun h => (by decide : g⁻¹ ≠ g) (DFunLike.congr_fun h g)
  have square : neg * neg = 1 := MulEquiv.ext fun x => inv_inv x
  let χ : V →* MulAut (C 3) := {
    toFun := fun v => if inside v then 1 else neg
    map_one' := by simp [inside]
    map_mul' := by
      intro v w
      by_cases hv : inside v <;> by_cases hw : inside w <;> simp [product,hv,hw,square] }
  have ker (v : V) : χ v = 1 ↔ inside v := by
    change (if inside v then 1 else neg) = 1 ↔ _
    by_cases h : inside v <;> simp [h,ne]
  refine ⟨χ,MonoidHom.ext fun v => ?_,ker⟩
  have key : byKlein u.swap v = 1 ↔ χ v = 1 :=
    (kernelLabel u.swap (fun h => hu (congrArg Prod.swap h)) v).trans (ker v).symm
  by_cases hv : χ v = 1
  · exact (key.mpr hv).trans hv.symm
  exact ((signs _).resolve_left (mt key.mp hv)).trans ((signs _).resolve_left hv).symm

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. Mathlib Subgroup.card_ker_mul_card_of_surjective and the sign group. -/
private theorem fourKernels : Function.Bijective byKlein := by
  have trivial : byKlein 1 = 1 := by
    exact MonoidHom.ext fun v => MulEquiv.ext fun x => by
      change (if (0 : ZMod 2)*v.1.toAdd + 0*v.2.toAdd = 0 then x else x⁻¹) = x
      simp
  have swapNe (i : V) (h : i ≠ 1) : i.swap ≠ 1 := fun e => h (congrArg Prod.swap e)
  have nontriv (i : V) (hi : i ≠ 1) : byKlein i ≠ 1 := by
    obtain ⟨v,hv⟩ := (by decide : ∀ u : V, ∃ v : V, ¬ (v = 1 ∨ v = u)) i.swap
    exact fun e => hv ((kernelLabel i hi v).mp (DFunLike.congr_fun e v))
  constructor
  · intro i j eq
    by_cases hi : i = 1
    · subst i
      exact Eq.symm (Classical.byContradiction fun h => nontriv j h (eq.symm.trans trivial))
    by_cases hj : j = 1
    · subst j; exact (nontriv i hi (eq.trans trivial)).elim
    have e : byKlein j i.swap = 1 := eq ▸ (kernelLabel i hi _).mpr (Or.inr rfl)
    exact Prod.swap_injective (((kernelLabel j hj _).mp e).resolve_left (swapNe i hi))
  · intro f
    by_cases hf : f = 1
    · exact ⟨1,trivial.trans hf.symm⟩
    obtain ⟨w, hw⟩ : ∃ w, f w ≠ 1 := by
      by_contra! h
      exact hf (MonoidHom.ext h)
    have sur : Function.Surjective f := by
      intro u
      rcases signs u with rfl | rfl
      · exact ⟨1,map_one f⟩
      · exact ⟨w,(signs _).resolve_left hw⟩
    have size := Subgroup.card_ker_mul_card_of_surjective sur
    rw [IsCyclic.card_mulAut] at size
    have ker : Nat.card f.ker = 2 := by
      rw [show Nat.card (C 3) = 3 by simp [Nat.card_eq_fintype_card], show Nat.totient 3 = 2 by decide,
        show Nat.card V = 4 by simp [Nat.card_eq_fintype_card]] at size
      omega
    obtain ⟨u,hu,uniq⟩ := (Nat.card_eq_two_iff' 1).mp ker
    have ne : u.val ≠ 1 := fun e => hu (Subtype.ext e)
    obtain ⟨χ,table,character⟩ := kernelCharacter u.val ne
    refine ⟨u.val.swap,table.trans (MonoidHom.ext fun v => ?_)⟩
    have key : χ v = 1 ↔ f v = 1 := by
      rw [character]
      constructor
      · rintro (rfl|rfl)
        · exact map_one f
        · exact u.property
      · intro hv
        exact or_iff_not_imp_left.mpr fun h => congrArg Subtype.val
          (uniq ⟨v,hv⟩ fun e => h (congrArg Subtype.val e))
    by_cases hv : f v = 1
    · exact (key.mpr hv).trans hv.symm
    exact ((signs _).resolve_left (mt key.mp hv)).trans ((signs _).resolve_left hv).symm


/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. quoted result: grp.classification.dihedral-from-inverting-involution, part 1. -/
private theorem dihedralRecognition {n : ℕ} (hn : 3 ≤ n) (size : Nat.card N = 2*n)
    (r s : N) (hr : orderOf r = n) (hs : orderOf s = 2) (inv : s*r*s⁻¹ = r⁻¹) :
    Nonempty (N ≃* DihedralGroup n) := by
  let : NeZero n := ⟨by omega⟩
  have : Finite N := Nat.finite_of_card_ne_zero (by omega)
  let R (i : ZMod n) := r^i.val
  have add (i j) : R (i+j) = R i * R j := by
    unfold R
    rw [ZMod.val_add, ← pow_add]; simpa only [hr] using pow_mod_orderOf r (i.val+j.val)
  have sub (j i) : R (j-i) = (R i)⁻¹ * R j := by
    refine mul_left_cancel (show R i * R (j-i) = R i * ((R i)⁻¹ * R j) from ?_)
    rw [← add, add_sub_cancel, mul_inv_cancel_left]
  have flip (i) : R i * s = s * (R i)⁻¹ := by
    have e : s * R i * s⁻¹ = (R i)⁻¹ := by unfold R; rw [← conj_pow, inv, inv_pow]
    rw [← e, ← mul_assoc, ← mul_assoc, ← sq, ← hs, pow_orderOf_eq_one, one_mul]
    rw [show s⁻¹ = s from inv_eq_of_mul_eq_one_right (by rw [← sq]; exact (orderOf_dvd_iff_pow_eq_one.mp hs.dvd))]
  have inj : Function.Injective R := by
    intro i j e
    unfold R at e
    rw [pow_inj_mod,hr,Nat.mod_eq_of_lt (ZMod.val_lt i),Nat.mod_eq_of_lt (ZMod.val_lt j)] at e
    exact ZMod.val_injective n e
  have diff (i j) : R i ≠ s * R j := by
    intro eq
    have comm : Commute s r := by
      rw [show s = R i * (R j)⁻¹ by rw [eq,mul_inv_cancel_right]]
      exact ((Commute.refl r).pow_left _).mul_left ((Commute.refl r).pow_left _).inv_left
    rw [comm.eq, mul_inv_cancel_right] at inv
    have dvd := orderOf_dvd_of_pow_eq_one (show r^2 = 1 by rw [sq]; exact (congrArg (r * ·) inv).trans (mul_inv_cancel r) )
    rw [hr] at dvd
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  let f : DihedralGroup n → N
    | .r i => R i
    | .sr i => s * R i
  have mul : ∀ u v, f (u*v) = f u * f v := by
    rintro (i|i) (j|j) <;> simp only [DihedralGroup.r_mul_r,DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r,DihedralGroup.sr_mul_sr,f,add,sub]
    · rw [← mul_assoc (R i),flip,mul_assoc]
    · rw [mul_assoc]
    · rw [mul_assoc, ← mul_assoc (R i), flip, mul_assoc s (R i)⁻¹, ← mul_assoc s s, ← sq, ← hs,
        pow_orderOf_eq_one,one_mul]
  have inject : Function.Injective f := by
    rintro (i|i) (j|j) e
    · exact congrArg _ (inj e)
    · exact (diff i j e).elim
    · exact (diff j i e.symm).elim
    · exact congrArg _ (inj (mul_left_cancel (show s * R i = s * R j from e)))
  let F : DihedralGroup n →ₙ* N := ⟨f,mul⟩
  exact ⟨(MulEquiv.ofBijective F (inject.bijective_of_nat_card_le
    (by rw [size,Nat.card_eq_fintype_card,DihedralGroup.card]))).symm⟩


/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. z3-by-v4, generators from the kernel and its other coset. -/
private theorem invertedRow (i : V) (hi : i ≠ 1) :
    Nonempty (C 3 ⋊[byKlein i] V ≃* DihedralGroup 6) := by
  let u := i.swap
  have hu : u ≠ 1 := fun e => hi (congrArg Prod.swap e)
  obtain ⟨v,hv,vu⟩ := (by decide : ∀ w : V, ∃ v : V, v ≠ 1 ∧ v ≠ w) u
  have ku : byKlein i u = 1 := (kernelLabel i hi u).mpr (.inr rfl)
  have kv : byKlein i v = MulEquiv.inv (C 3) :=
    (signs _).resolve_left fun e => ((kernelLabel i hi v).mp e).elim hv vu
  let ρ : C 3 ⋊[byKlein i] V := ⟨g,u⟩
  let σ : C 3 ⋊[byKlein i] V := ⟨1,v⟩
  have square : ∀ w : V, w^2 = 1 := by decide
  have powers (k : ℕ) : ρ^k = ⟨g^k,u^k⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',ih]
      apply SemidirectProduct.ext
      · change g * byKlein i u (g^k) = g^(k+1)
        rw [ku,pow_succ']; rfl
      · exact (pow_succ' u k).symm
  have ord (k : ℕ) : ρ^k = 1 ↔ 3 ∣ k ∧ 2 ∣ k := by
    rw [powers]
    conv =>
      rhs
      rw [← show orderOf g = 3 from orderOf_eq_prime (by decide) (by decide),
        ← show orderOf u = 2 from orderOf_eq_prime (square _) hu,
        orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun e => ⟨congrArg SemidirectProduct.left e, congrArg SemidirectProduct.right e⟩,
      fun h => SemidirectProduct.ext h.1 h.2⟩
  have hr : orderOf ρ = 6 := (orderOf_eq_iff (by decide : 0 < 6)).mpr
    ⟨(ord 6).mpr (by decide),fun k hk pos => by rw [ne_eq,ord]; omega⟩
  have hs : orderOf σ = 2 := by
    change orderOf (SemidirectProduct.inr v : C 3 ⋊[byKlein i] V) = 2
    rw [orderOf_injective _ SemidirectProduct.inr_injective]
    exact orderOf_eq_prime (square _) hv
  have conj : σ * ρ * σ⁻¹ = ρ⁻¹ := by
    have si : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact (orderOf_dvd_iff_pow_eq_one.mp hs.dvd))
    have ri : ρ⁻¹ = ρ^5 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact (orderOf_dvd_iff_pow_eq_one.mp hr.dvd))
    rw [si,ri,powers]
    apply SemidirectProduct.ext
    · change 1 * byKlein i v g * byKlein i (v*u) 1 = g^5
      rw [kv,map_one (byKlein i (v*u)),mul_one,one_mul]
      decide
    · change v*u*v = u^5
      rw [mul_comm v u,mul_assoc,← sq,square,mul_one,show (5 : ℕ) = 2*2+1 by rfl,
        pow_add,pow_mul,square,one_mul,pow_one]
  refine dihedralRecognition (by decide) ?_ ρ σ hr hs conj
  rw [Nat.card_congr SemidirectProduct.equivProd]
  simp [Nat.card_eq_fintype_card]

set_option synthInstance.maxSize 1024

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. quoted result: grp.homs.aut-of-v4.
Faithfulness on the involutions and the six possible permutations, grouped by cycle type. -/
private theorem permutationsV (f : MulAut V) :
    f = 1 ∨ f = onKlein 1 g ∨ f = onKlein 2 g ∨ (f ≠ 1 ∧ f^2 = 1) := by
  have E : ⇑f = linear (f a) (f b) := funext (basis _)
  have casesV : ∀ x y : V, x ≠ 1 → y ≠ 1 → x ≠ y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a*b) ∨ (x = a*b ∧ y = a) ∨
      ((x ≠ a ∨ y ≠ b) ∧ ∀ z, linear x y (linear x y z) = z) := by decide
  rcases casesV (f a) (f b) (f.map_ne_one_iff.mpr (by decide)) (f.map_ne_one_iff.mpr (by decide))
      (f.injective.ne (by decide)) with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨ne,sqf⟩
  · left; apply MulEquiv.ext; rw [E,p,q]; decide
  · right; left; apply MulEquiv.ext; rw [E,p,q]; decide
  · right; right; left; apply MulEquiv.ext; rw [E,p,q]; decide
  · right; right; right
    refine ⟨fun h => by subst f; exact ne.elim (· rfl) (· rfl),?_⟩
    rw [sq]
    apply MulEquiv.ext
    intro z
    change f (f z) = z
    rw [E]
    exact sqf z

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. v4-by-z3. Exactly the identity and the two cycles have cube one. -/
private theorem threeCycles : Function.Bijective onKlein := by
  constructor
  · intro i j h
    have e := DFunLike.congr_fun (DFunLike.congr_fun h g) a
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e (by decide)
  · intro f
    have third : f g ^ 3 = 1 := by rw [← map_pow,show g^3 = 1 by decide,map_one]
    rcases permutationsV (f g) with h|h|h|⟨ne,sqf⟩
    · exact ⟨0,genExt ((show onKlein 0 g = 1 from MulEquiv.ext fun _ => rfl).trans h.symm)⟩
    · exact ⟨1,genExt h.symm⟩
    · exact ⟨2,genExt h.symm⟩
    · rw [pow_succ,sqf,one_mul] at third
      exact (ne third).elim

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. Mathlib SemidirectProduct.congr implements criterion (E). -/
private theorem reverseCycle :
    Nonempty (V ⋊[onKlein 1] C 3 ≃* V ⋊[onKlein 2] C 3) := by
  let β := MulEquiv.inv (C 3)
  have same : (onKlein 2).comp β.toMonoidHom = onKlein 1 := by
    apply genExt
    apply MulEquiv.ext
    change ∀ x, onKlein 2 g⁻¹ x = onKlein 1 g x
    decide
  refine ⟨SemidirectProduct.congr (MulEquiv.refl _) β (fun j => ?_)⟩
  exact (DFunLike.congr_fun same j).symm


/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. The cycle (123), numbered from zero. -/
private def cycle₃ : A :=
  ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.mpr (by decide)⟩

local notation "K₄" => alternatingGroup.kleinFour (Fin 4)
local notation "T₃" => Subgroup.zpowers cycle₃

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. quoted result: grp.products.s4-and-a4-split-over-klein-four.
Mathlib normal_kleinFour, kleinFour_isKleinFour and isComplement'_of_coprime. -/
private theorem internalSplit :
    (K₄).Normal ∧ IsKleinFour K₄ ∧ Nat.card T₃ = 3 ∧ (K₄).IsComplement' T₃ := by
  have four : Nat.card (Fin 4) = 4 := Nat.card_fin _
  have klein := alternatingGroup.kleinFour_isKleinFour four
  have three : Nat.card T₃ = 3 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  refine ⟨alternatingGroup.normal_kleinFour four,klein,three,Subgroup.isComplement'_of_coprime ?_ ?_⟩
  · rw [klein.card_four,three,nat_card_alternatingGroup,four]; decide
  · rw [klein.card_four,three]; decide

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. quoted result: grp.classification.order-4, noncyclic case.
Use Mathlib IsKleinFour.nonempty_mulEquiv after proving exponent two. -/
private theorem kleinModel {G : Type*} [Group G] (size : Nat.card G = 4) (nc : ¬ IsCyclic G) :
    Nonempty (G ≃* V) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have exp : Monoid.exponent G = 2 := by
    apply (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr
    intro x hx
    have d := orderOf_dvd_natCard x
    rw [size] at d
    have ne : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
    have small : orderOf x ≠ 4 := by
      intro eq
      apply nc
      exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,Subgroup.eq_top_of_card_eq _
        (by rw [Nat.card_zpowers,eq,size])⟩
    obtain ⟨k,hk⟩ := d
    have le : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) ⟨k,hk⟩
    interval_cases orderOf x <;> omega
  have : IsKleinFour G := ⟨size,exp⟩
  obtain ⟨e⟩ : Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2)) :=
    IsKleinFour.nonempty_mulEquiv
  exact ⟨e.trans (MulEquiv.prodMultiplicative _ _)⟩

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. v4-by-z3. Transport the internal conjugation action to the models. -/
private theorem alternatingRows (listing : Function.Bijective onKlein) :
    ∀ i : Fin 3, i ≠ 0 → Nonempty (V ⋊[onKlein i] C 3 ≃* A) := by
  obtain ⟨rev⟩ := reverseCycle
  obtain ⟨normal,klein,size,split⟩ := internalSplit
  let κ : T₃ →* MulAut K₄ := (K₄).normalizerMonoidHom.comp
    (Subgroup.inclusion ((K₄).normalizer_eq_top ▸ le_top))
  -- Mathlib SemidirectProduct.mulEquivSubgroup is internal multiplication.
  let internal : K₄ ⋊[κ] T₃ ≃* A := SemidirectProduct.mulEquivSubgroup split
  let p : A := ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.mpr (by decide)⟩
  let q : A := ⟨swap 1 2 * swap 0 3, Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hp : p ∈ K₄ := by
    apply Subgroup.subset_closure
    exact (alternatingGroup.mem_kleinFour_of_order_two_pow (Nat.card_fin 4)
      p.property (n := 1) (orderOf_dvd_of_pow_eq_one (by decide))).resolve_left
        (fun h => (by decide : p.val ≠ 1) (Perm.cycleType_eq_zero.mp h))
  let c : T₃ := ⟨cycle₃,Subgroup.mem_zpowers _⟩
  let d : K₄ := ⟨p,hp⟩
  have moved : κ c d ≠ d := by
    have conjugate : cycle₃ * p * cycle₃⁻¹ = q := by decide
    exact fun h => (by decide : q ≠ p) (conjugate.symm.trans (congrArg Subtype.val h))
  obtain ⟨α⟩ := kleinModel klein.card_four IsKleinFour.not_isCyclic
  have gen : ∀ x, x ∈ Subgroup.zpowers c := by
    intro x
    obtain ⟨j,hj⟩ := x.property
    exact ⟨j,Subtype.ext hj⟩
  let β := (zmodMulEquivOfGenerator gen size).symm
  let ψ := (MulAut.congr α).toMonoidHom.comp (κ.comp β.symm.toMonoidHom)
  let relabel : K₄ ⋊[κ] T₃ ≃* V ⋊[ψ] C 3 := SemidirectProduct.congr' α β
  have nonzero : ψ ≠ onKlein 0 := by
    intro h
    apply moved
    apply α.injective
    have eq := DFunLike.congr_fun (DFunLike.congr_fun h (β c)) (α d)
    have id0 : ∀ j x, onKlein 0 j x = x := by
      intro j x
      change rotate^[0 * j.toAdd.val] x = x
      simp
    rw [id0] at eq
    simpa [ψ] using eq
  obtain ⟨j,hj⟩ := listing.2 ψ
  have iso : Nonempty (V ⋊[onKlein j] C 3 ≃* A) := by
    rw [hj]
    exact ⟨relabel.symm.trans internal⟩
  have both : Nonempty (V ⋊[onKlein 1] C 3 ≃* A) ∧ Nonempty (V ⋊[onKlein 2] C 3 ≃* A) := by
    fin_cases j
    · exact (nonzero hj.symm).elim
    · obtain ⟨e⟩ := iso; exact ⟨⟨e⟩,⟨rev.symm.trans e⟩⟩
    · obtain ⟨e⟩ := iso; exact ⟨⟨rev.trans e⟩,⟨e⟩⟩
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · exact both.1
  · exact both.2


/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. Membership in the list, whose pairwise distinctness gives uniqueness. -/
def Listed (G : Type*) [Group G] : Prop :=
  Nonempty (G ≃* C 12) ∨ Nonempty (G ≃* C 6 × C 2) ∨ Nonempty (G ≃* DihedralGroup 6) ∨
    Nonempty (G ≃* QuaternionGroup 3) ∨ Nonempty (G ≃* A)

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. Mathlib zmodMulEquivOfGenerator, cyclic classification. -/
private theorem cyclicModel {G : Type*} [Group G] {n : ℕ} (size : Nat.card G = n)
    (cyc : IsCyclic G) : Nonempty (G ≃* C n) :=
  ⟨(zmodMulEquivOfGenerator cyc.exists_generator.choose_spec size).symm⟩

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. grp.cosets.prime-order-cyclic and cyclic classification. -/
private theorem modelThree {G : Type*} [Group G] (size : Nat.card G = 3) :
    Nonempty (G ≃* C 3) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  exact cyclicModel size (Cosets.Lagrange.primeOrderBySubgroupDivisors 3 Nat.prime_three size).2.2

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. quoted result: grp.classification.order-4. -/
private theorem modelFour {G : Type*} [Group G] (size : Nat.card G = 4) :
    Nonempty (G ≃* C 4) ∨ Nonempty (G ≃* V) := by
  by_cases h : IsCyclic G
  · exact .inl (cyclicModel size h)
  · exact .inr (kleinModel size h)

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. Mathlib SemidirectProduct.congr' transports the action to the model factors. -/
private theorem transportRow {G L : Type*} [Group G] [Group L] (φ : L →* MulAut G)
    (α : G ≃* N) (β : L ≃* H) {I : Type} {p : I → H →* MulAut N}
    (listing : Function.Surjective p) (rows : ∀ i, Listed (N ⋊[p i] H)) :
    Listed (G ⋊[φ] L) := by
  let ψ := (MulAut.congr α).toMonoidHom.comp (φ.comp β.symm.toMonoidHom)
  let e : G ⋊[φ] L ≃* N ⋊[ψ] H := SemidirectProduct.congr' α β
  obtain ⟨i,hi⟩ := listing ψ
  have h : Listed (N ⋊[ψ] H) := hi ▸ rows i
  rcases h with f | f | f | f | f
  · exact .inl (f.map e.trans)
  · exact .inr (.inl (f.map e.trans))
  · exact .inr (.inr (.inl (f.map e.trans)))
  · exact .inr (.inr (.inr (.inl (f.map e.trans))))
  · exact .inr (.inr (.inr (.inr (f.map e.trans))))

/-- grp.products.semidirect-products-of-order-12.proof-list-the-actions-and-name-each-product. The seven rows, ten actions, pairwise separation and arbitrary factors. -/
theorem listTheActionsAndNameEachProduct :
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
    PairwiseDistinct ∧
    (Nat.card (C 4 →* MulAut (C 3)) + Nat.card (V →* MulAut (C 3)) +
      Nat.card (C 3 →* MulAut (C 4)) + Nat.card (C 3 →* MulAut V) = 10) ∧
    (∀ {G L : Type*} [Group G] [Group L], (Nat.card G = 3 ∧ Nat.card L = 4) ∨
      (Nat.card G = 4 ∧ Nat.card L = 3) → ∀ φ : L →* MulAut G, Listed (G ⋊[φ] L)) := by
  -- trivial
  obtain ⟨r₁,r₃,r₅,r₆⟩ := trivialRows
  -- z3-by-z4
  have f₁ := twoSigns
  have r₂ := presentedRow
  -- z3-by-v4
  have f₂ := fourKernels
  have r₄ := invertedRow
  -- z4-by-z3
  have f₃ := onlyTrivial
  -- v4-by-z3 (core): alternatingRows uses reverseCycle and internalSplit.
  have f₄ := threeCycles
  have r₇ := alternatingRows f₄
  -- count: the four bijections count the actions. Quoted result
  -- grp.classification.order-12-five-distinct is supplied by distinct.
  have sizes : Nat.card (C 4 →* MulAut (C 3)) = 2 ∧ Nat.card (V →* MulAut (C 3)) = 4 ∧
      Nat.card (C 3 →* MulAut (C 4)) = 1 ∧ Nat.card (C 3 →* MulAut V) = 3 := by
    rw [← Nat.card_congr (Equiv.ofBijective _ f₁), ← Nat.card_congr (Equiv.ofBijective _ f₂),
      ← Nat.card_congr (Equiv.ofBijective _ f₃), ← Nat.card_congr (Equiv.ofBijective _ f₄)]
    simp [Nat.card_eq_fintype_card]
  have labels : Labels := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro j x
      change (if 0 * j.toAdd.val % 2 = 0 then x else x⁻¹) = x
      simp
    · intro x; rfl
    · intro v x
      change (if (0 : ZMod 2)*v.1.toAdd + 0*v.2.toAdd = 0 then x else x⁻¹) = x
      simp
    · intro i hi v
      rw [← kernelLabel i hi v]
      exact ⟨fun h => MulEquiv.ext fun x => h x,fun h x => DFunLike.congr_fun h x⟩
    · intro j x
      change rotate^[0 * j.toAdd.val] x = x
      simp
    · decide
    · decide
  refine ⟨⟨f₁,f₂,f₃,f₄⟩, labels,sizes,r₁,r₂,r₃,r₄,r₅,r₆,r₇,distinct,?_,?_⟩
  · rw [sizes.1,sizes.2.1,sizes.2.2.1,sizes.2.2.2]
  -- arbitrary-factors
  intro G L _ _ orders φ
  rcases orders with ⟨ng,nl⟩|⟨ng,nl⟩
  · obtain ⟨α⟩ := modelThree ng
    rcases modelFour nl with β | β
    · apply transportRow φ α β.some f₁.2
      intro i
      fin_cases i
      · exact .inl r₁
      · exact .inr (.inr (.inr (.inl r₂)))
    · apply transportRow φ α β.some f₂.2
      intro i
      by_cases h : i = 1
      · subst i; exact .inr (.inl r₃)
      · exact .inr (.inr (.inl (r₄ i h)))
  · obtain ⟨β⟩ := modelThree nl
    rcases modelFour ng with α | α
    · exact transportRow φ α.some β f₃.2 fun _ => .inl r₅
    · apply transportRow φ α.some β f₄.2
      intro i
      by_cases h : i = 0
      · subst i; exact .inr (.inl r₆)
      · exact .inr (.inr (.inr (.inr (r₇ i h))))

end Arche.Lessons.Products.SemidirectOrderTwelve

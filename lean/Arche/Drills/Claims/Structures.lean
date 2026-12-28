import Arche.Lessons.First.W2Structures.IrreducibleGroups
import Arche.Lessons.First.W2Structures.Products
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/structures.yaml` assert.

Algebras, terms and congruences (`Alg`, `Term`, `Cong`) are those of `alg.universal.variety`: `abAlg G`
is an abelian group with `0`, `-`, `+`, and `latAlg L` is a lattice with its two operations. -/

namespace Arche.Drills.Claims.Structures

open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.OneClass
open Arche.Lessons.First.W2Structures.IrreducibleGroups
open Arche.Lessons.First.W2Structures.Products

universe s u

variable {σ : Signature.{s}}

/-! ### In how many ways does it come apart? -/

/-- Partners: the class of `a` for the first and the class of `b` for the second have exactly one
element in common, for all `a` and `b`. -/
def Partners {A : Alg.{s,u} σ} (α β : Cong A) : Prop :=
  ∀ a b, ∃! x, α.rel a x ∧ β.rel b x

/-- Assignment `two-ways-to-split`, question: if `α` and `β` are partners, then `A` is the product of the
two quotients, by the map that sends an element to its two classes; and partners are symmetric. -/
theorem partners_product {A : Alg.{s,u} σ} (α β : Cong A) :
    (Partners α β → IsIso (classes α β) ∧ ∀ a, classes α β a = (α.proj a, β.proj a)) ∧
      (Partners α β → Partners β α) := by
  refine ⟨fun h => ⟨(two_factors α β).2.2.2.mpr fun a c => ?_, fun _ => rfl⟩, fun h a b => ?_⟩
  · obtain ⟨x, hx, u⟩ := h a c
    exact ⟨x, ⟨hx.1, β.equiv.symm hx.2⟩, fun y hy => u y ⟨hy.1, β.equiv.symm hy.2⟩⟩
  · obtain ⟨x, hx, u⟩ := h b a
    exact ⟨x, hx.symm, fun y hy => u y hy.symm⟩

/-- Assignment `two-ways-to-split`, question: equality and the relation that always holds are
congruences on every algebra, and they are partners. -/
theorem trivial_partners (A : Alg.{s,u} σ) :
    ∃ α β : Cong A, (∀ a b, α.rel a b ↔ a = b) ∧ (∀ a b, β.rel a b) ∧ Partners α β :=
  ⟨eqCong A, ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
    fun _ _ _ _ => trivial⟩, fun _ _ => Iff.rfl, fun _ _ => trivial,
    fun a _ => ⟨a, ⟨rfl, trivial⟩, fun _ h => Eq.symm h.1⟩⟩

/-- The group `ℤ/2 × ℤ/2`. -/
abbrev V : Type := ZMod 2 × ZMod 2

/-- The members of the five subgroups of `V`. -/
def Mem : Fin 5 → V → Prop
  | 0, v => v = 0
  | 1, v => v.2 = 0
  | 2, v => v.1 = 0
  | 3, v => v.1 = v.2
  | 4, _ => True

instance : ∀ i, DecidablePred (Mem i)
  | 0, v => inferInstanceAs (Decidable (v = 0))
  | 1, v => inferInstanceAs (Decidable (v.2 = 0))
  | 2, v => inferInstanceAs (Decidable (v.1 = 0))
  | 3, v => inferInstanceAs (Decidable (v.1 = v.2))
  | 4, _ => inferInstanceAs (Decidable True)

/-- The five subgroups of `V`. -/
def sub (i : Fin 5) : AddSubgroup V where
  carrier := {v | Mem i v}
  zero_mem' := (by decide : ∀ i, Mem i 0) i
  add_mem' {u v} := (by decide : ∀ i u v, Mem i u → Mem i v → Mem i (u + v)) i u v
  neg_mem' {u} := (by decide : ∀ i u, Mem i u → Mem i (-u)) i u

/-- The five congruences on `V`. -/
def cg (i : Fin 5) : Cong (abAlg V) := congSubgroup.symm (sub i)

lemma cg_rel (i : Fin 5) (a b : V) : (cg i).rel a b ↔ Mem i (a - b) := Iff.rfl

lemma cg_surjective (α : Cong (abAlg V)) : ∃ i, cg i = α := by
  classical
  obtain ⟨i, hi⟩ := (by decide : ∀ P : V → Bool, P 0 = true →
      (∀ u v, P u = true → P v = true → P (u + v) = true) → ∃ i, ∀ v, Mem i v ↔ P v = true)
    (fun v => decide (v ∈ congSubgroup α)) (decide_eq_true (congSubgroup α).zero_mem)
    fun u v hu hv => decide_eq_true
      ((congSubgroup α).add_mem (of_decide_eq_true hu) (of_decide_eq_true hv))
  refine ⟨i, congSubgroup.injective ?_⟩
  rw [cg, OrderIso.apply_symm_apply]
  exact AddSubgroup.ext fun v => (hi v).trans decide_eq_true_iff

lemma cg_injective : Function.Injective cg := by
  intro i j h
  have e : ∀ v, Mem i v ↔ Mem j v := fun v => by
    have := (cg_rel i v 0).symm.trans ((by rw [h] : (cg i).rel v (0 : V) ↔ (cg j).rel v (0 : V)).trans
      (cg_rel j v 0))
    rwa [sub_zero] at this
  revert i j
  exact fun i j _ => (by decide : ∀ i j, (∀ v, Mem i v ↔ Mem j v) → i = j) i j

/-- The number of classes. -/
lemma cg_card (i : Fin 5) : Nat.card (cg i).quotient = 2 ↔ i ∈ ({1, 2, 3} : Finset (Fin 5)) := by
  let S (i : Fin 5) : Setoid V := ⟨fun a b => Mem i (a - b), (cg i).equiv⟩
  let _ (i : Fin 5) : DecidableRel (S i).r := fun a b => inferInstanceAs (Decidable (Mem i (a - b)))
  change Nat.card (Quotient (S i)) = 2 ↔ _
  rw [Nat.card_eq_fintype_card]
  revert i
  decide

lemma partners_cg (i j : Fin 5) : Partners (cg i) (cg j) ↔
    ∀ a b : V, ∃ x, (Mem i (a - x) ∧ Mem j (b - x)) ∧ ∀ y, Mem i (a - y) ∧ Mem j (b - y) → y = x :=
  Iff.rfl

/-- Assignment `two-ways-to-split`, note: on `ℤ/2 × ℤ/2` there are three congruences with two classes, and
each of them has exactly two partners. -/
theorem four_group_partners :
    {α : Cong (abAlg V) | Nat.card α.quotient = 2}.ncard = 3 ∧
      ∀ α : Cong (abAlg V), Nat.card α.quotient = 2 → {β | Partners α β}.ncard = 2 := by
  have im (p : Cong (abAlg V) → Prop) (S : Finset (Fin 5)) (h : ∀ i, p (cg i) ↔ i ∈ S) :
      {α | p α}.ncard = S.card := by
    have : {α | p α} = cg '' S := by
      ext α
      obtain ⟨i, rfl⟩ := cg_surjective α
      exact (h i).trans (cg_injective.mem_set_image (s := (S : Set (Fin 5)))).symm
    rw [this, Set.ncard_image_of_injective _ cg_injective, Set.ncard_coe_finset]
  refine ⟨im _ {1, 2, 3} cg_card, fun α hα => ?_⟩
  obtain ⟨i, rfl⟩ := cg_surjective α
  rw [cg_card] at hα
  rw [im _ (({1, 2, 3} : Finset (Fin 5)).erase i) fun j => ?_]
  · revert i; decide
  · rw [partners_cg]
    revert i j
    decide

section lattice
variable {L : Type u} [Lattice L]

lemma rel_inf (α : Cong (latAlg L)) {a a' b b' : L} (h : α.rel a a') (k : α.rel b b') :
    α.rel (a ⊓ b : L) (a' ⊓ b' : L) :=
  α.respects LatSym.meet ![a, b] ![a', b'] (Fin.forall_fin_two.mpr ⟨h, k⟩)

lemma rel_sup (α : Cong (latAlg L)) {a a' b b' : L} (h : α.rel a a') (k : α.rel b b') :
    α.rel (a ⊔ b : L) (a' ⊔ b' : L) :=
  α.respects LatSym.join ![a, b] ![a', b'] (Fin.forall_fin_two.mpr ⟨h, k⟩)

/-- Assignment `two-ways-to-split`, note, the step of the proof: if `β` and `γ` are partners of `α`, if
`x β y` with `x ≤ y` and `x α z γ y`, then `z' = (z ⊔ x) ⊓ y` lies between `x` and `y` and is related to
`x` by `α` and by `β`. Hence `z' = x`, and `x γ y`. -/
theorem lattice_step (α β γ : Cong (latAlg L)) (h : Partners α β) (x y z : L) (hxy : x ≤ y)
    (hb : β.rel x y) (ha : α.rel x z) (hc : γ.rel z y) :
    (x ≤ (z ⊔ x) ⊓ y ∧ (z ⊔ x) ⊓ y ≤ y) ∧
      (α.rel x ((z ⊔ x) ⊓ y : L) ∧ β.rel x ((z ⊔ x) ⊓ y : L)) ∧ (z ⊔ x) ⊓ y = x ∧ γ.rel x y := by
  have h1 : x ≤ (z ⊔ x) ⊓ y := le_inf le_sup_right hxy
  have h2 : α.rel x ((z ⊔ x) ⊓ y : L) := by
    have := rel_inf α (rel_sup α ha (α.equiv.refl x)) (α.equiv.refl y)
    rwa [sup_idem, inf_eq_left.mpr hxy] at this
  have h3 : β.rel x ((z ⊔ x) ⊓ y : L) := by
    have := rel_inf β (β.equiv.refl ((z ⊔ x) ⊓ y : L)) hb
    rwa [inf_eq_right.mpr h1, inf_assoc, inf_idem] at this
  have h4 : (z ⊔ x) ⊓ y = x := (h x x).unique ⟨h2, h3⟩ ⟨α.equiv.refl x, β.equiv.refl x⟩
  refine ⟨⟨h1, inf_le_right⟩, ⟨h2, h3⟩, h4, ?_⟩
  have := rel_inf γ (rel_sup γ hc (γ.equiv.refl x)) (γ.equiv.refl y)
  rwa [h4, sup_eq_left.mpr hxy, inf_idem] at this

lemma lattice_le (α β γ : Cong (latAlg L)) (h : Partners α β) (k : Partners α γ) (x y : L)
    (hb : β.rel x y) : γ.rel x y := by
  have hb' : β.rel (x ⊓ y : L) (x ⊔ y : L) := by
    have h1 := rel_inf β hb (β.equiv.refl y)
    have h2 := rel_sup β hb (β.equiv.refl y)
    rw [inf_idem] at h1
    rw [sup_idem] at h2
    exact β.equiv.trans h1 (β.equiv.symm h2)
  obtain ⟨z, hz, -⟩ := k (x ⊓ y : L) (x ⊔ y : L)
  have hc := (lattice_step α β γ h (x ⊓ y) (x ⊔ y) z (inf_le_left.trans le_sup_left) hb' hz.1
    (γ.equiv.symm hz.2)).2.2.2
  have h1 := rel_sup γ (γ.equiv.refl x) hc
  have h2 := rel_sup γ (γ.equiv.refl y) hc
  rw [sup_inf_self, ← sup_assoc, sup_idem] at h1
  rw [inf_comm, sup_inf_self, sup_comm x y, ← sup_assoc, sup_idem, sup_comm y x] at h2
  exact γ.equiv.trans h1 (γ.equiv.symm h2)

/-- Assignment `two-ways-to-split`, part 4 and note: on every lattice a congruence has at most one
partner. -/
theorem lattice_partner_unique (α β γ : Cong (latAlg L)) (h : Partners α β) (k : Partners α γ) :
    β = γ :=
  cong_ext fun x y => ⟨lattice_le α β γ h k x y, lattice_le α γ β k h x y⟩

end lattice

/-! ### One class is enough, without a group -/

/-- The symbols for the subsets of a set. -/
inductive SetSym | inter | union | compl

/-- Their numbers of places. -/
def setSig : Signature := ⟨SetSym, fun | .inter => 2 | .union => 2 | .compl => 1⟩

/-- All subsets of `X` with `∩`, `∪` and the complement. -/
def setAlg (X : Type u) : Alg.{0,u} setSig where
  carrier := Set X
  op
    | .inter, a => (show Set X from a (0 : Fin 2)) ∩ (show Set X from a (1 : Fin 2))
    | .union, a => (show Set X from a (0 : Fin 2)) ∪ (show Set X from a (1 : Fin 2))
    | .compl, a => (show Set X from a (0 : Fin 1))ᶜ

lemma set_rel_iff {X : Type u} (α : Cong (setAlg X)) (a b : Set X) :
    α.rel a b ↔ α.rel (a ∩ bᶜ : Set X) (∅ : Set X) ∧ α.rel (b ∩ aᶜ : Set X) (∅ : Set X) := by
  have inter {a a' b b' : Set X} (h : α.rel a a') (k : α.rel b b') :
      α.rel (a ∩ b : Set X) (a' ∩ b' : Set X) :=
    α.respects SetSym.inter ![a, b] ![a', b'] (Fin.forall_fin_two.mpr ⟨h, k⟩)
  have union {a a' b b' : Set X} (h : α.rel a a') (k : α.rel b b') :
      α.rel (a ∪ b : Set X) (a' ∪ b' : Set X) :=
    α.respects SetSym.union ![a, b] ![a', b'] (Fin.forall_fin_two.mpr ⟨h, k⟩)
  have diff {a b : Set X} (h : α.rel a b) : α.rel (a ∩ bᶜ : Set X) (∅ : Set X) := by
    have := inter h (α.equiv.refl (bᶜ : Set X))
    rwa [Set.inter_compl_self] at this
  have back {a b : Set X} (h : α.rel (a ∩ bᶜ : Set X) (∅ : Set X)) : α.rel a (a ∩ b : Set X) := by
    have := union h (α.equiv.refl (a ∩ b : Set X))
    rwa [Set.empty_union, ← Set.inter_union_distrib_left, Set.compl_union_self, Set.inter_univ] at this
  refine ⟨fun h => ⟨diff h, diff (α.equiv.symm h)⟩, fun ⟨h, k⟩ => ?_⟩
  have k' := back k
  rw [Set.inter_comm] at k'
  exact α.equiv.trans (back h) (α.equiv.symm k')

/-- Assignment `one-class-without-group`, part 1: a congruence on the algebra of all subsets of a set, with
`∩`, `∪` and the complement, is known from the class of the empty set. -/
theorem subsets_one_class (X : Type u) (α β : Cong (setAlg X))
    (h : {a : Set X | α.rel a (∅ : Set X)} = {a : Set X | β.rel a (∅ : Set X)}) : α = β := by
  have h' (a : Set X) : α.rel a (∅ : Set X) ↔ β.rel a (∅ : Set X) := Set.ext_iff.mp h a
  exact cong_ext fun a b => (set_rel_iff α a b).trans
    ((and_congr (h' _) (h' _)).trans (set_rel_iff β a b).symm)

/-- The operation with two places that a term in `x`, `y` and the element `z` gives. -/
def op2 (A : Alg.{s,u} σ) (z : A) (t : Term σ (Fin 3)) (x y : A) : A := value ![x, y, z] t

/-- Every operation of the algebra that has two places is of this form. -/
theorem op2_symbol (A : Alg.{s,u} σ) (z : A) (c : σ.Sym) (h : σ.places c = 2) :
    ∃ t, ∀ x y, op2 A z t x y = A.op c fun i => ![x, y] (Fin.cast h i) := by
  refine ⟨.app c fun i => .var (Fin.castSucc (Fin.cast h i)), fun x y => ?_⟩
  refine congrArg (A.op c) (funext fun i => ?_)
  change ![x, y, z] (Fin.castSucc (Fin.cast h i)) = _
  generalize Fin.cast h i = j
  fin_cases j <;> rfl

/-- The two equations of part 2, with `d` and `r` composed from the operations of `A` and the element `z`,
which is the `0` of the text: `d(x, x) = 0` and `r(d(x, y), y) = x`. -/
def Equations (A : Alg.{s,u} σ) (z : A) (d r : Term σ (Fin 3)) : Prop :=
  (∀ x, op2 A z d x x = z) ∧ ∀ x y, op2 A z r (op2 A z d x y) y = x

lemma op2_rel {A : Alg.{s,u} σ} (α : Cong A) (z : A) (t : Term σ (Fin 3)) {x x' y y' : A}
    (h : α.rel x x') (k : α.rel y y') : α.rel (op2 A z t x y) (op2 A z t x' y') := by
  unfold op2
  induction t with
  | var i =>
    fin_cases i
    · exact h
    · exact k
    · exact α.equiv.refl z
  | app c t ih => exact α.respects c _ _ ih

lemma rel_iff_d {A : Alg.{s,u} σ} {z : A} {d r : Term σ (Fin 3)} (e : Equations A z d r) (α : Cong A)
    (x y : A) : α.rel x y ↔ α.rel (op2 A z d x y) z := by
  constructor
  · intro h
    have := op2_rel α z d h (α.equiv.refl y)
    rwa [e.1] at this
  · intro h
    have h' : α.rel (op2 A z d x y) (op2 A z d y y) := by rwa [e.1]
    have := op2_rel α z r h' (α.equiv.refl y)
    rwa [e.2, e.2] at this

/-- Assignment `one-class-without-group`, part 2: with `d(x, x) = 0` and `r(d(x, y), y) = x` a congruence is
known from the class of `0`. -/
theorem known_from_zero (A : Alg.{s,u} σ) (z : A) (d r : Term σ (Fin 3)) (e : Equations A z d r)
    (α β : Cong A) (h : {x | α.rel x z} = {x | β.rel x z}) : α = β :=
  cong_ext fun x y => by
    rw [rel_iff_d e α, rel_iff_d e β]
    exact Set.ext_iff.mp h (op2 A z d x y)

/-- Assignment `one-class-without-group`, part 2: in a group, with the neutral element for `0`, one may take
`d(x, y) = x y⁻¹` and `r(x, y) = x y`. -/
theorem in_a_group (G : Type u) [Group G] :
    (∀ x : G, x * x⁻¹ = 1) ∧ ∀ x y : G, x * y⁻¹ * y = x :=
  ⟨mul_inv_cancel, inv_mul_cancel_right⟩

/-- Assignment `one-class-without-group`, part 4: `x ↦ d(x, y)` maps the class of `y` one to one into the
class of `0`. In a finite algebra any two classes have equally many elements. -/
theorem class_sizes (A : Alg.{s,u} σ) (z : A) (d r : Term σ (Fin 3)) (e : Equations A z d r)
    (α : Cong A) :
    (∀ y, Set.MapsTo (fun x => op2 A z d x y) {x | α.rel x y} {x | α.rel x z} ∧
      Set.InjOn (fun x => op2 A z d x y) {x | α.rel x y}) ∧
    (Finite A → ∀ y y', {x | α.rel x y}.ncard = {x | α.rel x y'}.ncard) := by
  have inj (y : A) : Function.Injective fun x => op2 A z d x y := fun x x' h => by
    have := congrArg (fun t => op2 A z r t y) h
    simpa only [e.2] using this
  refine ⟨fun y => ⟨fun x hx => (rel_iff_d e α x y).mp hx, (inj y).injOn⟩, fun hA y y' => ?_⟩
  have key (y : A) : {x | α.rel x y}.ncard = {x | α.rel x z}.ncard := by
    rw [← Set.ncard_image_of_injective _ (inj y)]
    congr 1
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (rel_iff_d e α x y).mp hx
    · intro hw
      obtain ⟨x, rfl⟩ := Finite.surjective_of_injective (inj y) w
      exact ⟨x, (rel_iff_d e α x y).mpr hw, rfl⟩
  rw [key y, key y']

/-- One symbol with one place. -/
def stepSig : Signature := ⟨Unit, fun _ => 1⟩

/-- A circle of four elements with the key "one step". -/
def circle : Alg.{0,0} stepSig := ⟨ZMod 4, fun _ a => (show ZMod 4 from a (0 : Fin 1)) + 1⟩

/-- Equality, "an even number of steps apart", and the relation that always holds. -/
def circleCong (i : Fin 3) : Cong circle where
  rel := fun a b : ZMod 4 => ![(1 : ZMod 4), 2, 0] i * (a - b) = 0
  equiv := ⟨fun a : ZMod 4 => by simp,
    fun {a b : ZMod 4} h => by rw [← neg_sub, mul_neg, h, neg_zero],
    fun {a b c : ZMod 4} h k => by rw [← sub_add_sub_cancel a b c, mul_add, h, k, add_zero]⟩
  respects _ a b h := by
    have h0 := h (0 : Fin 1)
    change _ * ((show ZMod 4 from a (0 : Fin 1)) + 1 - ((show ZMod 4 from b (0 : Fin 1)) + 1)) = 0
    rwa [add_sub_add_right_eq_sub]

lemma circle_step (α : Cong circle) (a b : ZMod 4) (h : α.rel a b) (n : ℕ) :
    α.rel (a + n : ZMod 4) (b + n : ZMod 4) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := α.respects () (fun _ => (a + n : ZMod 4)) (fun _ => (b + n : ZMod 4)) fun _ => ih
    have e (c : ZMod 4) : c + ((n + 1 : ℕ) : ZMod 4) = c + n + 1 := by push_cast; ring
    rw [e, e]
    exact this

lemma circle_zero (α : Cong circle) (a b : ZMod 4) : α.rel a b ↔ α.rel (a - b : ZMod 4) (0 : ZMod 4) := by
  constructor
  · intro h
    have := circle_step α a b h (-b).val
    rwa [ZMod.natCast_zmod_val, add_neg_cancel, ← sub_eq_add_neg] at this
  · intro h
    have := circle_step α _ _ h b.val
    rwa [ZMod.natCast_zmod_val, sub_add_cancel, zero_add] at this

lemma circle_known (α β : Cong circle)
    (h : {x : ZMod 4 | α.rel x (0 : ZMod 4)} = {x : ZMod 4 | β.rel x (0 : ZMod 4)}) : α = β :=
  cong_ext fun (a b : ZMod 4) => (circle_zero α a b).trans
    ((Set.ext_iff.mp h (a - b : ZMod 4)).trans (circle_zero β a b).symm)

lemma circle_all (α : Cong circle) : ∃ i, circleCong i = α := by
  classical
  obtain ⟨i, hi⟩ := (by decide : ∀ P : ZMod 4 → Bool, P 0 = true →
      (∀ a b, P (a - b) = true → P b = true → P a = true) →
      ∃ i : Fin 3, ∀ a, ![(1 : ZMod 4), 2, 0] i * (a - 0) = 0 ↔ P a = true)
    (fun a => decide (α.rel a (0 : ZMod 4))) (decide_eq_true (α.equiv.refl _))
    fun a b h k => decide_eq_true (α.equiv.trans ((circle_zero α a b).mpr (of_decide_eq_true h))
      (of_decide_eq_true k))
  exact ⟨i, circle_known _ _ (Set.ext fun a => (hi a).trans decide_eq_true_iff)⟩

lemma circleCong_injective : Function.Injective circleCong := by
  intro i j h
  have e : ∀ a b : ZMod 4, ![(1 : ZMod 4), 2, 0] i * (a - b) = 0 ↔ ![(1 : ZMod 4), 2, 0] j * (a - b) = 0 :=
    fun a b => by
      change (circleCong i).rel a b ↔ (circleCong j).rel a b
      rw [h]
  clear h
  revert i j
  decide

/-- A composed operation on the circle looks only at one of its places. -/
lemma circle_term (t : Term stepSig (Fin 3)) :
    ∃ (i : Fin 3) (n : ZMod 4), ∀ v : Fin 3 → ZMod 4, value (A := circle) v t = (v i + n : ZMod 4) := by
  induction t with
  | var i => exact ⟨i, 0, fun v => (add_zero (v i)).symm⟩
  | app c t ih =>
    obtain ⟨i, n, h⟩ := ih (0 : Fin 1)
    refine ⟨i, n + 1, fun v => ?_⟩
    change (show ZMod 4 from value (A := circle) v (t (0 : Fin 1))) + 1 = _
    rw [h, add_assoc]

/-- Assignment `one-class-without-group`, part 3: such an algebra exists. The circle of four elements with
the key "one step" has exactly three congruences, the class of `0` determines them, and no `d` and `r`
that are composed from the key and `0` satisfy the two equations of part 2. -/
theorem circle_example :
    Nat.card (Cong circle) = 3 ∧
    (∀ α β : Cong circle,
      {x : ZMod 4 | α.rel x (0 : ZMod 4)} = {x : ZMod 4 | β.rel x (0 : ZMod 4)} → α = β) ∧
    ¬ ∃ d r, Equations circle (0 : ZMod 4) d r := by
  refine ⟨?_, circle_known, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective circleCong ⟨circleCong_injective, circle_all⟩),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro ⟨d, r, h1, h2⟩
    obtain ⟨i, n, hd⟩ := circle_term d
    obtain ⟨j, m, hr⟩ := circle_term r
    have h1' : ∀ x : ZMod 4, ![x, x, 0] i + n = 0 := fun x => (hd _).symm.trans (h1 x)
    have h2' : ∀ x y : ZMod 4, ![![x, y, 0] i + n, y, 0] j + m = x := fun x y => by
      have e := hr ![op2 circle (0 : ZMod 4) d x y, y, 0]
      have e' : op2 circle (0 : ZMod 4) d x y = (![x, y, 0] i + n : ZMod 4) := hd _
      rw [e'] at e
      have e2 := h2 x y
      rw [e'] at e2
      exact e.symm.trans e2
    clear hd hr h1 h2
    revert i n j m
    decide

/-! ### An algebra with one key -/

/-- One symbol with three places. -/
def keySig : Signature := ⟨Unit, fun _ => 3⟩

/-- A set with one operation of three places. -/
def keyAlg {X : Type u} (m : X → X → X → X) : Alg.{0,u} keySig :=
  ⟨X, fun _ a => m (a (0 : Fin 3)) (a (1 : Fin 3)) (a (2 : Fin 3))⟩

/-- The majority on `{0, 1}`, with `false` for `0` and `true` for `1`. -/
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- Assignment `majority`, question: `maj a b c` is the value that occurs at least twice. -/
theorem maj_spec (a b c v : Bool) : maj a b c = v ↔ 2 ≤ [a, b, c].count v := by
  revert a b c v; decide

/-- The median of three real numbers. -/
noncomputable def med (x y z : ℝ) : ℝ := max (min x y) (min (max x y) z)

/-- Assignment `majority`, part 3: `med x y z` is the one that lies between the other two, in whatever order
the three are given. -/
theorem med_spec (a b c : ℝ) (h : a ≤ b) (k : b ≤ c) :
    med a b c = b ∧ med a c b = b ∧ med b a c = b ∧ med b c a = b ∧ med c a b = b ∧ med c b a = b := by
  have := h.trans k
  simp [med, *]

lemma cut_med (t x y z : ℝ) :
    decide (t ≤ med x y z) = maj (decide (t ≤ x)) (decide (t ≤ y)) (decide (t ≤ z)) := by
  rw [Bool.eq_iff_iff]
  simp only [maj, med, le_max_iff, le_min_iff, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
  tauto

/-- The real number `x` as the family of the answers to "is `t ≤ x`?". -/
noncomputable def cuts : Hom (keyAlg med) (prod fun _ : ℝ => keyAlg maj) where
  toFun := fun (x : ℝ) t => decide (t ≤ x)
  map_op _ a := funext fun t => cut_med t (a (0 : Fin 3)) (a (1 : Fin 3)) (a (2 : Fin 3))

/-- Assignment `majority`, part 3: the line with the median is isomorphic to a part (a subset closed under
the operation) of a product of copies of `{0, 1}` with the majority. -/
theorem line_in_product :
    ∃ (I : Type) (S : Subalg (prod fun _ : I => keyAlg maj)), Isomorphic (keyAlg med) S.alg := by
  refine ⟨ℝ, cuts.range, ⟨fun x => ⟨cuts x, x, rfl⟩, fun c a => Subtype.ext (cuts.map_op c a)⟩, ?_, ?_⟩
  · intro (x : ℝ) (y : ℝ) h
    have e : ∀ t : ℝ, t ≤ x ↔ t ≤ y := fun t =>
      decide_eq_decide.mp (congrFun (congrArg Subtype.val h) t)
    have g : x = y := le_antisymm ((e x).mp le_rfl) ((e y).mpr le_rfl)
    exact g
  · rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩

/-- Assignment `majority`, part 2: exactly six maps from `{0, 1}²` to `{0, 1}` respect the majority,
namely the two constant ones, the two coordinates, and the coordinates with `0` and `1` exchanged. -/
theorem six_maps (f : Bool × Bool → Bool) :
    (∀ x y z : Bool × Bool, f (maj x.1 y.1 z.1, maj x.2 y.2 z.2) = maj (f x) (f y) (f z)) ↔
      f ∈ ({fun _ => false, fun _ => true, Prod.fst, Prod.snd, fun p => !p.1, fun p => !p.2} :
        Finset (Bool × Bool → Bool)) := by
  revert f; decide

/-- The six maps are different. -/
theorem six_maps_card : ({fun _ => false, fun _ => true, Prod.fst, Prod.snd, fun p => !p.1,
    fun p => !p.2} : Finset (Bool × Bool → Bool)).card = 6 := by
  decide

end Arche.Drills.Claims.Structures

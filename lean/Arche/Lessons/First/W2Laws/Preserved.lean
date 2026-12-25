import Arche.Lessons.First.W2Structures.Products
import Arche.Lessons.First.W2Structures.Signatures

/-! # What the three constructions preserve

Identities pass to subalgebras, images and products (`alg.laws.preserved`), implications between
equations do not pass to images (`alg.laws.false-implications`). -/

namespace Arche.Lessons.First.W2Laws.Preserved
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Signatures
open Arche.Lessons.First.W2Structures.Products (projection)
universe s u v w x

variable {σ : Signature.{s}} {X : Type x}

/-- Step 1. The homomorphisms on the algebra of terms are the evaluations. -/
lemma holds_iff_hom (A : Alg.{s,u} σ) (t t' : Term σ X) :
    Holds A t t' ↔ ∀ h : Hom (T σ X) A, h t = h t' := by
  constructor
  · intro H h
    rw [evaluation_unique h t, evaluation_unique h t']
    exact H _
  · exact fun H a => H (evaluation a)

/-- The inclusion of a subalgebra is a homomorphism. -/
def inclusion {A : Alg.{s,u} σ} (U : Subalg A) : Hom U.alg A := ⟨Subtype.val, fun _ _ => rfl⟩

/-- Step 2. The value of a term is the same in the subalgebra and in the whole algebra. -/
lemma value_sub {A : Alg.{s,u} σ} (U : Subalg A) (a : X → U.alg) (t : Term σ X) :
    (value a t).1 = value (fun y => (a y).1) t := (inclusion U).map_value a t

/-- Step 2. Subalgebras. -/
lemma holds_sub {A : Alg.{s,u} σ} {t t' : Term σ X} (H : Holds A t t') (U : Subalg A) :
    Holds U.alg t t' := by
  intro a
  apply Subtype.ext
  rw [value_sub, value_sub]
  exact H _

/-- Step 3. Images: lift the values. -/
lemma holds_image {A : Alg.{s,u} σ} {B : Alg.{s,v} σ} {t t' : Term σ X} (H : Holds A t t')
    (f : Hom A B) (hf : Function.Surjective f) : Holds B t t' := by
  intro b
  choose a ha using fun y => hf (b y)
  obtain rfl : (fun y => f (a y)) = b := funext ha
  rw [← f.map_value, ← f.map_value, H a]

/-- Step 4. The component `i` of `t(a)` is `t(pᵢ a)`. -/
lemma value_prod {I : Type w} {A : I → Alg.{s,u} σ} (a : X → prod A) (t : Term σ X) (i : I) :
    (value a t : prod A) i = value (fun y => a y i) t := (projection A i).map_value a t

/-- Step 4. Products. -/
lemma holds_prod {I : Type w} {A : I → Alg.{s,u} σ} {t t' : Term σ X}
    (H : ∀ i, Holds (A i) t t') : Holds (prod A) t t' := by
  intro a
  funext i
  rw [value_prod, value_prod]
  exact H i _

/-- Step 4. If no factor is empty, the projections are surjective. -/
lemma projection_surjective {I : Type w} {A : I → Alg.{s,u} σ} (ne : ∀ i, Nonempty (A i)) (i : I) :
    Function.Surjective (projection A i) := by
  classical
  intro z
  let c : ∀ j, A j := fun j => Classical.choice (ne j)
  exact ⟨(Function.update c i z : ∀ j, A j), Function.update_self (β := fun j => A j) i z c⟩

/-- `alg.laws.preserved.proof`. (a) An identity holds in `A` exactly if every homomorphism
`T(X) → A` identifies its two sides; (b) identities pass to subalgebras and to images; (c) they
pass to products, and from a product without empty factors to the factors. -/
theorem preserved (t t' : Term σ X) :
    (∀ A : Alg.{s,u} σ, Holds A t t' ↔ ∀ h : Hom (T σ X) A, h t = h t') ∧
    (∀ A : Alg.{s,u} σ, Holds A t t' → (∀ U : Subalg A, Holds U.alg t t') ∧
      ∀ (B : Alg.{s,v} σ) (f : Hom A B), Function.Surjective f → Holds B t t') ∧
    ∀ (I : Type w) (A : I → Alg.{s,u} σ),
      ((∀ i, Holds (A i) t t') → Holds (prod A) t t') ∧
      ((∀ i, Nonempty (A i)) → Holds (prod A) t t' → ∀ i, Holds (A i) t t') :=
  ⟨fun A => holds_iff_hom A t t', fun _ H => ⟨holds_sub H, fun _ f hf => holds_image H f hf⟩,
    fun _ _ => ⟨holds_prod, fun ne H i => holds_image H _ (projection_surjective ne i)⟩⟩

/-- The remark: with an empty factor the product satisfies every identity over a nonempty set of
variables. -/
theorem empty_factor [Nonempty X] {I : Type w} {A : I → Alg.{s,u} σ} (i : I) (e : IsEmpty (A i))
    (t t' : Term σ X) : Holds (prod A) t t' :=
  fun a => (e.false (a (Classical.arbitrary X) i)).elim

/-! ## Implications between equations -/

/-- For each `a : X → A` with `p(a) = q(a)` also `t(a) = t'(a)`. -/
def Implication (A : Alg.{s,u} σ) (p q t t' : Term σ X) : Prop :=
  ∀ a : X → A, value a p = value a q → value a t = value a t'

/-- `ℕ` with `+` and `0`. -/
def natAlg : Alg.{0,0} monoidSig where
  carrier := ℕ
  op | .mul, a => (a (0 : Fin 2) + a (1 : Fin 2) : ℕ) | .one, _ => (0 : ℕ)

/-- `{0, 1}` with the maximum and `0`. -/
def maxAlg : Alg.{0,0} monoidSig where
  carrier := Fin 2
  op | .mul, a => (max (a (0 : Fin 2)) (a (1 : Fin 2)) : Fin 2) | .one, _ => (0 : Fin 2)

/-- The map with `0 ↦ 0` and `n ↦ 1` for `n ≥ 1`. -/
def sign (n : ℕ) : Fin 2 := if n = 0 then 0 else 1

/-- A sum of natural numbers is `0` exactly if both are `0`, so `sign` is a homomorphism. -/
lemma sign_add (m n : ℕ) : sign (m + n) = max (sign m) (sign n) := by
  unfold sign
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

def signHom : Hom natAlg maxAlg where
  toFun := sign
  map_op := by
    rintro (_ | _) a
    · exact sign_add _ _
    · rfl

lemma signHom_surjective : Function.Surjective signHom := by
  intro (b : Fin 2)
  match b with
  | 0 => exact ⟨(0 : ℕ), rfl⟩
  | 1 => exact ⟨(1 : ℕ), rfl⟩

/-- The term `xᵢ xⱼ` in the variables `x₀, x₁, x₂`. -/
def two (i j : Fin 3) : Term monoidSig (Fin 3) := .app .mul ![.var i, .var j]

/-- In `ℕ` one may cancel. -/
lemma nat_cancels : Implication natAlg (two 0 2) (two 1 2) (.var 0) (.var 1) := by
  intro a h
  exact Nat.add_right_cancel (show @Eq ℕ (@HAdd.hAdd ℕ ℕ ℕ _ (a 0) (a 2)) (@HAdd.hAdd ℕ ℕ ℕ _ (a 1) (a 2)) from h)

/-- In `{0, 1}` one may not: `x = 0`, `y = z = 1`. -/
lemma max_not_cancels : ¬ Implication maxAlg (two 0 2) (two 1 2) (.var 0) (.var 1) := fun h =>
  zero_ne_one (α := Fin 2) (h (![0, 1, 1] : Fin 3 → Fin 2) rfl)

/-- `alg.laws.false-implications.witness`. The claim that implications between equations pass to
images fails for cancellation, `ℕ` with `+` and the map onto `{0, 1}` with the maximum. The numbers
`0 + 1` and `1 + 1` are different and have equal images. -/
theorem false_implications :
    (Function.Surjective signHom ∧ signHom (0 : ℕ) = (0 : Fin 2) ∧
      (∀ n : ℕ, 1 ≤ n → signHom n = (1 : Fin 2)) ∧
      Implication natAlg (two 0 2) (two 1 2) (.var 0) (.var 1) ∧
      ¬ Implication maxAlg (two 0 2) (two 1 2) (.var 0) (.var 1) ∧
      (0 + 1 : ℕ) ≠ 1 + 1 ∧ signHom (0 + 1 : ℕ) = signHom (1 + 1 : ℕ)) ∧
    ¬ ∀ (σ : Signature.{0}) (X : Type) (p q t t' : Term σ X) (A B : Alg.{0,0} σ) (f : Hom A B),
      Function.Surjective f → Implication A p q t t' → Implication B p q t t' :=
  ⟨⟨signHom_surjective, rfl, fun _ hn => ite_eq_right (by omega), nat_cancels, max_not_cancels,
    by decide, rfl⟩,
    fun H => max_not_cancels (H _ _ _ _ _ _ _ _ signHom signHom_surjective nat_cancels)⟩

/-- What is true: implications pass to subalgebras and to products. -/
theorem implications_pass (p q t t' : Term σ X) :
    (∀ A : Alg.{s,u} σ, Implication A p q t t' → ∀ U : Subalg A, Implication U.alg p q t t') ∧
    ∀ (I : Type w) (A : I → Alg.{s,u} σ), (∀ i, Implication (A i) p q t t') →
      Implication (prod A) p q t t' := by
  constructor
  · intro A H U a h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    rw [value_sub, value_sub] at h' ⊢
    exact H _ h'
  · intro I A H a h
    funext i
    have h' := congrFun h i
    rw [value_prod, value_prod] at h' ⊢
    exact H i _ h'

/-- The product of two terms in the symbols of groups. -/
def mulT (p q : Term groupSig X) : Term groupSig X := .app .mul ![p, q]
def invT (p : Term groupSig X) : Term groupSig X := .app .inv ![p]
def oneT : Term groupSig X := .app .one Fin.elim0

/-- The three identities of groups that the cancellation uses. -/
def GroupIdentities (A : Alg.{0,u} groupSig) : Prop :=
  Holds A (mulT (mulT (.var (0 : Fin 3)) (.var 1)) (.var 2))
    (mulT (.var 0) (mulT (.var 1) (.var 2))) ∧
  Holds A (mulT (.var (0 : Fin 3)) oneT) (.var 0) ∧
  Holds A (mulT (.var (0 : Fin 3)) (invT (.var 0))) oneT

/-- Cancellation follows from the identities of a group: multiply by the inverse of `z`. -/
lemma cancels_of_identities {A : Alg.{0,u} groupSig} (h : GroupIdentities A) :
    Implication A (mulT (.var (0 : Fin 3)) (.var 2)) (mulT (.var 1) (.var 2)) (.var 0) (.var 1) := by
  obtain ⟨assoc, one, inv⟩ := h
  let m (x y : A) : A := A.op .mul ![x, y]
  have m_eq (a : Fin 3 → A) (p q : Term groupSig (Fin 3)) :
      value a (mulT p q) = m (value a p) (value a q) :=
    congrArg (A.op .mul) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
  let e : A := value (fun i : Fin 0 => i.elim0) oneT
  have e_eq (a : Fin 3 → A) : value a oneT = e :=
    congrArg (A.op .one) (funext fun i : Fin 0 => i.elim0)
  have undo (z : A) : ∃ z', ∀ y, m (m y z) z' = y := by
    refine ⟨value ![z, z, z] (invT (.var 0)), fun y => ?_⟩
    have h1 := assoc ![y, z, value ![z, z, z] (invT (.var 0))]
    have h2 := inv ![z, z, z]
    have h3 := one ![y, y, y]
    simp only [m_eq, e_eq] at h1 h2 h3
    exact h1.trans ((congrArg (m y) h2).trans h3)
  intro a h
  obtain ⟨z', hz⟩ := undo (a 2)
  rw [m_eq, m_eq] at h
  exact (hz (a 0)).symm.trans ((congrArg (fun w => m w z') h).trans (hz (a 1)))

/-- What is true for groups: cancellation holds in every image of a group. -/
theorem group_images_cancel (G : Type u) [Group G] (B : Alg.{0,v} groupSig)
    (f : Hom (groupAlg G) B) (hf : Function.Surjective f) :
    Implication B (mulT (.var (0 : Fin 3)) (.var 2)) (mulT (.var 1) (.var 2)) (.var 0) (.var 1) := by
  refine cancels_of_identities ⟨holds_image ?_ f hf, holds_image ?_ f hf, holds_image ?_ f hf⟩
  · exact fun a => mul_assoc (G := G) (a 0) (a 1) (a 2)
  · exact fun a => mul_one (M := G) (a 0)
  · exact fun a => mul_inv_cancel (G := G) (a 0)

end Arche.Lessons.First.W2Laws.Preserved

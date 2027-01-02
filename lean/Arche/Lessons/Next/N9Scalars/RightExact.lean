import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic
import Arche.Lessons.Next.N9Scalars.Shared

/-!
# What every tensor product keeps

Certificate for `mod.scalars.right-exact.proof`.  The ring need not commute; a right `R`-module is a
module over `Rᵐᵒᵖ`, and `p r` is `op r • p`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.RightExact

open MulOpposite DirectSum
open Arche.Lessons.Modules.TensorHom (Tensor)
open Arche.Lessons.Next.N9Scalars.Shared

noncomputable section

variable {R : Type*} [Ring R] {P : Type*} [AddCommGroup P] [Module Rᵐᵒᵖ P]
  {A : Type*} [AddCommGroup A] [Module R A] {B : Type*} [AddCommGroup B] [Module R B]
  {C : Type*} [AddCommGroup C] [Module R C]

/-! ### Step 1 -/

theorem one_id : oneTensor P (LinearMap.id : A →ₗ[R] A) = AddMonoidHom.id _ :=
  tensor_ext fun p a => by simp

theorem one_comp (g : B →ₗ[R] C) (f : A →ₗ[R] B) :
    oneTensor P (g.comp f) = (oneTensor P g).comp (oneTensor P f) :=
  tensor_ext fun p a => by simp

theorem one_add (f f' : A →ₗ[R] B) :
    oneTensor P (f + f') = oneTensor P f + oneTensor P f' :=
  tensor_ext fun p a => by simp [tens_add]

/-! ### Step 2 -/

/-- `1 ⊗ g` is surjective, because every `p ⊗ c` is `p ⊗ g(b)`. -/
theorem one_surjective {g : B →ₗ[R] C} (hg : Function.Surjective g) :
    Function.Surjective (oneTensor P g) := fun t => by
  induction t using tens_induction with
  | pure p c =>
    obtain ⟨b, rfl⟩ := hg c
    exact ⟨tens R p b, oneTensor_tens g p b⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ x y⟩

/-- `J`, the image of `1 ⊗ f`. -/
def J (P : Type*) [AddCommGroup P] [Module Rᵐᵒᵖ P] (f : A →ₗ[R] B) : AddSubgroup (Tensor R P B) :=
  (oneTensor P f).range

/-- `1 ⊗ g` vanishes on `J`, because `g f = 0`. -/
theorem J_le {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Function.Exact f g) :
    J P f ≤ (oneTensor P g).ker := by
  rintro _ ⟨t, rfl⟩
  have e : g.comp f = 0 := LinearMap.ext h.apply_apply_eq_zero
  have z : oneTensor P (0 : A →ₗ[R] C) = 0 := tensor_ext fun p a => by simp [tens_zero]
  rw [AddMonoidHom.mem_ker, ← AddMonoidHom.comp_apply, ← one_comp, e, z, AddMonoidHom.zero_apply]

/-- The map `ḡ : (P ⊗ B)/J → P ⊗ C`. -/
def gbar {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Function.Exact f g) :
    Tensor R P B ⧸ J P f →+ Tensor R P C :=
  QuotientAddGroup.lift (J P f) (oneTensor P g) (J_le h)

/-- The class of `p ⊗ b` modulo `J` depends only on `g(b)`. -/
theorem choice {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Function.Exact f g) (p : P) {b b₁ : B}
    (e : g b₁ = g b) :
    (tens R p b₁ : Tensor R P B ⧸ J P f) = (tens R p b : Tensor R P B ⧸ J P f) := by
  obtain ⟨a, ha⟩ := (h (b₁ - b)).1 (by rw [map_sub, e, sub_self])
  refine (QuotientAddGroup.eq_iff_sub_mem).2 ⟨tens R p a, ?_⟩
  rw [oneTensor_tens, ha, tens_sub]

/-- The balanced map `h(p, c)`, the class of `p ⊗ b` for a choice of `b` with `g(b) = c`, gives a map
`P ⊗ C → (P ⊗ B)/J`. -/
def back {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Function.Exact f g) (hg : Function.Surjective g) :
    Tensor R P C →+ Tensor R P B ⧸ J P f :=
  lift (fun p c => (tens R p (Function.surjInv hg c) : Tensor R P B ⧸ J P f))
    (fun p q c => by rw [add_tens, QuotientAddGroup.mk_add])
    (fun p c c' => by
      rw [← QuotientAddGroup.mk_add, ← tens_add]
      exact choice h p (by simp only [map_add, Function.surjInv_eq]))
    (fun p r c => by
      rw [balance]
      exact choice h p (by simp only [map_smul, Function.surjInv_eq]))

theorem back_gbar {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Function.Exact f g)
    (hg : Function.Surjective g) (x : Tensor R P B ⧸ J P f) : back h hg (gbar h x) = x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction t using tens_induction with
  | pure p b =>
    change back h hg (oneTensor P g (tens R p b)) = _
    rw [oneTensor_tens, back, lift_tens]
    exact choice h p (Function.surjInv_eq hg _)
  | add x y hx hy => rw [QuotientAddGroup.mk_add, map_add, map_add, hx, hy]

/-- The kernel of `1 ⊗ g` is `J`. -/
theorem one_exact {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Function.Exact f g)
    (hg : Function.Surjective g) : Function.Exact (oneTensor P f) (oneTensor P g) := fun t => by
  refine ⟨fun ht => ?_, fun ht => J_le h ht⟩
  have inj : Function.Injective (gbar (P := P) h) := 
    Function.LeftInverse.injective (back_gbar h hg)
  have e : (t : Tensor R P B ⧸ J P f) = 0 := inj (by rw [map_zero]; exact ht)
  exact (QuotientAddGroup.eq_zero_iff t).1 e

/-! ### Step 3 -/

section Sum
variable {I : Type*} [DecidableEq I] (M : I → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

variable (R P) in
/-- The map `⨁ (P ⊗ Mᵢ) → P ⊗ ⨁ Mᵢ` made from the inclusions. -/
def sumMap : (⨁ i, Tensor R P (M i)) →+ Tensor R P (⨁ i, M i) :=
  DirectSum.toAddMonoid fun i => oneTensor P (DirectSum.lof R I M i)

/-- The family `(p ⊗ mᵢ)`, which has only finitely many entries different from `0`. -/
def entries (p : P) (m : ⨁ i, M i) : ⨁ i, Tensor R P (M i) :=
  DFinsupp.mapRange (fun _ x => tens R p x) (fun _ => tens_zero p) m

omit [DecidableEq I] in
theorem entries_apply (p : P) (m : ⨁ i, M i) (i : I) :
    (entries (R := R) M p m) i = tens R p (m i) := DFinsupp.mapRange_apply _ _ _ _

theorem entries_lof (p : P) (i : I) (x : M i) :
    entries (R := R) M p (DirectSum.lof R I M i x) = DirectSum.of _ i (tens R p x) :=
  DFinsupp.mapRange_single

variable (R P) in
/-- The map in the other direction, given by the balanced map `(p, (mᵢ)) ↦ (p ⊗ mᵢ)`. -/
def sumBack : Tensor R P (⨁ i, M i) →+ ⨁ i, Tensor R P (M i) :=
  lift (entries M)
    (fun p q m => DFinsupp.ext fun i => by
      rw [DirectSum.add_apply]; simp only [entries_apply, add_tens])
    (fun p m n => DFinsupp.ext fun i => by
      rw [DirectSum.add_apply]; simp only [entries_apply, DirectSum.add_apply, tens_add])
    (fun p r m => DFinsupp.ext fun i => by
      simp only [entries_apply, DirectSum.smul_apply, balance])

theorem sumBack_sumMap (x : ⨁ i, Tensor R P (M i)) : sumBack R P M (sumMap R P M x) = x := by
  have : (sumBack R P M).comp (sumMap R P M) = AddMonoidHom.id _ :=
    DirectSum.addHom_ext' fun i => tensor_ext fun p x => by
      simp only [AddMonoidHom.comp_apply, sumMap, DirectSum.toAddMonoid_of, oneTensor_tens,
        sumBack, lift_tens, entries_lof, AddMonoidHom.id_apply]
  exact DFunLike.congr_fun this x

theorem sumMap_sumBack (t : Tensor R P (⨁ i, M i)) : sumMap R P M (sumBack R P M t) = t := by
  induction t using tens_induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | pure p m =>
    -- `m` is the finite sum of its parts
    induction m using DirectSum.induction_on with
    | zero => rw [tens_zero, map_zero, map_zero]
    | add m n hm hn => rw [tens_add, map_add, map_add, hm, hn]
    | of i x =>
      change sumMap R P M (sumBack R P M (tens R p (DirectSum.lof R I M i x))) = _
      rw [sumBack, lift_tens, entries_lof, sumMap, DirectSum.toAddMonoid_of, oneTensor_tens]
      rfl

theorem sumMap_bijective : Function.Bijective (sumMap R P M) :=
  ⟨Function.LeftInverse.injective (sumBack_sumMap M),
    Function.RightInverse.surjective (sumMap_sumBack M)⟩

end Sum

/-! ### Step 4 -/

variable (R P) in
/-- The map `P ⊗ R → P` with `p ⊗ r ↦ p r`. -/
def ringMap : Tensor R P R →+ P :=
  lift (fun p r => op r • p) (fun p q r => smul_add _ p q)
    (fun p r s => by rw [op_add, add_smul])
    (fun p r' r => by rw [smul_eq_mul, op_mul, mul_smul])

theorem ringMap_tens (p : P) (r : R) : ringMap R P (tens R p r) = op r • p := lift_tens _ _ _ _ p r

theorem ringMap_bijective : Function.Bijective (ringMap R P) := by
  -- the inverse is `p ↦ p ⊗ 1`
  refine Function.bijective_iff_has_inverse.2 ⟨fun p => tens R p 1, fun t => ?_, fun p => ?_⟩
  · change tens R (ringMap R P t) 1 = t
    induction t using tens_induction with
    | pure p r => rw [ringMap_tens, balance, smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, add_tens, hx, hy]
  · rw [ringMap_tens, op_one, one_smul]

/-- **mod.scalars.right-exact.proof.** For a ring `R` and a right module `P`: for every linear `f` there
is exactly one additive map `1 ⊗ f` with `p ⊗ a ↦ p ⊗ f(a)`, and (a), (b), (c), (d) hold. -/
theorem right_exact (R : Type*) [Ring R] (P : Type*) [AddCommGroup P] [Module Rᵐᵒᵖ P] :
    (∀ (A B : Type*) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (f : A →ₗ[R] B),
      ∀ h : Tensor R P A →+ Tensor R P B,
        (∀ p a, h (tens R p a) = tens R p (f a)) ↔ h = oneTensor P f) ∧
    -- (a)
    (∀ (A : Type*) [AddCommGroup A] [Module R A],
      oneTensor P (LinearMap.id : A →ₗ[R] A) = AddMonoidHom.id _) ∧
    (∀ (A B C : Type*) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C),
      oneTensor P (g.comp f) = (oneTensor P g).comp (oneTensor P f)) ∧
    (∀ (A B : Type*) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      (f f' : A →ₗ[R] B), oneTensor P (f + f') = oneTensor P f + oneTensor P f') ∧
    -- (b)
    (∀ (A B C : Type*) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C),
      Function.Exact f g → Function.Surjective g →
        Function.Exact (oneTensor P f) (oneTensor P g) ∧ Function.Surjective (oneTensor P g)) ∧
    -- (c)
    (∀ (I : Type*) [DecidableEq I] (M : I → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
      Function.Bijective (DirectSum.toAddMonoid fun i => oneTensor P (DirectSum.lof R I M i) :
        (⨁ i, Tensor R P (M i)) →+ Tensor R P (⨁ i, M i))) ∧
    -- (d)
    ∃ e : Tensor R P R ≃+ P, ∀ p r, e (tens R p r) = op r • p :=
  ⟨fun _ _ _ _ _ _ f _ => ⟨fun h => tensor_ext fun p a => (h p a).trans (oneTensor_tens f p a).symm,
      fun h p a => h ▸ oneTensor_tens f p a⟩,
    fun _ _ _ => one_id, fun _ _ _ _ _ _ _ _ _ f g => one_comp g f, fun _ _ _ _ _ _ => one_add,
    fun _ _ _ _ _ _ _ _ _ _ _ h hg => ⟨one_exact h hg, one_surjective hg⟩,
    fun _ _ M _ _ => sumMap_bijective M,
    AddEquiv.ofBijective (ringMap R P) ringMap_bijective, ringMap_tens⟩

end

end Arche.Lessons.Next.N9Scalars.RightExact

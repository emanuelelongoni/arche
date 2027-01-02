import Arche.Lessons.ExactSequences.Snake
import Arche.Lessons.First.W2Sequences.Splice
import Arche.Lessons.ModulesPid.TorsionFree

/-! Kernels and cokernels are counted together (`mod.lost.index-count`). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Lost.IndexCount

open Function
open Arche.Lessons.First.W2Sequences.Ends (ExactAt exact_left exact_right ShortExact)
open Arche.Lessons.First.W2Sequences (Short.counting)
open Arche.Lessons.First.W2Sequences.Splice (ExactSeq sizes)

noncomputable section

universe u

section Six

variable {R : Type*} [Ring R]

/-- Step 1: in an exact sequence `X → Y → Z` with finite `X` and `Z` the module `Y` is finite. -/
theorem middle_finite {X Y Z : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (h : Exact f g)
    [Finite X] [Finite Z] : Finite Y := by
  -- the kernel is the image of `X`, and the image lies in `Z`
  have k : Finite (LinearMap.ker g) := by
    rw [h.linearMap_ker_eq]
    exact Finite.of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have i : Finite (LinearMap.range g) := inferInstance
  have s : ShortExact (LinearMap.ker g).subtype g.rangeRestrict :=
    ⟨(exact_left _).mpr Subtype.val_injective,
      (Submodule.range_subtype _).trans g.ker_rangeRestrict.symm,
      (exact_right _).mpr g.surjective_rangeRestrict⟩
  exact ((Short.counting _ _ s).2 k i).1

variable (X₁ X₂ X₃ X₄ X₅ X₆ : Type u)

/-- The six terms, as a family with zeros at all other places. -/
def Term : ℕ → Type u
  | 1 => X₁ | 2 => X₂ | 3 => X₃ | 4 => X₄ | 5 => X₅ | 6 => X₆
  | _ => PUnit

variable [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃] [AddCommGroup X₄]
  [AddCommGroup X₅] [AddCommGroup X₆]

instance termGroup : ∀ i, AddCommGroup (Term X₁ X₂ X₃ X₄ X₅ X₆ i)
  | 1 => ‹AddCommGroup X₁› | 2 => ‹AddCommGroup X₂› | 3 => ‹AddCommGroup X₃›
  | 4 => ‹AddCommGroup X₄› | 5 => ‹AddCommGroup X₅› | 6 => ‹AddCommGroup X₆›
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | _ + 7 => inferInstanceAs (AddCommGroup PUnit)

variable [Module R X₁] [Module R X₂] [Module R X₃] [Module R X₄] [Module R X₅] [Module R X₆]

instance termModule : ∀ i, Module R (Term X₁ X₂ X₃ X₄ X₅ X₆ i)
  | 1 => ‹Module R X₁› | 2 => ‹Module R X₂› | 3 => ‹Module R X₃›
  | 4 => ‹Module R X₄› | 5 => ‹Module R X₅› | 6 => ‹Module R X₆›
  | 0 => (inferInstance : Module R PUnit.{u + 1})
  | _ + 7 => (inferInstance : Module R PUnit.{u + 1})

variable {X₁ X₂ X₃ X₄ X₅ X₆}

/-- The five maps, with zeros at all other places. -/
def arrow (f₁ : X₁ →ₗ[R] X₂) (f₂ : X₂ →ₗ[R] X₃) (f₃ : X₃ →ₗ[R] X₄) (f₄ : X₄ →ₗ[R] X₅)
    (f₅ : X₅ →ₗ[R] X₆) :
    ∀ i, Term X₁ X₂ X₃ X₄ X₅ X₆ i →ₗ[R] Term X₁ X₂ X₃ X₄ X₅ X₆ (i + 1)
  | 1 => f₁ | 2 => f₂ | 3 => f₃ | 4 => f₄ | 5 => f₅
  | 0 => 0
  | _ + 6 => 0

/-- Step 2: `mod.sequences.splice` (c) for six terms. -/
theorem six (f₁ : X₁ →ₗ[R] X₂) (f₂ : X₂ →ₗ[R] X₃) (f₃ : X₃ →ₗ[R] X₄) (f₄ : X₄ →ₗ[R] X₅)
    (f₅ : X₅ →ₗ[R] X₆) (h₁ : Injective f₁) (h₂ : Exact f₁ f₂) (h₃ : Exact f₂ f₃)
    (h₄ : Exact f₃ f₄) (h₅ : Exact f₄ f₅) (h₆ : Surjective f₅)
    [Finite X₁] [Finite X₂] [Finite X₃] [Finite X₄] [Finite X₅] [Finite X₆] :
    Nat.card X₁ * Nat.card X₃ * Nat.card X₅ = Nat.card X₂ * Nat.card X₄ * Nat.card X₆ := by
  let M := Term X₁ X₂ X₃ X₄ X₅ X₆
  have s0 : Subsingleton (M 0) := inferInstanceAs (Subsingleton PUnit)
  have s7 : Subsingleton (M 7) := inferInstanceAs (Subsingleton PUnit)
  have ex : ExactSeq M (arrow f₁ f₂ f₃ f₄ f₅) 6 := by
    intro i hi
    interval_cases i
    · change LinearMap.range (0 : M 0 →ₗ[R] X₁) = LinearMap.ker f₁
      rw [LinearMap.range_zero, LinearMap.ker_eq_bot.mpr h₁]
    · exact h₂.linearMap_ker_eq.symm
    · exact h₃.linearMap_ker_eq.symm
    · exact h₄.linearMap_ker_eq.symm
    · exact h₅.linearMap_ker_eq.symm
    · change LinearMap.range f₅ = LinearMap.ker (0 : X₆ →ₗ[R] M 7)
      rw [LinearMap.ker_zero, LinearMap.range_eq_top.mpr h₆]
  have fin : ∀ i, 1 ≤ i → i ≤ 6 → Finite (M i) := by
    intro i h1 h6
    interval_cases i <;> assumption
  obtain ⟨o, e⟩ := sizes M (arrow f₁ f₂ f₃ f₄ f₅) 6 (by omega) ex fin
  have oe := o.trans e.symm
  rw [show (Finset.Icc 1 6).filter Odd = {1, 3, 5} by decide,
    show (Finset.Icc 1 6).filter Even = {2, 4, 6} by decide] at oe
  simpa [M, Term, mul_assoc] using oe

end Six

section Groups

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The kernel and the cokernel of `φ` are finite. -/
def Good {A : Type*} [AddCommGroup A] (φ : A →+ A) : Prop := Finite φ.ker ∧ Finite (A ⧸ φ.range)

/-- `q(φ) = |coker φ| / |ker φ|`. -/
def q {A : Type*} [AddCommGroup A] (φ : A →+ A) : ℚ :=
  (Nat.card (A ⧸ φ.range) : ℚ) / Nat.card φ.ker

/-- The hypotheses of part (a): `0 → A → B → C → 0` is exact, and the endomorphisms commute with
the maps. -/
structure Endo (f : A →+ B) (g : B →+ C) (α : A →+ A) (β : B →+ B) (γ : C →+ C) : Prop where
  injective : Injective f
  exact : Exact f g
  surjective : Surjective g
  left : ∀ a, β (f a) = f (α a)
  right : ∀ b, γ (g b) = g (β b)

/-- Step 1: the sequence of the six terms, `mod.exact.snake`. -/
theorem sequence {f : A →+ B} {g : B →+ C} {α : A →+ A} {β : B →+ B} {γ : C →+ C}
    (h : Endo f g α β γ) :
    ∃ (s : α.ker →ₗ[ℤ] β.ker) (t : β.ker →ₗ[ℤ] γ.ker) (δ : γ.ker →ₗ[ℤ] (A ⧸ α.range))
      (w : (A ⧸ α.range) →ₗ[ℤ] (B ⧸ β.range)) (z : (B ⧸ β.range) →ₗ[ℤ] (C ⧸ γ.range)),
      Injective s ∧ Exact s t ∧ Exact t δ ∧ Exact δ w ∧ Exact w z ∧ Surjective z := by
  obtain ⟨s, t, w, z, δ, -, -, -, -, -, h1, h2, h3, h4, h0, h5⟩ :=
    ExactSequences.Snake.canonical f.toIntLinearMap g.toIntLinearMap f.toIntLinearMap
      g.toIntLinearMap α.toIntLinearMap β.toIntLinearMap γ.toIntLinearMap
      h.exact h.surjective h.injective h.exact h.left h.right
  exact ⟨s, t, δ, w, z, h0 h.injective, h1, h2, h3, h4, h5 h.surjective⟩

theorem card_ker_pos {A : Type*} [AddCommGroup A] {φ : A →+ A} (h : Good φ) :
    (Nat.card φ.ker : ℚ) ≠ 0 := by
  have := h.1
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

/-- Steps 1 and 2, part (a). -/
theorem partA {f : A →+ B} {g : B →+ C} {α : A →+ A} {β : B →+ B} {γ : C →+ C}
    (h : Endo f g α β γ)
    (two : (Good α ∧ Good β) ∨ (Good α ∧ Good γ) ∨ (Good β ∧ Good γ)) :
    (Good α ∧ Good β ∧ Good γ) ∧ q β = q α * q γ := by
  obtain ⟨s, t, δ, w, z, h0, h1, h2, h3, h4, h5⟩ := sequence h
  -- the two terms of the third endomorphism are finite
  have all : Good α ∧ Good β ∧ Good γ := by
    rcases two with ⟨a, b⟩ | ⟨a, c⟩ | ⟨b, c⟩
    · obtain ⟨_, _⟩ := a
      obtain ⟨_, _⟩ := b
      exact ⟨⟨‹_›, ‹_›⟩, ⟨‹_›, ‹_›⟩, middle_finite t δ h2, Finite.of_surjective z h5⟩
    · obtain ⟨_, _⟩ := a
      obtain ⟨_, _⟩ := c
      exact ⟨⟨‹_›, ‹_›⟩, ⟨middle_finite s t h1, middle_finite w z h4⟩, ⟨‹_›, ‹_›⟩⟩
    · obtain ⟨_, _⟩ := b
      obtain ⟨_, _⟩ := c
      exact ⟨⟨Finite.of_injective s h0, middle_finite δ w h3⟩, ⟨‹_›, ‹_›⟩, ⟨‹_›, ‹_›⟩⟩
  refine ⟨all, ?_⟩
  have ha := card_ker_pos all.1
  have hb := card_ker_pos all.2.1
  have hc := card_ker_pos all.2.2
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := all
  have e := six s t δ w z h0 h1 h2 h3 h4 h5
  have e' : (Nat.card α.ker : ℚ) * Nat.card γ.ker * Nat.card (B ⧸ β.range) =
      Nat.card β.ker * Nat.card (A ⧸ α.range) * Nat.card (C ⧸ γ.range) := by exact_mod_cast e
  unfold q
  field_simp
  linear_combination e'

/-- Step 3, part (b). -/
theorem partB {A : Type*} [AddCommGroup A] [Finite A] (α : A →+ A) : Good α ∧ q α = 1 := by
  have good : Good α :=
    ⟨inferInstance, Finite.of_surjective _ (QuotientAddGroup.mk'_surjective α.range)⟩
  refine ⟨good, ?_⟩
  -- `|ker α| |α(A)| = |A| = |coker α| |α(A)|`
  have e1 : Nat.card A = Nat.card α.range * Nat.card α.ker := by
    rw [α.ker.card_eq_card_quotient_mul_card_addSubgroup,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange α).toEquiv]
  have e2 : Nat.card A = Nat.card (A ⧸ α.range) * Nat.card α.range :=
    α.range.card_eq_card_quotient_mul_card_addSubgroup
  have pos : 0 < Nat.card α.range := Nat.card_pos
  have e : Nat.card (A ⧸ α.range) = Nat.card α.ker :=
    Nat.eq_of_mul_eq_mul_right pos (by rw [← e2, e1, mul_comm])
  rw [q, e, div_self (card_ker_pos good)]

/-- Multiplication by `n`. -/
abbrev mul (n : ℕ) (A : Type*) [AddCommGroup A] : A →+ A := nsmulAddMonoidHom n

/-- Step 4: on a group with a basis of `r` elements the kernel of the multiplication by `n` is `0`,
the cokernel is `(ℤ/n)^r`, and `q = n^r`. -/
theorem on_free {F : Type*} [AddCommGroup F] {r : ℕ} (b : Module.Basis (Fin r) ℤ F) {n : ℕ}
    (hn : 1 ≤ n) : Good (mul n F) ∧ q (mul n F) = (n : ℚ) ^ r := by
  have : NeZero n := ⟨by omega⟩
  have k : (mul n F).ker = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx : n • x = 0 := hx
    refine b.repr.injective (Finsupp.ext fun i => ?_)
    have := congrArg (fun y => b.repr y i) hx
    rw [map_nsmul, map_zero] at this
    rw [map_zero]
    exact (smul_eq_zero.mp (this : n • b.repr x i = 0)).resolve_left (by omega)
  -- the residues of the coordinates
  let ρ : F →+ (Fin r → ZMod n) :=
    { toFun := fun x i => (b.repr x i : ZMod n)
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have ρs : Surjective ρ := fun y => by
    choose c hc using fun i => ZMod.intCast_surjective (y i)
    refine ⟨b.equivFun.symm c, funext fun i => ?_⟩
    change ((b.equivFun (b.equivFun.symm c) i : ℤ) : ZMod n) = y i
    rw [LinearEquiv.apply_symm_apply, hc]
  have ρk : ρ.ker = (mul n F).range := by
    ext x
    constructor
    · intro hx
      have dv (i) : (n : ℤ) ∣ b.repr x i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (show ρ x = 0 from hx) i)
      choose c hc using dv
      refine ⟨b.equivFun.symm c, b.equivFun.injective (funext fun i => ?_)⟩
      change b.equivFun (n • b.equivFun.symm c) i = b.repr x i
      rw [map_nsmul, LinearEquiv.apply_symm_apply, hc]
      simp
    · rintro ⟨y, rfl⟩
      refine funext fun i => ?_
      change ((b.repr (n • y) i : ℤ) : ZMod n) = 0
      simp
  let e : (F ⧸ (mul n F).range) ≃+ (Fin r → ZMod n) :=
    (QuotientAddGroup.quotientAddEquivOfEq ρk.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ρ ρs)
  have good : Good (mul n F) := by
    refine ⟨?_, Finite.of_equiv _ e.symm.toEquiv⟩
    rw [k]
    infer_instance
  refine ⟨good, ?_⟩
  rw [q, Nat.card_congr e.toEquiv, k]
  simp

/-- Step 4: `T` is finite, and `A/T` has a finite basis (`mod.pid.torsion-free`). -/
theorem torsion_parts (A : Type*) [AddCommGroup A] [AddGroup.FG A] :
    Finite (AddCommGroup.torsion A) ∧
      ∃ r, Nonempty (Module.Basis (Fin r) ℤ (A ⧸ AddCommGroup.torsion A)) := by
  have fA : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr ‹_›
  constructor
  · have : Module.Finite ℤ (AddSubgroup.toIntSubmodule (AddCommGroup.torsion A)) := inferInstance
    have : AddGroup.FG (AddCommGroup.torsion A) := Module.Finite.iff_addGroup_fg.mp this
    exact AddCommGroup.finite_of_fg_isAddTorsion _ (fun a => by
      obtain ⟨m, hm, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp a.2
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, Subtype.ext h⟩)
  · let p : A →ₗ[ℤ] (A ⧸ AddCommGroup.torsion A) :=
      (QuotientAddGroup.mk' (AddCommGroup.torsion A)).toIntLinearMap
    have : Module.Finite ℤ (A ⧸ AddCommGroup.torsion A) :=
      Module.Finite.of_surjective p (QuotientAddGroup.mk'_surjective _)
    have : Module.IsTorsionFree ℤ (A ⧸ AddCommGroup.torsion A) := by
      refine Module.IsTorsionFree.of_smul_eq_zero fun c x h => ?_
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
      refine or_iff_not_imp_left.mpr fun hc => (QuotientAddGroup.eq_zero_iff a).mpr ?_
      have hca : c • a ∈ AddCommGroup.torsion A := (QuotientAddGroup.eq_zero_iff _).mp h
      obtain ⟨m, hm, hma⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hca
      refine isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨m * c, by positivity, ?_⟩
      rw [mul_smul, natCast_zsmul]
      exact hma
    exact ModulesPid.TorsionFree.finiteBasis

/-- Step 4, part (c). -/
theorem partC (A : Type u) [AddCommGroup A] [AddGroup.FG A] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (A ⧸ AddCommGroup.torsion A)) {n : ℕ} (hn : 1 ≤ n) :
    Good (mul n A) ∧ Nat.card (A ⧸ (mul n A).range) = n ^ r * Nat.card (mul n A).ker := by
  have := (torsion_parts A).1
  obtain ⟨gT, qT⟩ := partB (mul n (AddCommGroup.torsion A))
  obtain ⟨gF, qF⟩ := on_free b hn
  have h : Endo (AddCommGroup.torsion A).subtype (QuotientAddGroup.mk' (AddCommGroup.torsion A))
      (mul n _) (mul n A) (mul n _) :=
    { injective := Subtype.val_injective
      exact := fun a => ⟨fun ha => ⟨⟨a, (QuotientAddGroup.eq_zero_iff a).mp ha⟩, rfl⟩, by
        rintro ⟨a, rfl⟩
        exact (QuotientAddGroup.eq_zero_iff a.1).mpr a.2⟩
      surjective := QuotientAddGroup.mk'_surjective _
      left := fun _ => rfl
      right := fun _ => rfl }
  obtain ⟨⟨-, gA, -⟩, qA⟩ := partA h (.inr (.inl ⟨gT, gF⟩))
  refine ⟨gA, ?_⟩
  rw [qT, qF, one_mul, q, div_eq_iff (card_ker_pos gA)] at qA
  exact_mod_cast qA

end Groups

/-- Certifies `mod.lost.index-count.proof`: parts (a), (b) and (c). Here `Good φ` says that kernel and
cokernel of `φ` are finite, and `mul n A` is the multiplication by `n` on `A`. -/
theorem index_count :
    -- (a)
    (∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B)
      (g : B →+ C) (α : A →+ A) (β : B →+ B) (γ : C →+ C), Endo f g α β γ →
      (Good α ∧ Good β) ∨ (Good α ∧ Good γ) ∨ (Good β ∧ Good γ) →
      (Good α ∧ Good β ∧ Good γ) ∧ q β = q α * q γ) ∧
    -- (b)
    (∀ {A : Type u} [AddCommGroup A] [Finite A] (α : A →+ A), Good α ∧ q α = 1) ∧
    -- (c)
    (∀ (A : Type u) [AddCommGroup A] [AddGroup.FG A],
      (∃ r, Nonempty (Module.Basis (Fin r) ℤ (A ⧸ AddCommGroup.torsion A))) ∧
      ∀ (r : ℕ) (_ : Module.Basis (Fin r) ℤ (A ⧸ AddCommGroup.torsion A)) (n : ℕ), 1 ≤ n →
        Finite (A ⧸ (mul n A).range) ∧ Finite {a : A // n • a = 0} ∧
        Nat.card (A ⧸ (mul n A).range) = n ^ r * Nat.card {a : A // n • a = 0}) :=
  ⟨fun _ _ _ _ _ h two => partA h two, fun α => partB α, fun A _ _ => ⟨(torsion_parts A).2,
    fun _ b _ hn => ⟨(partC A b hn).1.2, (partC A b hn).1.1, (partC A b hn).2⟩⟩⟩

end

end Arche.Lessons.Next.N9Lost.IndexCount

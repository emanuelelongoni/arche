import Arche.Lessons.Astra.ExtensionsFactorSets1.Split
import Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicCarry
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib

/-! Certificates for the worked solutions of the exercises on factor sets. The kernel `A` of an
extension is written additively; `Acts S` says that the extension induces the given action,
`cls S` is its class in `H2 Q A`, the group of normalised cocycles modulo coboundaries. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Arche.Lessons.Sol.L5.B12

set_option linter.concreteInstances false

open Arche.Sections Arche.Lessons.LowDegree.BaerSum Multiplicative
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicQuotient
open Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicCarry (h2_of_cyclic)

noncomputable section

-- `Multiplicative (ZMod n)` must act on `ZMod n` only by the action under discussion, not by
-- translation.
attribute [-instance] Multiplicative.smul Multiplicative.mulAction

universe u v w

/-! ## Cyclic quotients -/

section Cyc
variable {Q : Type u} {A : Type v} [Group Q] [AddCommGroup A] [DistribMulAction Q A] [Finite Q]
  {t : Q} (ht : ∀ q : Q, q ∈ Subgroup.zpowers t)

include ht in
lemma stmt : Statement.{u, v, w} (A := A) ht := (h2_of_cyclic.{u, v, w, 0, 0} ht).1

/-- The class of an extension is read from the `n`-th power of a lift of the generator. -/
lemma cls_carry {G : Type w} [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S] (g : G)
    (a : fixed A t) (hg : S.rightHom g = t) (ha : g ^ Nat.card Q = inc S a.1) :
    cls S = (carryCocycle ht a : H2 Q A) := by
  obtain ⟨e, _, h1, h2⟩ := (stmt.{u, v, w} (A := A) ht).iso
  apply e.injective
  rw [h1 S g a hg ha]
  exact (h2 a).symm

include ht in
lemma carry_iff (a b : fixed A t) : (carryCocycle ht a : H2 Q A) = carryCocycle ht b ↔
    ∃ c : A, Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared.norm t c = a.1 - b.1 := (stmt.{u, v, 0} (A := A) ht).carry_eq a b

include ht in
lemma carry_all (h : H2 Q A) : ∃ a : fixed A t, h = carryCocycle ht a :=
  (stmt.{u, v, 0} (A := A) ht).carry_every h

end Cyc

lemma splits_of_cls {Q : Type u} {A : Type v} {G : Type w} [Group Q] [AddCommGroup A]
    [DistribMulAction Q A] [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S]
    (h : cls S = 0) : Nonempty S.Splitting := by
  obtain ⟨s, hs⟩ := normalised S
  exact (Arche.Lessons.Astra.ExtensionsFactorSets1.Split.split_iff s hs).2 h

/-! ## The quotient of order two -/

abbrev C2 := Multiplicative (ZMod 2)
abbrev τ : C2 := ofAdd 1

lemma c2_cases (q : C2) : q = 1 ∨ q = τ := by revert q; decide
lemma gen2 (q : C2) : q ∈ Subgroup.zpowers τ := by
  rcases c2_cases q with rfl | rfl
  · exact one_mem _
  · exact Subgroup.mem_zpowers _
lemma card2 : Nat.card C2 = 2 := by simp

/-- The action of `C2` given by an involutive automorphism. -/
@[reducible] def actOf {A : Type*} [AddCommGroup A] (σ : A →+ A) (hσ : ∀ a, σ (σ a) = a) :
    DistribMulAction C2 A where
  smul x a := if x = 1 then a else σ a
  one_smul a := ite_eq_left rfl
  mul_smul x y a := by
    change (if x * y = 1 then a else σ a) =
      (if x = 1 then (if y = 1 then a else σ a) else σ (if y = 1 then a else σ a))
    have h1 : (τ : C2) ≠ 1 := by decide
    have h2 : (τ : C2) * τ = 1 := by decide
    rcases c2_cases x with rfl | rfl <;> rcases c2_cases y with rfl | rfl <;> simp [h1, h2, hσ]
  smul_zero x := by
    change (if x = 1 then (0:A) else σ 0) = 0
    simp
  smul_add x a b := by
    change (if x = 1 then a + b else σ (a + b)) =
      (if x = 1 then a else σ a) + (if x = 1 then b else σ b)
    split <;> simp

lemma actOf_tau {A : Type*} [AddCommGroup A] (σ : A →+ A) (hσ : ∀ a, σ (σ a) = a) (a : A) :
    letI := actOf σ hσ
    τ • a = σ a := ite_eq_right (by decide)

section Two
variable {A : Type v} [AddCommGroup A] [DistribMulAction C2 A]

lemma norm2 (c : A) : Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared.norm (Q := C2) τ c = c + τ • c := by
  simp only [Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared.norm, card2, partialNorm_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    pow_zero, pow_one, one_smul, zero_add]

lemma data {G : Type w} [Group G] (S : GroupExtension (Multiplicative A) G C2) [Acts S] :
    ∃ (g : G) (a : fixed A (τ : C2)), S.rightHom g = τ ∧ g ^ Nat.card C2 = inc S a.1 := by
  obtain ⟨g, hg⟩ := S.rightHom_surjective τ
  obtain ⟨a, ha⟩ := lift_power (t := (τ : C2)) S hg
  exact ⟨g, a, hg, ha⟩

/-- Two extensions whose lifts have squares differing by a norm are equivalent. -/
lemma equiv_of {G : Type w} {G' : Type*} [Group G] [Group G']
    (S : GroupExtension (Multiplicative A) G C2) [Acts S]
    (T : GroupExtension (Multiplicative A) G' C2) [Acts T]
    (g : G) (g' : G') (a a' : fixed A (τ : C2)) (hg : S.rightHom g = τ)
    (ha : g ^ 2 = inc S a.1) (hg' : T.rightHom g' = τ) (ha' : g' ^ 2 = inc T a'.1)
    (h : ∃ c : A, c + τ • c = a.1 - a'.1) : Nonempty (S.Equiv T) := by
  apply equivalent
  rw [cls_carry gen2 S g a hg (by rw [card2]; exact ha),
    cls_carry gen2 T g' a' hg' (by rw [card2]; exact ha'), carry_iff gen2]
  obtain ⟨c, hc⟩ := h
  exact ⟨c, (norm2 c).trans hc⟩

/-- Every extension splits when every fixed element is a norm. -/
lemma split_of (h : ∀ a : A, τ • a = a → ∃ b : A, b + τ • b = a) {G : Type w} [Group G]
    (S : GroupExtension (Multiplicative A) G C2) [Acts S] : Nonempty S.Splitting := by
  obtain ⟨g, a, hg, ha⟩ := data S
  apply splits_of_cls
  obtain ⟨b, hb⟩ := h a.1 a.2
  rw [cls_carry gen2 S g a hg ha, ← QuotientAddGroup.mk_zero, ← map_zero (carryCocycle gen2),
    carry_iff gen2]
  exact ⟨b, by rw [norm2, hb, ZeroMemClass.coe_zero, sub_zero]⟩

/-- Extensions whose squares of lifts do not differ by a norm are not equivalent. -/
lemma not_equiv {G : Type w} {G' : Type*} [Group G] [Group G']
    (S : GroupExtension (Multiplicative A) G C2) [Acts S]
    (T : GroupExtension (Multiplicative A) G' C2) [Acts T]
    (g : G) (g' : G') (a a' : fixed A (τ : C2)) (hg : S.rightHom g = τ)
    (ha : g ^ 2 = inc S a.1) (hg' : T.rightHom g' = τ) (ha' : g' ^ 2 = inc T a'.1)
    (h : ¬ ∃ c : A, c + τ • c = a.1 - a'.1) : ¬ Nonempty (S.Equiv T) := by
  rintro ⟨e⟩
  have := invariant e
  rw [cls_carry gen2 S g a hg (by rw [card2]; exact ha),
    cls_carry gen2 T g' a' hg' (by rw [card2]; exact ha'), carry_iff gen2] at this
  obtain ⟨c, hc⟩ := this
  exact h ⟨c, (norm2 c).symm.trans hc⟩

lemma two_classes (a0 a1 : fixed A (τ : C2)) (hne : ¬ ∃ c : A, c + τ • c = a1.1 - a0.1)
    (cover : ∀ a : A, τ • a = a →
      (∃ c : A, c + τ • c = a - a0.1) ∨ (∃ c : A, c + τ • c = a - a1.1)) :
    Nonempty (H2 C2 A ≃+ ZMod 2) := by
  have card : Nat.card (H2 C2 A) = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨carryCocycle gen2 a0, carryCocycle gen2 a1, ?_, ?_⟩
    · rw [Ne, eq_comm, carry_iff gen2]
      simpa only [norm2] using hne
    · ext h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      obtain ⟨a, rfl⟩ := carry_all gen2 h
      rw [carry_iff gen2, carry_iff gen2]
      simpa only [norm2] using cover a.1 a.2
  exact ⟨addEquivOfPrimeCardEq (p := 2) card (by simp)⟩

end Two

/-! ## The middle groups of the four modules -/

/-- An extension from a finite model. -/
def mk {A G Q : Type*} [AddCommGroup A] [Group G] [Group Q] (i : Multiplicative A →* G)
    (p : G →* Q) (hi : Function.Injective i) (hp : Function.Surjective p)
    (h : ∀ g, p g = 1 ↔ ∃ a, i a = g) : GroupExtension (Multiplicative A) G Q where
  inl := i
  rightHom := p
  inl_injective := hi
  range_inl_eq_ker_rightHom := by
    ext g
    rw [MonoidHom.mem_ker, h]
    rfl
  rightHom_surjective := hp

/-- `C4 × C2`. -/
def E0 : GroupExtension (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4) × C2) C2 :=
  mk (MonoidHom.inl _ _) (MonoidHom.snd _ _) (fun _ _ h => congrArg Prod.fst h)
    (fun x => ⟨(1, x), rfl⟩) (by
      intro g
      constructor
      · intro h
        exact ⟨g.1, Prod.ext rfl (Eq.symm h)⟩
      · rintro ⟨a, rfl⟩
        rfl)

def dbl8 : ZMod 4 →+ ZMod 8 where
  toFun x := 2 * (x.val : ZMod 8)
  map_zero' := by decide
  map_add' := by decide

def par8 : ZMod 8 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2)).toAddMonoidHom

/-- `C8`. -/
def E1 : GroupExtension (Multiplicative (ZMod 4)) (Multiplicative (ZMod 8)) C2 :=
  mk (AddMonoidHom.toMultiplicative dbl8) (AddMonoidHom.toMultiplicative par8)
    (by unfold Function.Injective; decide) (by unfold Function.Surjective; decide) (by decide)

def rot (i : Multiplicative (ZMod 4)) : DihedralGroup 4 := .r i.toAdd

def parD : DihedralGroup 4 →* C2 where
  toFun
    | .r _ => 1
    | .sr _ => τ
  map_one' := rfl
  map_mul' := by decide

/-- `D4` over its rotations. -/
def Edih : GroupExtension (Multiplicative (ZMod 4)) (DihedralGroup 4) C2 :=
  mk { toFun := rot, map_one' := rfl, map_mul' := by decide } parD
    (by unfold Function.Injective; decide) (by unfold Function.Surjective; decide) (by decide)

def arot (i : Multiplicative (ZMod 4)) : QuaternionGroup 2 := .a i.toAdd

def parQ : QuaternionGroup 2 →* C2 where
  toFun
    | .a _ => 1
    | .xa _ => τ
  map_one' := rfl
  map_mul' := by decide

/-- `Q8`. -/
def Equat : GroupExtension (Multiplicative (ZMod 4)) (QuaternionGroup 2) C2 :=
  mk { toFun := arot, map_one' := rfl, map_mul' := by decide } parQ
    (by unfold Function.Injective; decide) (by unfold Function.Surjective; decide) (by decide)

abbrev V := ZMod 2 × ZMod 2

/-- `C2 × C2 × C2`. -/
def F0 : GroupExtension (Multiplicative V) (Multiplicative V × C2) C2 :=
  mk (MonoidHom.inl _ _) (MonoidHom.snd _ _) (fun _ _ h => congrArg Prod.fst h)
    (fun x => ⟨(1, x), rfl⟩) (by
      intro g
      constructor
      · intro h
        exact ⟨g.1, Prod.ext rfl (Eq.symm h)⟩
      · rintro ⟨a, rfl⟩
        rfl)

def two4 : ZMod 2 →+ ZMod 4 where
  toFun x := 2 * (x.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

def par4 : ZMod 4 × ZMod 2 →+ ZMod 2 :=
  (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.comp (AddMonoidHom.fst _ _)

/-- `C4 × C2` over `V4`, three embeddings. -/
def F (k : V →+ ZMod 4 × ZMod 2) (hi : Function.Injective k)
    (h : ∀ g : ZMod 4 × ZMod 2, par4 g = 0 ↔ ∃ a, k a = g) :
    GroupExtension (Multiplicative V) (Multiplicative (ZMod 4 × ZMod 2)) C2 :=
  mk (AddMonoidHom.toMultiplicative k) (AddMonoidHom.toMultiplicative par4)
    (fun _ _ e => toAdd.injective (hi (ofAdd.injective e)))
    (by unfold Function.Surjective; decide) (fun g => h g.toAdd)

def k1 : V →+ ZMod 4 × ZMod 2 :=
  (two4.comp (AddMonoidHom.fst _ _)).prod (AddMonoidHom.snd _ _)
def k2 : V →+ ZMod 4 × ZMod 2 :=
  (two4.comp (AddMonoidHom.snd _ _)).prod (AddMonoidHom.fst _ _)
def k3 : V →+ ZMod 4 × ZMod 2 :=
  (two4.comp (AddMonoidHom.snd _ _)).prod (AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _)

def F1 := F k1 (by unfold Function.Injective; decide) (by decide)
def F2 := F k2 (by unfold Function.Injective; decide) (by decide)
def F3 := F k3 (by unfold Function.Injective; decide) (by decide)

def vd (v : Multiplicative V) : DihedralGroup 4 :=
  if v.toAdd = 0 then .r 0 else if v.toAdd = (1, 0) then .sr 0
  else if v.toAdd = (0, 1) then .sr 2 else .r 2

def parS : DihedralGroup 4 →* C2 where
  toFun
    | .r i => ofAdd (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) i)
    | .sr i => ofAdd (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) i)
  map_one' := by decide
  map_mul' := by decide

/-- `D4` over a four-group. -/
def Fswap : GroupExtension (Multiplicative V) (DihedralGroup 4) C2 :=
  mk { toFun := vd, map_one' := by decide, map_mul' := by decide } parS
    (by unfold Function.Injective; decide) (by unfold Function.Surjective; decide) (by decide)

/-- An action of `C2` is determined by the action of the generator. -/
lemma acts_of {A G : Type*} [AddCommGroup A] [Group G] [DistribMulAction C2 A]
    (S : GroupExtension (Multiplicative A) G C2) (σ : A → A) (hσ : ∀ a, τ • a = σ a)
    (h : ∀ (e : G) (a : A), e * inc S a * e⁻¹ = inc S (if S.rightHom e = 1 then a else σ a)) :
    Acts S := by
  refine ⟨fun e a => (h e a).trans (congrArg _ ?_)⟩
  rcases c2_cases (S.rightHom e) with k | k
  · rw [ite_eq_left k, k, one_smul]
  · rw [ite_eq_right (by rw [k]; decide), k, hσ]

lemma fix_of {A : Type*} [AddCommGroup A] [DistribMulAction C2 A] {a : A} (h : τ • a = a) :
    a ∈ fixed A (τ : C2) := h

/-! ## Exercise 2 -/

/-- x.grp.extensions.factor-sets.02.solution, part (a). -/
theorem ex02a [DistribMulAction C2 (ZMod 4)] (hact : ∀ a : ZMod 4, τ • a = a) :
    Nonempty (H2 C2 (ZMod 4) ≃+ ZMod 2) ∧ Acts E0 ∧ Acts E1 ∧ ¬ Nonempty (E0.Equiv E1) ∧
    ∀ (G : Type w) [Group G] (S : GroupExtension (Multiplicative (ZMod 4)) G C2) [Acts S],
      (Nonempty (S.Equiv E0) ∧ Nonempty (G ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 2))) ∨
      (Nonempty (S.Equiv E1) ∧ Nonempty (G ≃* Multiplicative (ZMod 8))) := by
  have h0 : Acts E0 := acts_of E0 id hact (by unfold inc; decide)
  have h1 : Acts E1 := acts_of E1 id hact (by unfold inc; decide)
  have g0 : E0.rightHom (1, τ) = τ := rfl
  have s0 : ((1, τ) : Multiplicative (ZMod 4) × C2) ^ 2 = inc E0 0 := by unfold inc; decide
  have g1 : E1.rightHom (ofAdd 1) = τ := by decide
  have s1 : (ofAdd 1 : Multiplicative (ZMod 8)) ^ 2 = inc E1 1 := by unfold inc; decide
  have ne : ¬ ∃ c : ZMod 4, c + τ • c = 1 - 0 := by
    simp only [hact]; decide
  have cover : ∀ a : ZMod 4, (∃ c : ZMod 4, c + τ • c = a - 0) ∨
      (∃ c : ZMod 4, c + τ • c = a - 1) := by
    simp only [hact]; decide
  let z0 : fixed (ZMod 4) (τ : C2) := ⟨0, fix_of (hact _)⟩
  let z1 : fixed (ZMod 4) (τ : C2) := ⟨1, fix_of (hact _)⟩
  refine ⟨two_classes z0 z1 ne (fun a _ => cover a), h0, h1, ?_, ?_⟩
  · rintro ⟨e⟩
    have := invariant e
    rw [cls_carry gen2 E0 _ z0 g0 (by rw [card2]; exact s0),
      cls_carry gen2 E1 _ z1 g1 (by rw [card2]; exact s1), eq_comm, carry_iff gen2] at this
    exact ne (by simpa only [norm2] using this)
  · intro G _ S _
    obtain ⟨g, a, hg, ha⟩ := data S
    rw [card2] at ha
    rcases cover a.1 with h | h
    · obtain ⟨e⟩ := equiv_of S E0 g _ a z0 hg ha g0 s0 h
      exact Or.inl ⟨⟨e⟩, ⟨e.toMulEquiv⟩⟩
    · obtain ⟨e⟩ := equiv_of S E1 g _ a z1 hg ha g1 s1 h
      exact Or.inr ⟨⟨e⟩, ⟨e.toMulEquiv⟩⟩

/-- x.grp.extensions.factor-sets.02.solution, part (b). -/
theorem ex02b [DistribMulAction C2 (ZMod 4)] (hact : ∀ a : ZMod 4, τ • a = -a) :
    Nonempty (H2 C2 (ZMod 4) ≃+ ZMod 2) ∧ Acts Edih ∧ Acts Equat ∧
    ¬ Nonempty (Edih.Equiv Equat) ∧
    ∀ (G : Type w) [Group G] (S : GroupExtension (Multiplicative (ZMod 4)) G C2) [Acts S],
      (Nonempty (S.Equiv Edih) ∧ Nonempty (G ≃* DihedralGroup 4)) ∨
      (Nonempty (S.Equiv Equat) ∧ Nonempty (G ≃* QuaternionGroup 2)) := by
  have h0 : Acts Edih := acts_of Edih (fun a => -a) hact (by unfold inc; decide)
  have h1 : Acts Equat := acts_of Equat (fun a => -a) hact (by unfold inc; decide)
  have g0 : Edih.rightHom (.sr 0) = τ := rfl
  have s0 : (.sr 0 : DihedralGroup 4) ^ 2 = inc Edih 0 := by unfold inc; decide
  have g1 : Equat.rightHom (.xa 0) = τ := rfl
  have s1 : (.xa 0 : QuaternionGroup 2) ^ 2 = inc Equat 2 := by unfold inc; decide
  have ne : ¬ ∃ c : ZMod 4, c + τ • c = 2 - 0 := by
    simp only [hact]; decide
  have cover : ∀ a : ZMod 4, τ • a = a → (∃ c : ZMod 4, c + τ • c = a - 0) ∨
      (∃ c : ZMod 4, c + τ • c = a - 2) := by
    simp only [hact]; decide
  let z0 : fixed (ZMod 4) (τ : C2) := ⟨0, fix_of (by rw [hact]; decide)⟩
  let z1 : fixed (ZMod 4) (τ : C2) := ⟨2, fix_of (by rw [hact]; decide)⟩
  refine ⟨two_classes z0 z1 ne cover, h0, h1, ?_, ?_⟩
  · rintro ⟨e⟩
    have := invariant e
    rw [cls_carry gen2 Edih _ z0 g0 (by rw [card2]; exact s0),
      cls_carry gen2 Equat _ z1 g1 (by rw [card2]; exact s1), eq_comm, carry_iff gen2] at this
    exact ne (by simpa only [norm2] using this)
  · intro G _ S _
    obtain ⟨g, a, hg, ha⟩ := data S
    rw [card2] at ha
    rcases cover a.1 a.2 with h | h
    · obtain ⟨e⟩ := equiv_of S Edih g _ a z0 hg ha g0 s0 h
      exact Or.inl ⟨⟨e⟩, ⟨e.toMulEquiv⟩⟩
    · obtain ⟨e⟩ := equiv_of S Equat g _ a z1 hg ha g1 s1 h
      exact Or.inr ⟨⟨e⟩, ⟨e.toMulEquiv⟩⟩

/-- x.grp.extensions.factor-sets.02.solution, part (c). -/
theorem ex02c [DistribMulAction C2 V] (hact : ∀ a : V, τ • a = a) :
    Nonempty (H2 C2 V ≃+ V) ∧ Acts F0 ∧ Acts F1 ∧ Acts F2 ∧ Acts F3 ∧
    (¬ Nonempty (F0.Equiv F1) ∧ ¬ Nonempty (F0.Equiv F2) ∧ ¬ Nonempty (F0.Equiv F3) ∧
      ¬ Nonempty (F1.Equiv F2) ∧ ¬ Nonempty (F1.Equiv F3) ∧ ¬ Nonempty (F2.Equiv F3)) ∧
    ∀ (G : Type w) [Group G] (S : GroupExtension (Multiplicative V) G C2) [Acts S],
      (Nonempty (S.Equiv F0) ∧
        Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2))) ∨
      ((Nonempty (S.Equiv F1) ∨ Nonempty (S.Equiv F2) ∨ Nonempty (S.Equiv F3)) ∧
        Nonempty (G ≃* Multiplicative (ZMod 4 × ZMod 2))) := by
  have h0 : Acts F0 := acts_of F0 id hact (by unfold inc; decide)
  have h1 : Acts F1 := acts_of F1 id hact (by unfold inc; decide)
  have h2 : Acts F2 := acts_of F2 id hact (by unfold inc; decide)
  have h3 : Acts F3 := acts_of F3 id hact (by unfold inc; decide)
  have nz : ∀ c : V, c + τ • c = 0 := by simp only [hact]; decide
  let z (a : V) : fixed V (τ : C2) := ⟨a, fix_of (hact _)⟩
  have iso : Nonempty (H2 C2 V ≃+ V) := by
    let ψ : V →+ H2 C2 V := (QuotientAddGroup.mk' (B2 C2 V)).comp ((carryCocycle gen2).comp
      { toFun := z, map_zero' := rfl, map_add' := fun _ _ => rfl })
    have bij : Function.Bijective ψ := by
      constructor
      · intro a b h
        obtain ⟨c, hc⟩ := (carry_iff gen2 (z a) (z b)).1 h
        rw [norm2, nz] at hc
        exact sub_eq_zero.1 hc.symm
      · intro h
        obtain ⟨a, rfl⟩ := carry_all gen2 h
        exact ⟨a.1, rfl⟩
    exact ⟨(AddEquiv.ofBijective ψ bij).symm⟩
  have four : ∀ v : V, v = 0 ∨ v = (1, 0) ∨ v = (0, 1) ∨ v = (1, 1) := by decide
  have g0 : F0.rightHom (1, τ) = τ := rfl
  have s0 : ((1, τ) : Multiplicative V × C2) ^ 2 = inc F0 0 := by unfold inc; decide
  have g1 : F1.rightHom (ofAdd (1, 0)) = τ := by decide
  have s1 : (ofAdd (1, 0) : Multiplicative (ZMod 4 × ZMod 2)) ^ 2 = inc F1 (1, 0) := by
    unfold inc; decide
  have g2 : F2.rightHom (ofAdd (1, 0)) = τ := by decide
  have s2 : (ofAdd (1, 0) : Multiplicative (ZMod 4 × ZMod 2)) ^ 2 = inc F2 (0, 1) := by
    unfold inc; decide
  have g3 : F3.rightHom (ofAdd (1, 0)) = τ := by decide
  have s3 : (ofAdd (1, 0) : Multiplicative (ZMod 4 × ZMod 2)) ^ 2 = inc F3 (1, 1) := by
    unfold inc; decide
  have diff : ∀ a b : V, a ≠ b → ¬ ∃ c : V, c + τ • c = a - b := by
    rintro a b hab ⟨c, hc⟩
    rw [nz] at hc
    exact hab (sub_eq_zero.1 hc.symm)
  refine ⟨iso, h0, h1, h2, h3,
    ⟨not_equiv F0 F1 _ _ (z 0) (z (1, 0)) g0 s0 g1 s1 (diff 0 (1, 0) (by decide)),
     not_equiv F0 F2 _ _ (z 0) (z (0, 1)) g0 s0 g2 s2 (diff 0 (0, 1) (by decide)),
     not_equiv F0 F3 _ _ (z 0) (z (1, 1)) g0 s0 g3 s3 (diff 0 (1, 1) (by decide)),
     not_equiv F1 F2 _ _ (z (1, 0)) (z (0, 1)) g1 s1 g2 s2 (diff (1, 0) (0, 1) (by decide)),
     not_equiv F1 F3 _ _ (z (1, 0)) (z (1, 1)) g1 s1 g3 s3 (diff (1, 0) (1, 1) (by decide)),
     not_equiv F2 F3 _ _ (z (0, 1)) (z (1, 1)) g2 s2 g3 s3 (diff (0, 1) (1, 1) (by decide))⟩, ?_⟩
  intro G _ S _
  obtain ⟨g, a, hg, ha⟩ := data S
  rw [card2] at ha
  have key : ∀ b : V, a.1 = b → ∃ c : V, c + τ • c = a.1 - (z b).1 := fun b e =>
    ⟨0, by rw [nz]; change 0 = a.1 - b; rw [e, sub_self]⟩
  rcases four a.1 with h | h | h | h
  · obtain ⟨e⟩ := equiv_of S F0 g _ a (z 0) hg ha g0 s0 (key _ h)
    exact Or.inl ⟨⟨e⟩, ⟨e.toMulEquiv⟩⟩
  · obtain ⟨e⟩ := equiv_of S F1 g _ a (z (1, 0)) hg ha g1 s1 (key _ h)
    exact Or.inr ⟨Or.inl ⟨e⟩, ⟨e.toMulEquiv⟩⟩
  · obtain ⟨e⟩ := equiv_of S F2 g _ a (z (0, 1)) hg ha g2 s2 (key _ h)
    exact Or.inr ⟨Or.inr (Or.inl ⟨e⟩), ⟨e.toMulEquiv⟩⟩
  · obtain ⟨e⟩ := equiv_of S F3 g _ a (z (1, 1)) hg ha g3 s3 (key _ h)
    exact Or.inr ⟨Or.inr (Or.inr ⟨e⟩), ⟨e.toMulEquiv⟩⟩

/-- x.grp.extensions.factor-sets.02.solution, part (d). -/
theorem ex02d [DistribMulAction C2 V] (hact : ∀ a : V, τ • a = (a.2, a.1)) :
    Subsingleton (H2 C2 V) ∧ Acts Fswap ∧
    ∀ (G : Type w) [Group G] (S : GroupExtension (Multiplicative V) G C2) [Acts S],
      Nonempty (S.Equiv Fswap) ∧ Nonempty (G ≃* DihedralGroup 4) := by
  have h0 : Acts Fswap := acts_of Fswap (fun a => (a.2, a.1)) hact (by unfold inc; decide)
  have norms : ∀ a : V, τ • a = a → ∀ b : V, τ • b = b → ∃ c : V, c + τ • c = a - b := by
    simp only [hact]; decide
  have g0 : Fswap.rightHom (.sr 1) = τ := by decide
  have s0 : (.sr 1 : DihedralGroup 4) ^ 2 = inc Fswap 0 := by unfold inc; decide
  refine ⟨⟨fun x y => ?_⟩, h0, ?_⟩
  · obtain ⟨a, rfl⟩ := carry_all gen2 x
    obtain ⟨b, rfl⟩ := carry_all gen2 y
    rw [carry_iff gen2]
    simpa only [norm2] using norms a.1 a.2 b.1 b.2
  · intro G _ S _
    obtain ⟨g, a, hg, ha⟩ := data S
    rw [card2] at ha
    obtain ⟨e⟩ := equiv_of S Fswap g _ a 0 hg ha g0 s0
      (norms a.1 a.2 0 (smul_zero _))
    exact ⟨⟨e⟩, ⟨e.toMulEquiv⟩⟩

/-- x.grp.extensions.factor-sets.02.solution, the last paragraph: every action of `C2` on `V4` is
trivial or is the swap after relabelling. Also the four actions above exist. -/
theorem ex02actions :
    (∀ [DistribMulAction C2 V], (∀ a : V, τ • a = a) ∨
      ∃ φ : V ≃+ V, ∀ a : V, φ (τ • a) = ((φ a).2, (φ a).1)) ∧
    (∃ _ : DistribMulAction C2 (ZMod 4), ∀ a : ZMod 4, τ • a = a) ∧
    (∃ _ : DistribMulAction C2 (ZMod 4), ∀ a : ZMod 4, τ • a = -a) ∧
    (∃ _ : DistribMulAction C2 V, ∀ a : V, τ • a = a) ∧
    (∃ _ : DistribMulAction C2 V, ∀ a : V, τ • a = (a.2, a.1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _
    have inv : ∀ a : V, τ • τ • a = a := by
      intro a
      have h : (τ : C2) * τ = 1 := by decide
      rw [smul_smul, h, one_smul]
    have dec : ∀ x y : V, ∀ a : V, a = a.1.val • (1, 0) + a.2.val • (0, 1) := by decide
    have form : ∀ a : V, τ • a = a.1.val • (τ • ((1, 0) : V)) + a.2.val • (τ • ((0, 1) : V)) := by
      intro a
      conv_lhs => rw [dec 0 0 a]
      rw [smul_add, smul_comm (τ : C2), smul_comm (τ : C2)]
    have main : ∀ x y : V,
        (∀ a : V, let f := fun a : V => a.1.val • x + a.2.val • y
          f (f a) = a) →
        (∀ a : V, a.1.val • x + a.2.val • y = a) ∨
        ∃ u v : V, (∀ a b : V, a.1.val • u + a.2.val • v = b.1.val • u + b.2.val • v → a = b) ∧
          ∀ a : V, (a.1.val • x + a.2.val • y).1.val • u + (a.1.val • x + a.2.val • y).2.val • v =
            ((a.1.val • u + a.2.val • v).2, (a.1.val • u + a.2.val • v).1) := by decide
    rcases main (τ • (1, 0)) (τ • (0, 1)) (fun a => by
      change (let b := a.1.val • (τ • ((1, 0) : V)) + a.2.val • (τ • ((0, 1) : V))
        b.1.val • (τ • ((1, 0) : V)) + b.2.val • (τ • ((0, 1) : V))) = a
      dsimp only
      rw [← form a, ← form (τ • a), inv]) with h | ⟨u, v, hinj, h⟩
    · exact Or.inl fun a => (form a).trans (h a)
    · right
      have add : ∀ a b u v : V, (a + b).1.val • u + (a + b).2.val • v =
          (a.1.val • u + a.2.val • v) + (b.1.val • u + b.2.val • v) := by decide
      let φ : V →+ V := AddMonoidHom.mk' (fun a => a.1.val • u + a.2.val • v) (fun a b => add a b u v)
      refine ⟨AddEquiv.ofBijective φ (Finite.injective_iff_bijective.1 fun a b e => hinj a b e),
        fun a => ?_⟩
      change (τ • a).1.val • u + (τ • a).2.val • v = _
      rw [form a]
      exact h a
  · exact ⟨actOf (AddMonoidHom.id _) (fun _ => rfl), fun a => actOf_tau _ _ a⟩
  · exact ⟨actOf (negAddMonoidHom) neg_neg, fun a => actOf_tau _ _ a⟩
  · exact ⟨actOf (AddMonoidHom.id _) (fun _ => rfl), fun a => actOf_tau _ _ a⟩
  · exact ⟨actOf (AddEquiv.prodComm (M := ZMod 2) (N := ZMod 2)).toAddMonoidHom (fun _ => rfl),
      fun a => actOf_tau _ _ a⟩

/-! ## Exercise 4 -/

def two2 : GroupExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4)) C2 :=
  mk (AddMonoidHom.toMultiplicative two4)
    (AddMonoidHom.toMultiplicative (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom)
    (by unfold Function.Injective; decide) (by unfold Function.Surjective; decide) (by decide)

lemma no_split {A G : Type*} [AddCommGroup A] [Group G] (S : GroupExtension (Multiplicative A) G C2)
    (h : ∀ g : G, S.rightHom g = τ → g ^ 2 ≠ 1) : ¬ Nonempty S.Splitting := by
  rintro ⟨s⟩
  refine h (s τ) (s.rightHom_splitting τ) ?_
  have : (τ : C2) ^ 2 = 1 := by decide
  rw [← map_pow, this, map_one]

/-- x.grp.extensions.factor-sets.04.solution. -/
theorem ex04 :
    ((∃ _ : DistribMulAction C2 V, ∀ a : V, τ • a = (a.2, a.1)) ∧ Nat.card V = 4 ∧
      ∀ [DistribMulAction C2 V], (∀ a : V, τ • a = (a.2, a.1)) →
      ∀ (G : Type w) [Group G] (S : GroupExtension (Multiplicative V) G C2) [Acts S],
        Nonempty S.Splitting) ∧
    (∀ k : ZMod 8, k = 3 ∨ k = 5 →
      (∃ _ : DistribMulAction C2 (ZMod 8), ∀ a : ZMod 8, τ • a = k * a) ∧
      ∀ [DistribMulAction C2 (ZMod 8)], (∀ a : ZMod 8, τ • a = k * a) →
      ∀ (G : Type w) [Group G] (S : GroupExtension (Multiplicative (ZMod 8)) G C2) [Acts S],
        Nonempty S.Splitting) ∧
    (∀ [DistribMulAction C2 (ZMod 2)], ∃ (G : Type) (_ : Group G)
      (S : GroupExtension (Multiplicative (ZMod 2)) G C2), Acts S ∧ ¬ Nonempty S.Splitting) ∧
    (∀ [DistribMulAction C2 (ZMod 4)], ∃ (G : Type) (_ : Group G)
      (S : GroupExtension (Multiplicative (ZMod 4)) G C2), Acts S ∧ ¬ Nonempty S.Splitting) := by
  refine ⟨⟨(ex02actions).2.2.2.2, by simp, ?_⟩, ?_, ?_, ?_⟩
  · intro _ hact G _ S _
    exact split_of (by simp only [hact]; decide) S
  · intro k hk
    constructor
    · have inv : ∀ a : ZMod 8, k * (k * a) = a := by
        rcases hk with rfl | rfl <;> decide
      exact ⟨actOf (AddMonoidHom.mulLeft k) inv, fun a => actOf_tau _ _ a⟩
    · intro _ hact G _ S _
      refine split_of ?_ S
      simp only [hact]
      rcases hk with rfl | rfl <;> decide
  · intro _
    have triv : ∀ a : ZMod 2, τ • a = a := by
      intro a
      have inv : τ • τ • a = a := by
        have h : (τ : C2) * τ = 1 := by decide
        rw [smul_smul, h, one_smul]
      have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases two a with rfl | rfl
      · exact smul_zero _
      · rcases two (τ • (1 : ZMod 2)) with h | h
        · rw [h, smul_zero] at inv
          exact absurd inv (by decide)
        · exact h
    refine ⟨_, inferInstance, two2, acts_of two2 id triv (by unfold inc; decide), no_split _ ?_⟩
    unfold two2 mk; decide
  · intro _
    have inv : τ • τ • (1 : ZMod 4) = 1 := by
      have h : (τ : C2) * τ = 1 := by decide
      rw [smul_smul, h, one_smul]
    have form : ∀ a : ZMod 4, τ • a = a.val • (τ • (1 : ZMod 4)) := by
      intro a
      have e : ∀ a : ZMod 4, a = a.val • (1 : ZMod 4) := by decide
      conv_lhs => rw [e a]
      rw [smul_comm]
    have key : ∀ k : ZMod 4, k.val • k = 1 → k = 1 ∨ k = -1 := by decide
    rcases key (τ • 1) (by rw [← form, inv]) with h | h
    · have triv : ∀ a : ZMod 4, τ • a = a := by
        intro a
        have e : ∀ a : ZMod 4, a.val • (1 : ZMod 4) = a := by decide
        rw [form, h, e]
      refine ⟨_, inferInstance, E1, acts_of E1 id triv (by unfold inc; decide), no_split _ ?_⟩
      unfold E1 mk; decide
    · have neg : ∀ a : ZMod 4, τ • a = -a := by
        intro a
        have e : ∀ a : ZMod 4, a.val • (-1 : ZMod 4) = -a := by decide
        rw [form, h, e]
      refine ⟨_, inferInstance, Equat, acts_of Equat (fun a => -a) neg (by unfold inc; decide),
        no_split _ ?_⟩
      unfold Equat mk; decide

/-! ## Exercise 5 -/

/-- x.grp.extensions.factor-sets.05.solution. -/
theorem ex05 {Q : Type u} {A : Type v} [Group Q] [AddCommGroup A] [DistribMulAction Q A] [Finite Q]
    [Finite A] (t : Q) (ht : ∀ q : Q, q ∈ Subgroup.zpowers t)
    (hco : Nat.Coprime (Nat.card A) (Nat.card Q)) :
    (∀ a : A, (∀ q : Q, q • a = a) ↔
      ∃ b : A, ∑ i ∈ Finset.range (Nat.card Q), t ^ i • b = a) ∧
    Subsingleton (H2 Q A) ∧
    ∀ (G : Type w) [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S],
      Nonempty S.Splitting := by
  have norms : ∀ a : A, a ∈ fixed A t → ∃ b : A, Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared.norm t b = a := by
    intro a ha
    have hfix := (fixed_iff ht a).1 ha
    let e : A ≃ A := nsmulCoprime hco
    have he (x : A) : e x = Nat.card Q • x := rfl
    refine ⟨e.symm a, ?_⟩
    have hb : Nat.card Q • e.symm a = a := by rw [← he, e.apply_symm_apply]
    have fb (q : Q) : q • e.symm a = e.symm a := by
      apply e.injective
      rw [he, he, smul_comm, hb, hfix]
    rw [Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared.norm, partialNorm_apply, Finset.sum_congr rfl (fun i _ => fb (t ^ i)), Finset.sum_const,
      Finset.card_range, hb]
  have sub : Subsingleton (H2 Q A) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := carry_all ht x
    obtain ⟨b, rfl⟩ := carry_all ht y
    rw [carry_iff ht]
    exact norms _ (sub_mem a.2 b.2)
  refine ⟨fun a => ?_, sub, fun G _ S _ => splits_of_cls S (Subsingleton.elim _ _)⟩
  constructor
  · intro h
    obtain ⟨b, hb⟩ := norms a ((fixed_iff ht a).2 h)
    exact ⟨b, by rw [← partialNorm_apply]; exact hb⟩
  · rintro ⟨b, rfl⟩
    rw [← partialNorm_apply]
    exact (fixed_iff ht _).1 (norm_mem b)

/-! ## Exercise 6 -/

/-- The function of the argument. -/
def f6 (x y : C2) : ZMod 4 := if x = τ ∧ y = τ then 1 else 0

/-- x.grp.extensions.factor-sets.06.solution. -/
theorem ex06 [DistribMulAction C2 (ZMod 4)] (hact : ∀ a : ZMod 4, τ • a = -a) :
    -- step (1)
    (∀ x, f6 1 x = 0 ∧ f6 x 1 = 0) ∧
    -- step (3): normalised functions satisfy the identity when an argument is trivial
    (∀ f : C2 → C2 → ZMod 4, (∀ x, f 1 x = 0 ∧ f x 1 = 0) → ∀ x y z : C2, x = 1 ∨ y = 1 ∨ z = 1 →
      x • f y z + f x (y * z) = f x y + f (x * y) z) ∧
    -- step (4) is wrong: the identity at (t, t, t)
    (τ • f6 τ τ + f6 τ (τ * τ) = -1 ∧ f6 τ τ + f6 (τ * τ) τ = 1 ∧ (-1 : ZMod 4) ≠ 1) ∧
    -- the product is not associative
    (let mul := fun p q : ZMod 4 × C2 => (p.1 + p.2 • q.1 + f6 p.2 q.2, p.2 * q.2);
      ¬ ∀ p q r, mul (mul p q) r = mul p (mul q r)) ∧
    -- steps (2) and (6): a normalised cocycle does give a group with these properties
    (∀ f : Z2 C2 (ZMod 4), Acts (Twist.ext' f) ∧
      (⟨0, τ⟩ : Twist f) * ⟨0, τ⟩ = ⟨f.1 τ τ, 1⟩) ∧
    -- the claim is false, in every group
    (∀ (G : Type w) [Group G] (N : Subgroup G) (g u : G), N = Subgroup.zpowers g → orderOf g = 4 →
      (∀ x ∉ N, x * g * x⁻¹ = g⁻¹) → u ∉ N → u ^ 2 ≠ g) ∧
    -- the classification by u^2, for an extension of this kind and a lift u of the generator
    (∀ (G : Type w) [Group G] (S : GroupExtension (Multiplicative (ZMod 4)) G C2) [Acts S] (u : G),
      S.rightHom u = τ →
      (u ^ 2 = inc S 2 → Nonempty (G ≃* QuaternionGroup 2)) ∧
      (u ^ 2 = inc S 0 → Nonempty (G ≃* DihedralGroup 4))) ∧
    -- what does happen: Q8 has square 2, D4 has square 0
    (Acts Equat ∧ (.xa 0 : QuaternionGroup 2) ^ 2 = inc Equat 2 ∧
      Acts Edih ∧ (.sr 0 : DihedralGroup 4) ^ 2 = inc Edih 0) := by
  have h1 : (τ : C2) * τ = 1 := by decide
  refine ⟨by unfold f6; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf x y z h
    rcases h with rfl | rfl | rfl
    · rw [one_smul, (hf _).1, (hf _).1, one_mul, zero_add, add_zero]
    · rw [(hf _).1, (hf _).2, smul_zero, one_mul, mul_one]
    · rw [(hf _).2, (hf _).2, smul_zero, mul_one, zero_add, add_zero]
  · refine ⟨?_, ?_, by decide⟩
    · rw [hact, h1]; decide
    · rw [h1]; decide
  · intro mul h
    have := congrArg Prod.fst (h (0, τ) (0, τ) (0, τ))
    have a1 : f6 τ τ = 1 := by decide
    have a2 : f6 1 τ = 0 := by decide
    have a3 : f6 τ 1 = 0 := by decide
    simp only [mul, smul_zero, add_zero, zero_add, h1, a1, a2, a3, one_smul] at this
    rw [hact] at this
    exact absurd this (by decide)
  · intro f
    refine ⟨inferInstance, Twist.ext ?_ h1⟩
    change (0 : ZMod 4) + τ • (0 : ZMod 4) + f.1 τ τ = f.1 τ τ
    rw [smul_zero, add_zero, zero_add]
  · intro G _ N g u _ hg hinv hu hsq
    have h := hinv u hu
    rw [← hsq] at h
    have e : u * u ^ 2 * u⁻¹ = u ^ 2 := by group
    rw [e, hsq] at h
    have : g ^ 2 = 1 := by
      rw [pow_two]
      nth_rewrite 2 [h]
      exact mul_inv_cancel g
    have := orderOf_dvd_of_pow_eq_one this
    rw [hg] at this
    omega
  · intro G _ S _ u hu
    have h0 : Acts Edih := acts_of Edih (fun a => -a) hact (by unfold inc; decide)
    have h1' : Acts Equat := acts_of Equat (fun a => -a) hact (by unfold inc; decide)
    have zero : ∀ a : ZMod 4, a - a = 0 → ∃ c : ZMod 4, c + τ • c = a - a :=
      fun a h => ⟨0, by rw [smul_zero, add_zero, h]⟩
    constructor
    · intro hsq
      let z : fixed (ZMod 4) (τ : C2) := ⟨2, fix_of (by rw [hact]; decide)⟩
      have s1 : (.xa 0 : QuaternionGroup 2) ^ 2 = inc Equat 2 := by unfold inc; decide
      obtain ⟨e⟩ := equiv_of S Equat u (.xa 0) z z hu hsq rfl s1 (zero 2 (sub_self _))
      exact ⟨e.toMulEquiv⟩
    · intro hsq
      let z : fixed (ZMod 4) (τ : C2) := ⟨0, fix_of (by rw [hact]; decide)⟩
      have s0 : (.sr 0 : DihedralGroup 4) ^ 2 = inc Edih 0 := by unfold inc; decide
      obtain ⟨e⟩ := equiv_of S Edih u (.sr 0) z z hu hsq rfl s0 (zero 0 (sub_self _))
      exact ⟨e.toMulEquiv⟩
  · exact ⟨acts_of Equat (fun a => -a) hact (by unfold inc; decide), by unfold inc; decide,
      acts_of Edih (fun a => -a) hact (by unfold inc; decide), by unfold inc; decide⟩

/-! ## Exercise 7 -/

/-- x.grp.extensions.factor-sets.07.solution: the missing step (2), its reason, and the whole
computation. -/
theorem ex07 {Q : Type u} {A : Type v} {G : Type w} [Group Q] [AddCommGroup A]
    [DistribMulAction Q A] [Group G] (S : GroupExtension (Multiplicative A) G Q) [Acts S]
    (s s' : S.Section) (c : Q → A) (hs' : ∀ x, s' x = inc S (c x) * s x) (x y : Q) :
    s x * inc S (c y) = inc S (x • c y) * s x ∧
    s' x * s' y * (s' (x * y))⁻¹ =
      inc S (c x) * inc S (x • c y) * s x * s y * (s (x * y))⁻¹ * (inc S (c (x * y)))⁻¹ ∧
    s' x * s' y * (s' (x * y))⁻¹ =
      inc S (c x + x • c y + factor s x y - c (x * y)) := by
  have m : s x * inc S (c y) = inc S (x • c y) * s x := by
    rw [move, act_eq]
  have two : s' x * s' y * (s' (x * y))⁻¹ =
      inc S (c x) * inc S (x • c y) * s x * s y * (s (x * y))⁻¹ * (inc S (c (x * y)))⁻¹ := by
    rw [hs' x, hs' y, hs' (x * y), mul_inv_rev]
    simp only [mul_assoc]
    rw [← mul_assoc (s x) (inc S (c y)), m, mul_assoc]
  refine ⟨m, two, two.trans ?_⟩
  rw [sub_eq_add_neg, inc_add, inc_add, inc_add, inc_neg, entry]
  simp only [mul_assoc]

/-! ## Exercise 1 -/

/-- x.grp.extensions.factor-sets.01.solution, parts (a) to (d). `ZMod 3` is `Q = G/A`, the map
`r ↦ r mod 3` is the projection, and `f s` is the factor set `s x + s y - s (x + y)`. -/
theorem ex01 :
    let π : ZMod 9 → ZMod 3 := ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)
    let s : ZMod 3 → ZMod 9 := ![0, 1, 2]
    let s' : ZMod 3 → ZMod 9 := ![0, 4, 2]
    let f : (ZMod 3 → ZMod 9) → ZMod 3 → ZMod 3 → ZMod 9 := fun s x y => s x + s y - s (x + y)
    let c : ZMod 3 → ZMod 9 := ![0, 3, 0]
    (∀ x, π (s x) = x ∧ π (s' x) = x) ∧
    (∀ x, f s 0 x = 0 ∧ f s x 0 = 0 ∧ f s' 0 x = 0 ∧ f s' x 0 = 0) ∧
    (f s 1 1 = 0 ∧ f s 1 2 = 3 ∧ f s 2 1 = 3 ∧ f s 2 2 = 3) ∧
    (f s' 1 1 = 6 ∧ f s' 1 2 = 6 ∧ f s' 2 1 = 6 ∧ f s' 2 2 = 0) ∧
    ((∀ x, c x ∈ ({0, 3, 6} : Set (ZMod 9))) ∧ c 0 = 0 ∧ (∀ x, c x = s' x - s x) ∧
      ∀ x y, f s' x y = f s x y + (c x + c y - c (x + y))) ∧
    (f s 1 1 + f s 2 1 = 3 ∧ f s' 1 1 + f s' 2 1 = 3) := by
  intro π s s' f c
  simp only [π, s, s', f, c, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨by decide, by decide, by decide, by decide, ⟨fun x => by fin_cases x <;> simp, by decide, fun x => by fin_cases x <;> rfl, by decide⟩,
    by decide⟩

/-! ## Cyclic kernel and quotient of prime order (Exercises 1 and 8) -/

abbrev C (p : ℕ) := Multiplicative (ZMod p)

section Prime
variable (p : ℕ) [Fact p.Prime]

lemma genp (q : C p) : q ∈ Subgroup.zpowers (ofAdd (1 : ZMod p) : C p) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨(q.toAdd.val : ℤ), ?_⟩
  apply toAdd.injective
  simp

lemma cardp : Nat.card (C p) = p := by
  change Nat.card (ZMod p) = p
  exact Nat.card_zmod p

variable [DistribMulAction (C p) (ZMod p)] (triv : ∀ (x : C p) (a : ZMod p), x • a = a)

/-- The value `a`, seen as a fixed element. -/
def fx : ZMod p →+ fixed (ZMod p) (ofAdd (1 : ZMod p) : C p) where
  toFun a := ⟨a, triv _ _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The carry cocycle `f_a`. -/
def car : ZMod p →+ Z2 (C p) (ZMod p) := (carryCocycle (genp p)).comp (fx p triv)

include triv in
lemma normp (c : ZMod p) : norm (ofAdd (1 : ZMod p) : C p) c = 0 := by
  rw [Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared.norm, partialNorm_apply, Finset.sum_congr rfl (fun i _ => triv _ c), Finset.sum_const,
    Finset.card_range, cardp, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

lemma car_bij : Function.Bijective
    ((QuotientAddGroup.mk' (B2 (C p) (ZMod p))).comp (car p triv)) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  constructor
  · intro a b h
    obtain ⟨c, hc⟩ := (carry_iff (genp p) (fx p triv a) (fx p triv b)).1 h
    rw [normp p triv] at hc
    exact sub_eq_zero.1 hc.symm
  · intro h
    obtain ⟨a, rfl⟩ := carry_all (genp p) h
    exact ⟨a.1, rfl⟩

lemma car_value (a : ZMod p) (i j : ℕ) (hi : i < p) (hj : j < p) :
    (car p triv a).1 (ofAdd (1 : ZMod p) ^ i) (ofAdd (1 : ZMod p) ^ j) =
      if p ≤ i + j then a else 0 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h := carryCocycle_pow (genp p) (fx p triv a) (i := i) (j := j)
    (by rw [cardp]; exact hi) (by rw [cardp]; exact hj)
  rw [cardp] at h
  exact h

/-- The middle group of an extension is read from its class. -/
lemma middle {G : Type w} [Group G] (S : GroupExtension (Multiplicative (ZMod p)) G (C p)) [Acts S]
    (a : ZMod p) (ha : cls S = (car p triv a : H2 (C p) (ZMod p))) :
    (a = 0 → Nonempty (G ≃* C p × C p)) ∧ (a ≠ 0 → Nonempty (G ≃* C (p ^ 2))) := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨g, hg⟩ := S.rightHom_surjective (ofAdd (1 : ZMod p))
  obtain ⟨b, hb⟩ := lift_power (t := (ofAdd (1 : ZMod p) : C p)) S hg
  have hcls := cls_carry (genp p) S g b hg hb
  rw [cardp] at hb
  have ab : b.1 = a := by
    obtain ⟨c, hc⟩ := (carry_iff (genp p) b (fx p triv a)).1 (hcls.symm.trans ha)
    rw [normp p triv] at hc
    exact sub_eq_zero.1 hc.symm
  rw [ab] at hb
  have cardG : Nat.card G = p ^ 2 := by
    have h1 := S.rightHom.ker.card_mul_index
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 S.rightHom_surjective, Subgroup.card_top,
      cardp, ← S.range_inl_eq_ker_rightHom] at h1
    rw [← h1, ← Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv]
    change Nat.card (ZMod p) * p = p ^ 2
    rw [Nat.card_zmod, pow_two]
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [cardG]; exact pow_ne_zero _ hp.ne_zero)
  constructor
  · intro h0
    rw [h0, inc_zero] at hb
    have central (x : ZMod p) (e : G) : Commute (inc S x) e := by
      have h := Acts.conj (S := S) e x
      rw [triv, mul_inv_eq_iff_eq_mul] at h
      exact h.symm
    have gpow (i j : ZMod p) : g ^ (i + j).val = g ^ i.val * g ^ j.val := by
      rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ hb]
    let φ : C p × C p →* G := MonoidHom.mk' (fun z => inc S z.1.toAdd * g ^ z.2.toAdd.val) (by
      intro z w
      change inc S (z.1.toAdd + w.1.toAdd) * g ^ (z.2.toAdd + w.2.toAdd).val =
        inc S z.1.toAdd * g ^ z.2.toAdd.val * (inc S w.1.toAdd * g ^ w.2.toAdd.val)
      rw [inc_add, gpow, mul_assoc, mul_assoc, ← mul_assoc (inc S w.1.toAdd),
        (central w.1.toAdd (g ^ z.2.toAdd.val)).eq, mul_assoc])
    have inj' : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      intro z hz
      have h1 := congrArg S.rightHom hz
      change S.rightHom (inc S z.1.toAdd * g ^ z.2.toAdd.val) = S.rightHom 1 at h1
      rw [map_mul, map_one, below, one_mul, map_pow, hg] at h1
      have h2 : z.2.toAdd = 0 := by
        have h3 := congrArg toAdd h1
        simpa using h3
      change inc S z.1.toAdd * g ^ z.2.toAdd.val = 1 at hz
      rw [h2, ZMod.val_zero, pow_zero, mul_one, ← inc_zero (S := S)] at hz
      exact Prod.ext (toAdd.injective (inj hz)) (toAdd.injective h2)
    have bij := (Nat.bijective_iff_injective_and_card φ).2 ⟨inj', by
      rw [cardG, Nat.card_prod, cardp, pow_two]⟩
    exact ⟨(MulEquiv.ofBijective φ bij).symm⟩
  · intro h0
    have o : orderOf g = p ^ 2 := by
      refine orderOf_eq_prime_pow (n := 1) ?_ ?_
      · rw [pow_one, hb, ← inc_zero (S := S)]
        exact fun h => h0 (inj h)
      · change g ^ p ^ 2 = 1
        have e : inc S a ^ p = 1 := by
          have h : inc S a ^ p = inc S (p • a) := (map_pow S.inl (ofAdd a) p).symm
          rw [h, nsmul_eq_mul, ZMod.natCast_self, zero_mul, inc_zero]
        rw [pow_two, pow_mul, hb, e]
    haveI : IsCyclic G := isCyclic_of_orderOf_eq_card g (o.trans cardG.symm)
    exact ⟨mulEquivOfCyclicCardEq (cardG.trans (show Nat.card (C (p ^ 2)) = p ^ 2 from Nat.card_zmod _).symm)⟩

end Prime

/-- x.grp.extensions.factor-sets.08.solution, parts (a) and (c), for every prime `p`; part (a) of
the exercise is `p = 3`. -/
theorem ex08ac (p : ℕ) [Fact p.Prime] [DistribMulAction (C p) (ZMod p)]
    (triv : ∀ (x : C p) (a : ZMod p), x • a = a) :
    -- the values of the carry cocycles, and addition
    (∀ (a : ZMod p) (i j : ℕ), i < p → j < p →
      (car p triv a).1 (ofAdd (1 : ZMod p) ^ i) (ofAdd (1 : ZMod p) ^ j) =
        if p ≤ i + j then a else 0) ∧
    (∀ a b : ZMod p, car p triv a + car p triv b = car p triv (a + b)) ∧
    -- there are exactly p classes, those of the f_a
    (∃ e : ZMod p ≃+ H2 (C p) (ZMod p), ∀ a, e a = (car p triv a : H2 (C p) (ZMod p))) ∧
    -- class 0 gives C_p × C_p, the others C_{p^2}
    (∀ (G : Type w) [Group G] (S : GroupExtension (Multiplicative (ZMod p)) G (C p)) [Acts S]
      (a : ZMod p), cls S = (car p triv a : H2 (C p) (ZMod p)) →
        (a = 0 → Nonempty (G ≃* C p × C p)) ∧ (a ≠ 0 → Nonempty (G ≃* C (p ^ 2)))) ∧
    -- each class is the class of an extension
    (∀ a : ZMod p, ∃ (G : Type) (_ : Group G)
      (S : GroupExtension (Multiplicative (ZMod p)) G (C p)) (_ : Acts S),
        cls S = (car p triv a : H2 (C p) (ZMod p))) := by
  refine ⟨car_value p triv, fun a b => (map_add _ a b).symm,
    ⟨AddEquiv.ofBijective _ (car_bij p triv), fun _ => rfl⟩,
    fun G _ S _ a h => middle p triv S a h, fun a => ?_⟩
  exact realised (car p triv a : H2 (C p) (ZMod p))

/-- x.grp.extensions.factor-sets.08.solution, part (a) with its arithmetic: `f_1 + f_2 = f_0`,
`f_1 + f_1 = f_2`, the two non-split classes are distinct and inverse to each other. -/
theorem ex08a [DistribMulAction (C 3) (ZMod 3)] (triv : ∀ (x : C 3) (a : ZMod 3), x • a = a) :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    car 3 triv 1 + car 3 triv 2 = car 3 triv 0 ∧ car 3 triv 1 + car 3 triv 1 = car 3 triv 2 ∧
    car 3 triv 0 = 0 ∧ Nat.card (H2 (C 3) (ZMod 3)) = 3 ∧
    (car 3 triv 1 : H2 (C 3) (ZMod 3)) ≠ car 3 triv 2 ∧
    (car 3 triv 2 : H2 (C 3) (ZMod 3)) = -(car 3 triv 1 : H2 (C 3) (ZMod 3)) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have z : car 3 triv 1 + car 3 triv 2 = car 3 triv 0 := by
    rw [← map_add]; exact congrArg _ rfl
  refine ⟨z, ?_, map_zero _, ?_, ?_, ?_⟩
  · rw [← map_add]; exact congrArg _ rfl
  · rw [← Nat.card_congr (Equiv.ofBijective _ (car_bij 3 triv)), Nat.card_zmod]
  · intro h
    exact absurd ((car_bij 3 triv).1 h) (by decide)
  · apply eq_neg_of_add_eq_zero_right
    rw [← QuotientAddGroup.mk_add, z, map_zero, QuotientAddGroup.mk_zero]

/-- x.grp.extensions.factor-sets.08.solution: the trivial action assumed above exists. -/
theorem ex08triv (p : ℕ) : ∃ _ : DistribMulAction (C p) (ZMod p), ∀ (x : C p) (a : ZMod p), x • a = a :=
  ⟨{ smul := fun _ a => a, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl,
     smul_zero := fun _ => rfl, smul_add := fun _ _ _ => rfl }, fun _ _ => rfl⟩

/-- x.grp.extensions.factor-sets.08.solution, part (b): the Baer sum. -/
theorem ex08b {Q : Type u} {A : Type v} {G : Type w} {G' : Type*} [Group Q] [AddCommGroup A]
    [DistribMulAction Q A] [Group G] [Group G']
    (S : GroupExtension (Multiplicative A) G Q) (S' : GroupExtension (Multiplicative A) G' Q)
    [Acts S] [Acts S'] (s : S.Section) (s' : S'.Section) (hs : s 1 = 1) (hs' : s' 1 = 1) :
    (D S S').Normal ∧ Acts (sum S S') ∧
    (∀ a, inc (sum S S') a = QuotientGroup.mk (pr (inc S a) 1 (by simp [below]))) ∧
    (∀ z : Pairs S S', (sum S S').rightHom (QuotientGroup.mk z) = S.rightHom z.1.1) ∧
    (∀ x, side s s' x = QuotientGroup.mk (pr (s x) (s' x) (by simp))) ∧ side s s' 1 = 1 ∧
    (∀ x y, factor (side s s') x y = factor s x y + factor s' x y) ∧
    cls (sum S S') = cls S + cls S' := by
  obtain ⟨h1, h2, h3, h4⟩ := extension S S'
  obtain ⟨k1, k2, k3⟩ := factors s s' hs hs'
  exact ⟨h1, h2, fun a => (h3 a).1, h4, k1, k2, k3, (classes S S').1⟩

def three9 : ZMod 3 →+ ZMod 9 where
  toFun x := 3 * (x.val : ZMod 9)
  map_zero' := by decide
  map_add' := by decide

def par9 : ZMod 9 →+ ZMod 3 := (ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)).toAddMonoidHom

/-- `Z/9` over its subgroup `{0, 3, 6}`. -/
def S9 : GroupExtension (Multiplicative (ZMod 3)) (C 9) (C 3) :=
  mk (AddMonoidHom.toMultiplicative three9) (AddMonoidHom.toMultiplicative par9)
    (by unfold Function.Injective; decide) (by unfold Function.Surjective; decide) (by decide)

/-- x.grp.extensions.factor-sets.01.solution, the closing remarks: `N = 0`, `H² ≅ A`, and `Z/9`
has the class of `3`, a generator. Here `C 3` is `Q`, the kernel is `ZMod 3 ≅ {0, 3, 6}` by
`a ↦ 3a`, so the class of `3` is that of `f_1`. -/
theorem ex01class [DistribMulAction (C 3) (ZMod 3)]
    (triv : ∀ (x : C 3) (a : ZMod 3), x • a = a) :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (∀ b : ZMod 3, Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared.norm (ofAdd (1 : ZMod 3) : C 3) b = 0) ∧
    Nonempty (ZMod 3 ≃+ H2 (C 3) (ZMod 3)) ∧
    (∀ x : ZMod 3, x ∈ AddSubgroup.zmultiples (1 : ZMod 3)) ∧
    ∃ S : GroupExtension (Multiplicative (ZMod 3)) (C 9) (C 3), ∃ _ : Acts S,
      inc S 1 = ofAdd (3 : ZMod 9) ∧
      (∀ g : C 9, S.rightHom g = ofAdd (ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3) g.toAdd)) ∧
      cls S = (car 3 triv 1 : H2 (C 3) (ZMod 3)) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hS : Acts S9 := by
    refine ⟨fun e a => ?_⟩
    rw [triv, mul_comm e, mul_inv_cancel_right]
  have g1 : S9.rightHom (ofAdd (1 : ZMod 9)) = ofAdd (1 : ZMod 3) := rfl
  have p3 : (ofAdd (1 : ZMod 9) : C 9) ^ Nat.card (C 3) = inc S9 (fx 3 triv 1).1 := by
    rw [cardp]
    rfl
  refine ⟨normp 3 triv, ⟨AddEquiv.ofBijective _ (car_bij 3 triv)⟩, fun x => ?_, S9, hS, ?_,
    fun _ => rfl, cls_carry (genp 3) S9 _ (fx 3 triv 1) g1 p3⟩
  · obtain ⟨n, hn⟩ := ZMod.intCast_surjective x
    exact ⟨n, by simpa using hn⟩
  · rfl

/-! ## Exercise 3 -/

/-- A kernel of a surjection onto `C2` which is a copy of `ℤ`. -/
lemma has_sub {H : Type*} [Group H] (i : Multiplicative ℤ →* H) (q : H →* C2)
    (hi : Function.Injective i) (hq : Function.Surjective q) (h : ∀ g, q g = 1 ↔ ∃ a, i a = g) :
    ∃ N : Subgroup H, N.Normal ∧ Nonempty (N ≃* Multiplicative ℤ) ∧ N.index = 2 := by
  have e : i.range = q.ker := by
    ext g
    rw [MonoidHom.mem_ker, h]
    rfl
  refine ⟨q.ker, inferInstance, ⟨(MulEquiv.subgroupCongr e.symm).trans
    (MonoidHom.ofInjective hi).symm⟩, ?_⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hq, Subgroup.card_top, card2]

def parInf : DihedralGroup 0 →* C2 where
  toFun
    | .r _ => 1
    | .sr _ => τ
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j)
    · rfl
    · change τ = 1 * τ; rw [one_mul]
    · change τ = τ * 1; rw [mul_one]
    · change (1 : C2) = τ * τ; decide

lemma three_have :
    (∃ N : Subgroup (Multiplicative ℤ), N.Normal ∧ Nonempty (N ≃* Multiplicative ℤ) ∧
      N.index = 2) ∧
    (∃ N : Subgroup (Multiplicative ℤ × C2), N.Normal ∧ Nonempty (N ≃* Multiplicative ℤ) ∧
      N.index = 2) ∧
    (∃ N : Subgroup (DihedralGroup 0), N.Normal ∧ Nonempty (N ≃* Multiplicative ℤ) ∧
      N.index = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine has_sub (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (2 : ℤ)))
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))) ?_ ?_ ?_
    · intro a b h
      have : (2 : ℤ) * a.toAdd = 2 * b.toAdd := congrArg toAdd h
      exact toAdd.injective (by omega)
    · intro x
      obtain ⟨n, hn⟩ := ZMod.intCast_surjective x.toAdd
      exact ⟨ofAdd n, congrArg ofAdd hn⟩
    · intro g
      have key : (g.toAdd : ZMod 2) = 0 ↔ (2 : ℤ) ∣ g.toAdd :=
        ZMod.intCast_zmod_eq_zero_iff_dvd _ 2
      constructor
      · intro h
        obtain ⟨k, hk⟩ := key.1 (congrArg toAdd h)
        exact ⟨ofAdd k, toAdd.injective hk.symm⟩
      · rintro ⟨a, rfl⟩
        have : (((2 : ℤ) * a.toAdd : ℤ) : ZMod 2) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨a.toAdd, rfl⟩
        exact congrArg ofAdd this
  · refine has_sub (MonoidHom.inl _ _) (MonoidHom.snd _ _) (fun _ _ h => congrArg Prod.fst h)
      (fun x => ⟨(1, x), rfl⟩) (fun g => ⟨fun h => ⟨g.1, Prod.ext rfl (Eq.symm h)⟩, ?_⟩)
    rintro ⟨a, rfl⟩
    rfl
  · let i : Multiplicative ℤ →* DihedralGroup 0 :=
      MonoidHom.mk' (fun a => DihedralGroup.r (a.toAdd : ZMod 0)) (fun _ _ => rfl)
    refine has_sub i parInf ?_ ?_ ?_
    · intro a b h
      exact toAdd.injective (DihedralGroup.r.inj h)
    · intro x
      rcases c2_cases x with rfl | rfl
      exacts [⟨.r 0, rfl⟩, ⟨.sr 0, rfl⟩]
    · rintro (j | j)
      · exact ⟨fun _ => ⟨ofAdd j, rfl⟩, fun _ => rfl⟩
      · constructor
        · intro h
          exact absurd h (show (τ : C2) ≠ 1 by decide)
        · rintro ⟨a, ha⟩
          exact absurd ha (by change DihedralGroup.r _ ≠ _; exact fun h => by cases h)

/-- x.grp.extensions.factor-sets.03.solution. -/
theorem ex03 :
    (∀ (G : Type w) [Group G],
      (∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* Multiplicative ℤ) ∧ N.index = 2) ↔
        Nonempty (G ≃* Multiplicative ℤ) ∨ Nonempty (G ≃* Multiplicative ℤ × Multiplicative (ZMod 2))
          ∨ Nonempty (G ≃* DihedralGroup 0)) ∧
    ¬ Nonempty (Multiplicative ℤ ≃* Multiplicative ℤ × Multiplicative (ZMod 2)) ∧
    ¬ Nonempty (Multiplicative ℤ ≃* DihedralGroup 0) ∧
    ¬ Nonempty (Multiplicative ℤ × Multiplicative (ZMod 2) ≃* DihedralGroup 0) := by
  have noncomm : ¬ ∀ x y : DihedralGroup 0, x * y = y * x := by
    intro h
    have h1 := h (.r (1 : ℤ)) (.sr (0 : ℤ))
    have h2 : ((0 : ℤ) - 1) = 0 + 1 := DihedralGroup.sr.inj h1
    omega
  have notZ : ∀ (H : Type) [Group H] (x : H), x ≠ 1 → x ^ 2 = 1 →
      ¬ Nonempty (Multiplicative ℤ ≃* H) := by
    rintro H _ x hx h2 ⟨e⟩
    have h : (e.symm x) ^ 2 = 1 := by rw [← map_pow, h2, map_one]
    have h' : (2 : ℕ) • (e.symm x).toAdd = 0 := congrArg toAdd h
    have : (e.symm x).toAdd = 0 := by rw [nsmul_eq_mul] at h'; omega
    apply hx
    have : e.symm x = 1 := toAdd.injective this
    rw [← e.apply_symm_apply x, this, map_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  swap
  · refine notZ _ (1, τ) ?_ ?_
    · exact fun h => absurd (congrArg Prod.snd h) (show (τ : C2) ≠ 1 by decide)
    · exact Prod.ext (one_pow _) (show (τ : C2) ^ 2 = 1 by decide)
  swap
  · refine notZ _ (.sr 0) ?_ ?_
    · rw [DihedralGroup.one_def]
      exact fun h => by cases h
    · rw [pow_two, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.one_def]
  swap
  · rintro ⟨e⟩
    refine noncomm fun x y => e.symm.injective ?_
    rw [map_mul, map_mul]
    exact mul_comm _ _
  intro G _
  constructor
  swap
  · have tr : ∀ (H : Type) [Group H], (G ≃* H) →
        (∃ N : Subgroup H, N.Normal ∧ Nonempty (N ≃* Multiplicative ℤ) ∧ N.index = 2) →
        ∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* Multiplicative ℤ) ∧ N.index = 2 := by
      rintro H _ e ⟨N, hN, ⟨f⟩, hi⟩
      refine ⟨N.comap e.toMonoidHom, hN.comap _, ⟨?_⟩, ?_⟩
      · have m : N.comap e.toMonoidHom = N.map e.symm.toMonoidHom :=
          Subgroup.comap_equiv_eq_map_symm e N
        exact ((MulEquiv.subgroupCongr m).trans (e.symm.subgroupMap N).symm).trans f
      · rw [N.index_comap_of_surjective (f := e.toMonoidHom) e.surjective]
        exact hi
    rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    exacts [tr _ e three_have.1, tr _ e three_have.2.1, tr _ e three_have.2.2]
  rintro ⟨N, hN, ⟨z⟩, hi⟩
  let j : Multiplicative ℤ →* G := N.subtype.comp z.symm.toMonoidHom
  have jinj : Function.Injective j := Subtype.val_injective.comp z.symm.injective
  let g : G := j (ofAdd 1)
  have jg (n : ℤ) : j (ofAdd n) = g ^ n := by
    have : (ofAdd n : Multiplicative ℤ) = ofAdd 1 ^ n := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [this, map_zpow]
  have mem (x : G) : x ∈ N ↔ ∃ n : ℤ, g ^ n = x := by
    constructor
    · intro hx
      refine ⟨(z ⟨x, hx⟩).toAdd, ?_⟩
      rw [← jg]
      change ((z.symm (z ⟨x, hx⟩) : N) : G) = x
      rw [z.symm_apply_apply]
    · rintro ⟨n, rfl⟩
      rw [← jg]
      exact (z.symm (ofAdd n)).2
  have gz (n : ℤ) (h : g ^ n = 1) : n = 0 := by
    rw [← jg, ← map_one j] at h
    exact congrArg toAdd (jinj h)
  have ginj (m n : ℤ) (h : g ^ m = g ^ n) : m = n := by
    have := gz (m - n) (by rw [zpow_sub, h, mul_inv_cancel])
    omega
  have gN (n : ℤ) : g ^ n ∈ N := (mem _).2 ⟨n, rfl⟩
  have gmem : g ∈ N := by simpa using gN 1
  obtain ⟨u, hu⟩ : ∃ u : G, u ∉ N := by
    by_contra h
    push Not at h
    have : N = ⊤ := (Subgroup.eq_top_iff' _).2 h
    rw [this, Subgroup.index_top] at hi
    omega
  have out (x : G) (hx : x ∉ N) : x * u⁻¹ ∈ N := by
    rw [Subgroup.mul_mem_iff_of_index_two hi, inv_mem_iff]
    exact ⟨fun h => absurd h hx, fun h => absurd h hu⟩
  have sq : u ^ 2 ∈ N := Subgroup.sq_mem_of_index_two hi u
  obtain ⟨a, ha⟩ := (mem _).1 sq
  obtain ⟨k, hk⟩ := (mem _).1 (hN.conj_mem g gmem u)
  obtain ⟨m, hm⟩ := (mem _).1 (hN.conj_mem g gmem u⁻¹)
  rw [inv_inv] at hm
  have conj (n : ℤ) : u * g ^ n * u⁻¹ = g ^ (k * n) := by
    rw [← conj_zpow, ← hk, ← zpow_mul]
  have km : k * m = 1 := by
    apply ginj
    rw [← conj, hm, zpow_one]
    group
  rcases Int.eq_one_or_neg_one_of_mul_eq_one km with k1 | k1
  · have cug : Commute u g := by
      have h := conj 1
      rw [zpow_one, mul_one, k1, zpow_one, mul_inv_eq_iff_eq_mul] at h
      exact h
    obtain ⟨b, hb | hb⟩ := Int.even_or_odd' a
    all_goals
      have cv (n : ℤ) : Commute (u * g ^ (-b)) (g ^ n) :=
        (cug.zpow_right n).mul_left ((Commute.refl g).zpow_zpow (-b) n)
      have v2 : (u * g ^ (-b)) ^ 2 = g ^ (a - 2 * b) := by
        rw [(cug.zpow_right (-b)).mul_pow, ← ha, ← zpow_natCast (g ^ (-b)), ← zpow_mul, ← zpow_add]
        congr 1
        push_cast
        ring
      have vN : u * g ^ (-b) ∉ N := fun h =>
        hu ((mul_mem_cancel_right (gN (-b))).1 h)
      have outv (x : G) (hx : x ∉ N) : x * (u * g ^ (-b))⁻¹ ∈ N := by
        rw [Subgroup.mul_mem_iff_of_index_two hi, inv_mem_iff]
        exact ⟨fun h => absurd h hx, fun h => absurd h vN⟩
      generalize u * g ^ (-b) = v at cv v2 vN outv
    · -- even square: the direct product
      right; left
      rw [show a - 2 * b = 0 by omega, zpow_zero] at v2
      have vpow (i l : ZMod 2) : v ^ (i + l).val = v ^ i.val * v ^ l.val := by
        rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ v2]
      let φ : Multiplicative ℤ × C2 →* G := MonoidHom.mk' (fun p => g ^ p.1.toAdd * v ^ p.2.toAdd.val)
        (by
          intro p q
          change g ^ (p.1.toAdd + q.1.toAdd) * v ^ (p.2.toAdd + q.2.toAdd).val =
            g ^ p.1.toAdd * v ^ p.2.toAdd.val * (g ^ q.1.toAdd * v ^ q.2.toAdd.val)
          rw [zpow_add, vpow, mul_assoc, mul_assoc, ← mul_assoc (v ^ p.2.toAdd.val),
            ((cv q.1.toAdd).pow_left p.2.toAdd.val).eq, mul_assoc])
      have two : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
      have bij : Function.Bijective φ := by
        constructor
        · rw [injective_iff_map_eq_one]
          intro p hp
          change g ^ p.1.toAdd * v ^ p.2.toAdd.val = 1 at hp
          rcases two p.2.toAdd with h | h
          · rw [h, ZMod.val_zero, pow_zero, mul_one] at hp
            exact Prod.ext (toAdd.injective (gz _ hp)) (toAdd.injective h)
          · rw [h, ZMod.val_one, pow_one] at hp
            exact absurd ((Subgroup.mul_mem_cancel_left N (gN _)).1 (hp ▸ one_mem N)) vN
        · intro x
          by_cases hx : x ∈ N
          · obtain ⟨n, hn⟩ := (mem _).1 hx
            refine ⟨(ofAdd n, 1), ?_⟩
            change g ^ n * v ^ (0 : ZMod 2).val = x
            rw [ZMod.val_zero, pow_zero, mul_one, hn]
          · obtain ⟨n, hn⟩ := (mem _).1 (outv x hx)
            refine ⟨(ofAdd n, τ), ?_⟩
            change g ^ n * v ^ (1 : ZMod 2).val = x
            rw [ZMod.val_one, pow_one, hn, inv_mul_cancel_right]
      exact ⟨(MulEquiv.ofBijective φ bij).symm⟩
    · -- odd square: infinite cyclic
      left
      rw [show a - 2 * b = 1 by omega, zpow_one] at v2
      have vg (n : ℤ) : g ^ n = v ^ (2 * n) := by
        rw [zpow_mul, show v ^ (2 : ℤ) = g from (zpow_natCast v 2).trans v2]
      have vodd (n : ℤ) : v ^ (2 * n + 1) = g ^ n * v := by
        rw [zpow_add, ← vg, zpow_one]
      let φ : Multiplicative ℤ →* G := zpowersHom G v
      have bij : Function.Bijective φ := by
        constructor
        · rw [injective_iff_map_eq_one]
          intro p hp
          change v ^ p.toAdd = 1 at hp
          apply toAdd.injective
          change p.toAdd = 0
          obtain ⟨n, hn | hn⟩ := Int.even_or_odd' p.toAdd
          · rw [hn, ← vg] at hp
            have := gz _ hp
            omega
          · rw [hn, vodd] at hp
            exact absurd ((Subgroup.mul_mem_cancel_left N (gN n)).1 (hp ▸ one_mem N)) vN
        · intro x
          by_cases hx : x ∈ N
          · obtain ⟨n, hn⟩ := (mem _).1 hx
            exact ⟨ofAdd (2 * n), (vg n).symm.trans hn⟩
          · obtain ⟨n, hn⟩ := (mem _).1 (outv x hx)
            refine ⟨ofAdd (2 * n + 1), ?_⟩
            change v ^ (2 * n + 1) = x
            rw [vodd, hn, inv_mul_cancel_right]
      exact ⟨(MulEquiv.ofBijective φ bij).symm⟩
  · -- inversion: the infinite dihedral group
    right; right
    rw [k1] at conj
    have ug (n : ℤ) : u * g ^ n = g ^ (-n) * u := by
      have h := conj n
      rw [mul_inv_eq_iff_eq_mul, neg_one_mul] at h
      exact h
    have a0 : a = 0 := by
      have h := conj a
      rw [ha, neg_one_mul] at h
      have e : u * u ^ 2 * u⁻¹ = u ^ 2 := by group
      rw [e, ← ha] at h
      have := ginj _ _ h
      omega
    have u2 : u * u = 1 := by rw [← pow_two, ← ha, a0, zpow_zero]
    let F : DihedralGroup 0 → G
      | .r i => g ^ (show ℤ from i)
      | .sr i => u * g ^ (show ℤ from i)
    have hom (x y : DihedralGroup 0) : F (x * y) = F x * F y := by
      rcases x with x | x <;> rcases y with y | y
      · change g ^ ((show ℤ from x) + (show ℤ from y)) = g ^ (show ℤ from x) * g ^ (show ℤ from y)
        rw [zpow_add]
      · change u * g ^ ((show ℤ from y) - (show ℤ from x)) =
          g ^ (show ℤ from x) * (u * g ^ (show ℤ from y))
        rw [← mul_assoc, show g ^ (show ℤ from x) * u = u * g ^ (-(show ℤ from x)) by
          rw [ug, neg_neg], mul_assoc, ← zpow_add, neg_add_eq_sub]
      · change u * g ^ ((show ℤ from x) + (show ℤ from y)) =
          u * g ^ (show ℤ from x) * g ^ (show ℤ from y)
        rw [zpow_add, mul_assoc]
      · change g ^ ((show ℤ from y) - (show ℤ from x)) =
          u * g ^ (show ℤ from x) * (u * g ^ (show ℤ from y))
        rw [ug (show ℤ from x), mul_assoc, ← mul_assoc u u, u2, one_mul, ← zpow_add, neg_add_eq_sub]
    let φ : DihedralGroup 0 →* G := MonoidHom.mk' F hom
    have bij : Function.Bijective φ := by
      constructor
      · rw [injective_iff_map_eq_one]
        rintro (x | x) hx
        · have : (show ℤ from x) = 0 := gz _ hx
          rw [DihedralGroup.one_def]
          exact congrArg _ this
        · change u * g ^ (show ℤ from x) = 1 at hx
          exact absurd ((mul_mem_cancel_right (gN _)).1 (hx ▸ one_mem N)) hu
      · intro x
        by_cases hx : x ∈ N
        · obtain ⟨n, hn⟩ := (mem _).1 hx
          exact ⟨.r n, hn⟩
        · obtain ⟨n, hn⟩ := (mem _).1 (out x hx)
          refine ⟨.sr (-n : ℤ), ?_⟩
          change u * g ^ (-n) = x
          rw [ug, neg_neg, hn, inv_mul_cancel_right]
    exact ⟨(MulEquiv.ofBijective φ bij).symm⟩

/-! ## One declaration per atom -/

/-- x.grp.extensions.factor-sets.01.solution: `ex01` and `ex01class` together. -/
theorem atom01 : type_of% @ex01 ∧ type_of% @ex01class :=
  ⟨@ex01, @ex01class⟩

/-- x.grp.extensions.factor-sets.02.solution: parts (a) to (d) and the last paragraph. -/
theorem atom02 : type_of% @ex02a ∧ type_of% @ex02b ∧ type_of% @ex02c ∧ type_of% @ex02d ∧
    type_of% @ex02actions :=
  ⟨@ex02a, @ex02b, @ex02c, @ex02d, @ex02actions⟩

/-- x.grp.extensions.factor-sets.08.solution: `ex08ac`, `ex08a`, `ex08b` and `ex08triv` together. -/
theorem atom08 : type_of% @ex08ac ∧ type_of% @ex08a ∧ type_of% @ex08b ∧ type_of% @ex08triv :=
  ⟨@ex08ac, @ex08a, @ex08b, @ex08triv⟩

end

end Arche.Lessons.Sol.L5.B12

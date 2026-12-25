import Arche.Lessons.First.W2Structures.Clock
import Arche.Lessons.First.W2Structures.Diamond
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.OnceForAll
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.Isomorphisms
open Arche.Lessons.First.W2Structures.Signatures (latticeAlg latticeSig)
open Arche.Lessons.First.W2Structures.OneClass (GroupOps group_case)
open Arche.Lessons.First.W2Structures.IrreducibleGroups (abAlg abSig AbSym congSubgroup)
open Arche.Lessons.First.W2Structures.Clock (diff abHom mem_iff_dvd congSubgroup_diff)
open Arche.Lessons.First.W2Structures.Diamond (cuts cuts_bijective rel_iff_cuts IntervalClasses
  classes_intervals)

/-!
Certificates for the drills of `library/drills/dev.alg.structures.first.once-for-all.yaml`.

Algebras, homomorphisms (`Hom`), congruences (`Cong`), kernels, quotients and subalgebras are those of
`alg.universal.variety`. The hours are the elements of `ZMod 12`, as an algebra with `0`, `-` and `+`
(`abAlg`); `diff d` is the congruence "`d` divides the difference". The chain `1 < 2 < … < 6` is
`Fin 6` with the smaller and the larger of two elements (`latticeAlg`), so the number `k` of the text
is `k - 1` here.
-/

universe s u v w

/-! ### Classes -/

/-- The set of the classes of a relation. -/
def classes {X : Type u} (r : X → X → Prop) : Set (Set X) := Set.range fun x => {y | r x y}

/-- There are as many classes of "same value" as there are values. -/
lemma ncard_classes {X : Type u} {Y : Type v} (f : X → Y) :
    (classes fun x y => f x = f y).ncard = (Set.range f).ncard := by
  have e : (classes fun x y => f x = f y) = (fun v => {y | v = f y}) '' Set.range f := by
    rw [← Set.range_comp]
    rfl
  rw [e]
  refine Set.InjOn.ncard_image ?_
  rintro _ ⟨x, rfl⟩ v _ h
  exact ((Set.ext_iff.mp h x).mp rfl).symm

/-- The classes that `B` touches. -/
def touched {X : Type u} (r : X → X → Prop) (B : Set X) : Set (Set X) :=
  {C | C ∈ classes r ∧ (C ∩ B).Nonempty}

lemma touched_eq {X : Type u} {r : X → X → Prop} (e : Equivalence r) (B : Set X) :
    touched r B = (fun b => {y | r b y}) '' B := by
  ext C
  constructor
  · rintro ⟨⟨x, rfl⟩, b, hb, hB⟩
    exact ⟨b, hB, Set.ext fun y => ⟨e.trans hb, e.trans (e.symm hb)⟩⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, rfl⟩, b, e.refl b, hb⟩

/-- The classes of the relation `α` inside `B`, as subsets of the whole algebra. -/
def inside {σ : Signature.{s}} {A : Alg.{s, u} σ} (α : Cong A) (B : Subalg A) : Set (Set A) :=
  (fun C => Subtype.val '' C) '' classes (restrict α B).rel

lemma ncard_inside {σ : Signature.{s}} {A : Alg.{s, u} σ} (α : Cong A) (B : Subalg A) :
    (classes (restrict α B).rel).ncard = (inside α B).ncard :=
  (Set.ncard_image_of_injective _ (Set.image_injective.mpr Subtype.val_injective)).symm

lemma inside_eq {σ : Signature.{s}} {A : Alg.{s, u} σ} (α : Cong A) (B : Subalg A) :
    inside α B = (fun b => {y | y ∈ B.set ∧ α.rel b y}) '' B.set := by
  have key (b : B.set) : Subtype.val '' {y : B.set | (restrict α B).rel b y} =
      {y | y ∈ B.set ∧ α.rel b.1 y} := by
    ext y
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨z.2, hz⟩, fun h => ⟨⟨y, h.1⟩, h.2, rfl⟩⟩
  ext C
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b.1, b.2, (key b).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨⟨b, hb⟩, rfl⟩, key ⟨b, hb⟩⟩

/-- If a homomorphism with the kernel `α` reaches everything, the quotient by `α` is its target. -/
lemma iso_of_ker {σ : Signature.{s}} {A : Alg.{s, u} σ} {B : Alg.{s, v} σ} {α : Cong A}
    (f : Hom A B) (e : ∀ a b, α.rel a b ↔ f a = f b) (sur : Function.Surjective f) :
    Isomorphic α.quotient B := by
  have e' : α = ker f := cong_ext e
  obtain ⟨F, hF⟩ := (exists_factor_iff α f).mpr (e' ▸ cong_le_refl _)
  refine ⟨F, (factor_injective_iff hF).mpr e', fun y => ?_⟩
  obtain ⟨a, rfl⟩ := sur y
  exact ⟨α.proj a, hF a⟩

/-- A map between chains that keeps the order respects the smaller and the larger. -/
def mono {K L : Type} [LinearOrder K] [LinearOrder L] (f : K → L) (hf : Monotone f) :
    Hom (latticeAlg K) (latticeAlg L) where
  toFun := f
  map_op
    | .meet, _ => hf.map_min
    | .join, _ => hf.map_max

/-! ### Classes and values -/

/-- Drill `dev.alg.structures.first.once-for-all/multiply-the-hours`. The numbers are `3`, `4`, `4`,
`3`. The values of `f` are `0, 8, 4` and then `0` again; its classes are the hours that agree modulo
`3`, four in each. The values of `g` are `0, 9, 6, 3`; its classes are the hours that agree modulo `4`,
three in each. -/
theorem multiply_the_hours :
    let f : ZMod 12 → ZMod 12 := fun x => 8 * x
    let g : ZMod 12 → ZMod 12 := fun x => 9 * x
    ((classes fun x y => f x = f y).ncard = 3 ∧ {y | f 5 = f y}.ncard = 4 ∧
      (classes fun x y => g x = g y).ncard = 4 ∧ {y | g 5 = g y}.ncard = 3) ∧
    ((f 0 = 0 ∧ f 1 = 8 ∧ f 2 = 4 ∧ ∀ x, f (x + 3) = f x) ∧ Set.range f = {0, 8, 4} ∧
      (∀ x y, f x = f y ↔ x.val % 3 = y.val % 3) ∧ ∀ x, {y | f x = f y}.ncard = 4) ∧
    (g 0 = 0 ∧ g 1 = 9 ∧ g 2 = 6 ∧ g 3 = 3 ∧ ∀ x, g (x + 4) = g x) ∧ Set.range g = {0, 9, 6, 3} ∧
      (∀ x y, g x = g y ↔ x.val % 4 = y.val % 4) ∧ ∀ x, {y | g x = g y}.ncard = 3 := by
  intro f g
  have rf : Set.range f = {0, 8, 4} := by
    ext v
    change (∃ x, 8 * x = v) ↔ v = 0 ∨ v = 8 ∨ v = 4
    revert v; decide
  have rg : Set.range g = {0, 9, 6, 3} := by
    ext v
    change (∃ x, 9 * x = v) ↔ v = 0 ∨ v = 9 ∨ v = 6 ∨ v = 3
    revert v; decide
  have cf (x : ZMod 12) : {y | f x = f y}.ncard = 4 := by
    have : {y | f x = f y} = ((Finset.univ.filter fun y => 8 * x = 8 * y : Finset (ZMod 12)) :
      Set (ZMod 12)) := by ext; simp [f]
    rw [this, Set.ncard_coe_finset]
    exact (by decide : ∀ x : ZMod 12, (Finset.univ.filter fun y => 8 * x = 8 * y).card = 4) x
  have cg (x : ZMod 12) : {y | g x = g y}.ncard = 3 := by
    have : {y | g x = g y} = ((Finset.univ.filter fun y => 9 * x = 9 * y : Finset (ZMod 12)) :
      Set (ZMod 12)) := by ext; simp [g]
    rw [this, Set.ncard_coe_finset]
    exact (by decide : ∀ x : ZMod 12, (Finset.univ.filter fun y => 9 * x = 9 * y).card = 3) x
  refine ⟨⟨?_, cf 5, ?_, cg 5⟩, ⟨by decide, rf, by decide, cf⟩, by decide, rg, by decide, cg⟩
  · rw [ncard_classes, rf]
    exact Set.ncard_eq_three.mpr ⟨0, 8, 4, by decide, by decide, by decide, rfl⟩
  · rw [ncard_classes, rg, show ({0, 9, 6, 3} : Set (ZMod 12)) =
      (({0, 9, 6, 3} : Finset (ZMod 12)) : Set (ZMod 12)) by simp, Set.ncard_coe_finset]
    decide

/-- `1 ↦ 1`, `2 ↦ 2` and all others to `3`. -/
def squash : Hom (latticeAlg (Fin 6)) (latticeAlg (Fin 3)) :=
  mono ![0, 1, 2, 2, 2, 2] (by unfold Monotone; decide)

/-- Six symbols without places. -/
def sixNames : Signature.{0} := ⟨Fin 6, fun _ => 0⟩

/-- Six elements, each with a name. -/
def named : Alg.{0, 0} sixNames := ⟨Fin 6, fun c _ => c⟩

/-- Three elements, with the names that `squash` gives them. -/
def namedImage : Alg.{0, 0} sixNames := ⟨Fin 3, fun c _ => (![0, 1, 2, 2, 2, 2] : Fin 6 → Fin 3) c⟩

def namedHom : Hom named namedImage := ⟨(![0, 1, 2, 2, 2, 2] : Fin 6 → Fin 3), fun _ _ => rfl⟩

lemma ncard_squash : (Set.range (![0, 1, 2, 2, 2, 2] : Fin 6 → Fin 3)).ncard = 3 := by
  have : Set.range (![0, 1, 2, 2, 2, 2] : Fin 6 → Fin 3) = Set.univ :=
    Set.range_eq_univ.mpr (by unfold Function.Surjective; decide)
  rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- If `A` has the operations of a group, all values are taken equally often. -/
lemma group_fibres {σ : Signature.{s}} {A : Alg.{s, u} σ} {B : Alg.{s, v} σ} [Group A]
    (hA : GroupOps A) (f : Hom A B) (h6 : Nat.card A = 6) (h3 : (Set.range f).ncard = 3) :
    ∀ b ∈ Set.range f, {a | f a = b}.ncard = 2 := by
  classical
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite A
  let N : Set A := {n | (ker f).rel n 1}
  have fib (a : A) : {x | f x = f a}.ncard = N.ncard := by
    have h : {x | f x = f a} = (fun n => a * n) '' N := by
      have := (group_case hA (ker f)).2.1 a
      ext x
      constructor
      · intro hx
        obtain ⟨n, hn, e⟩ := (Set.ext_iff.mp this x).mp (Eq.symm hx)
        exact ⟨n, hn, e.symm⟩
      · rintro ⟨n, hn, e⟩
        exact Eq.symm ((Set.ext_iff.mp this x).mpr ⟨n, hn, e.symm⟩)
    rw [h, Set.ncard_image_of_injective _ (mul_right_injective a)]
  have count := Finset.card_eq_sum_card_image f (Finset.univ : Finset A)
  have const : ∀ b ∈ Finset.univ.image f, (Finset.univ.filter fun a => f a = b).card = N.ncard := by
    intro b hb
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hb
    rw [← fib a, ← Set.ncard_coe_finset]
    simp
  rw [Finset.sum_congr rfl const, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card, h6, ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ,
    Set.image_univ, h3] at count
  rintro _ ⟨a, rfl⟩
  rw [fib a]
  omega

/-- Drill `dev.alg.structures.first.once-for-all/what-is-sure`. For algebras of any signature, if `A`
has six elements and the kernel of `f` has three classes, then options 0, 1 and 3 hold: the image has
three elements, `B` has at least three, and `[a] ↦ f a` is an isomorphism of the classes with the image.
Option 2 fails for the chain of the explanation, where `3` is taken four times, and holds if `A` is a
group, that is, if a product and the inverses of a group are among its operations. Option 4 fails if
every element has a name: then `A` is its only subalgebra. -/
theorem what_is_sure :
    (∀ (σ : Signature.{s}) (A : Alg.{s, u} σ) (B : Alg.{s, v} σ) (f : Hom A B), Nat.card A = 6 →
      (classes fun a a' => f a = f a').ncard = 3 →
        (Set.range f).ncard = 3 ∧ (3 : Cardinal) ≤ Cardinal.mk B ∧
        (Isomorphic (ker f).quotient f.range.alg ∧
          ∃ F : Hom (ker f).quotient f.range.alg,
            Function.Bijective F ∧ ∀ a, (F ((ker f).proj a)).1 = f a) ∧
        ∀ [Group A], GroupOps A → ∀ b ∈ Set.range f, {a | f a = b}.ncard = 2) ∧
    (Nat.card (latticeAlg (Fin 6)) = 6 ∧
      (classes fun a a' => squash a = squash a').ncard = 3 ∧
      (∀ a : Fin 6, squash a = (if a = 0 then 0 else if a = 1 then 1 else 2 : Fin 3)) ∧
      {a : Fin 6 | squash a = (2 : Fin 3)}.ncard = 4 ∧
      ¬ ∀ b ∈ Set.range squash, {a | squash a = b}.ncard = 2) ∧
    (∀ (σ : Signature.{s}) (A : Alg.{s, u} σ),
      (∀ a : A, ∃ c, σ.places c = 0 ∧ ∀ x, A.op c x = a) → ∀ U : Subalg A, U.set = Set.univ) ∧
    ∃ (σ : Signature.{0}) (A B : Alg.{0, 0} σ) (f : Hom A B), Nat.card A = 6 ∧
      (classes fun a a' => f a = f a').ncard = 3 ∧ (∀ a : A, ∃ c, σ.places c = 0 ∧ ∀ x, A.op c x = a) ∧
      ¬ ∃ U : Subalg A, U.set.ncard = 3 := by
  have only : ∀ (σ : Signature.{s}) (A : Alg.{s, u} σ),
      (∀ a : A, ∃ c, σ.places c = 0 ∧ ∀ x, A.op c x = a) → ∀ U : Subalg A, U.set = Set.univ := by
    intro σ A h U
    refine Set.eq_univ_of_forall fun a => ?_
    obtain ⟨c, hc, hx⟩ := h a
    have none (i : Fin (σ.places c)) : False := by have := i.2; omega
    exact hx (fun i => (none i).elim) ▸ U.closed c _ fun i => (none i).elim
  have four : {a : Fin 6 | squash a = (2 : Fin 3)}.ncard = 4 := by
    have : {a : Fin 6 | squash a = (2 : Fin 3)} = (({2, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
      ext a
      change (![0, 1, 2, 2, 2, 2] : Fin 6 → Fin 3) a = 2 ↔ a ∈ ({2, 3, 4, 5} : Finset (Fin 6))
      revert a; decide
    rw [this, Set.ncard_coe_finset]
    decide
  refine ⟨fun σ A B f h6 h3 => ?_, ⟨Nat.card_fin 6, (ncard_classes _).trans ncard_squash, ?_, four,
    fun h => ?_⟩, only, sixNames, named, namedImage, namedHom, Nat.card_fin 6,
    (ncard_classes _).trans ncard_squash, fun a => ⟨a, rfl, fun _ => rfl⟩, ?_⟩
  · have r3 : (Set.range f).ncard = 3 := (ncard_classes f).symm.trans h3
    obtain ⟨F, hF, e⟩ := (first f).2.2
    refine ⟨r3, ?_, ⟨⟨F, hF⟩, F, hF, e⟩, fun hA => group_fibres hA f h6 r3⟩
    have fin : (Set.range f).Finite := Set.finite_of_ncard_ne_zero (by omega)
    have := Set.cast_ncard fin
    rw [r3] at this
    exact (Nat.cast_ofNat.symm.trans this).trans_le (Cardinal.mk_set_le _)
  · change ∀ a : Fin 6, (![0, 1, 2, 2, 2, 2] : Fin 6 → Fin 3) a = _
    decide
  · have := h (2 : Fin 3) ⟨(2 : Fin 6), rfl⟩
    exact absurd (four.symm.trans this) (by norm_num)
  · rintro ⟨U, hU⟩
    have all : U.set = Set.univ := Set.eq_univ_of_forall fun a => U.closed a Fin.elim0 fun i => i.elim0
    rw [all, Set.ncard_univ] at hU
    exact absurd ((Nat.card_fin 6).symm.trans hU) (by norm_num)

/-! ### Which maps pass? -/

/-- Two hours are related if they agree modulo `4`. -/
def modFour : Setoid (ZMod 12) := Setoid.ker fun x => x.val % 4

/-- The map `f` gives a map on the classes. -/
def Passes {Y : Type u} (f : ZMod 12 → Y) : Prop :=
  ∃ F : Quotient modFour → Y, ∀ x, F (Quotient.mk modFour x) = f x

/-- A map passes if and only if it has the same value at `x` and at `x + 4`. -/
lemma passes_iff {Y : Type u} (f : ZMod 12 → Y) : Passes f ↔ ∀ x, f (x + 4) = f x := by
  constructor
  · rintro ⟨F, hF⟩ x
    rw [← hF, ← hF]
    refine congrArg F (Quotient.sound ?_)
    exact (by decide : ∀ x : ZMod 12, (x + 4).val % 4 = x.val % 4) x
  · intro h
    refine ⟨Quotient.lift f fun a b hab => ?_, fun _ => rfl⟩
    have : b = a ∨ b = a + 4 ∨ b = a + 4 + 4 :=
      (by decide : ∀ a b : ZMod 12, a.val % 4 = b.val % 4 → b = a ∨ b = a + 4 ∨ b = a + 4 + 4) a b hab
    rcases this with rfl | rfl | rfl
    · rfl
    · exact (h a).symm
    · rw [h, h]

/-- Drill `dev.alg.structures.first.once-for-all/which-maps-pass`. There are four classes. Options 0, 1
and 3 give a map on the classes, options 2 and 4 do not, by the hours `0` and `4`. Any map gives one
exactly if it does not separate related hours, or exactly if it has the same value at `x` and `x + 4`;
and then in one way only. -/
theorem which_maps_pass :
    (Passes (fun x => x.val % 2) ∧ Passes (fun x => 3 * x) ∧ ¬ Passes (fun x => x.val % 3) ∧
      Passes (fun x => 6 * x) ∧ ¬ Passes (fun x => 2 * x)) ∧
    (classes fun x y : ZMod 12 => modFour.r x y).ncard = 4 ∧
    (∀ (Y : Type u) (f : ZMod 12 → Y), (Passes f ↔ ∀ x, f (x + 4) = f x) ∧
      (Passes f ↔ ∀ x y, modFour.r x y → f x = f y) ∧
      ∀ F G : Quotient modFour → Y, (∀ x, F (Quotient.mk modFour x) = f x) →
        (∀ x, G (Quotient.mk modFour x) = f x) → F = G) ∧
    (∀ x : ZMod 12, (x + 4).val % 2 = x.val % 2 ∧ 3 * (x + 4) = 3 * x + 12 ∧ 3 * x + 12 = 3 * x ∧
      6 * (x + 4) = 6 * x + 24 ∧ 6 * x + 24 = 6 * x) ∧
    modFour.r 0 4 ∧ (0 : ZMod 12).val % 3 ≠ (4 : ZMod 12).val % 3 ∧
      (2 * 4 : ZMod 12) = 8 ∧ (8 : ZMod 12) ≠ 2 * 0 := by
  refine ⟨⟨(passes_iff _).mpr (by decide), (passes_iff _).mpr (by decide), ?_,
    (passes_iff _).mpr (by decide), ?_⟩, ?_, fun Y f => ⟨passes_iff f, ⟨?_, ?_⟩, ?_⟩, by decide,
    show (0 : ZMod 12).val % 4 = (4 : ZMod 12).val % 4 by decide, by decide, by decide, by decide⟩
  · exact fun h => absurd ((passes_iff _).mp h 0) (by decide)
  · exact fun h => absurd ((passes_iff _).mp h 0) (by decide)
  · refine (ncard_classes fun x : ZMod 12 => x.val % 4).trans ?_
    have : Set.range (fun x : ZMod 12 => x.val % 4) = ((Finset.range 4 : Finset ℕ) : Set ℕ) := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
      · intro h
        have h' : v < 4 := Finset.mem_range.mp h
        interval_cases v
        exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  · rintro ⟨F, hF⟩ x y h
    rw [← hF, ← hF]
    exact congrArg F (Quotient.sound h)
  · exact fun h => ⟨Quotient.lift f h, fun _ => rfl⟩
  · intro F G hF hG
    funext q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact (hF x).trans (hG x).symm

/-- The group of the hours. -/
abbrev Hours : Alg.{0, 0} abSig := abAlg (ZMod 12)

/-- `x ↦ c x`. -/
def times (c : ZMod 12) : Hom Hours Hours := abHom (AddMonoidHom.mulLeft c)

lemma times_apply (c x : ZMod 12) : times c x = (c * x : ZMod 12) := rfl

/-- Every homomorphism of the hours is `x ↦ c x` with `c = f 1`. -/
lemma eq_times (f : Hom Hours Hours) : f = times (f (1 : ZMod 12)) := by
  let g : ZMod 12 →+ ZMod 12 := AddMonoidHom.mk' f fun a b => f.map_op AbSym.add ![a, b]
  have key (x : ZMod 12) : g x = g 1 * x := by
    have := map_nsmul g x.val 1
    rwa [nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one, mul_comm] at this
  exact Hom.ext (funext key)

/-- The homomorphisms of the hours correspond to the hours. -/
def homEquiv : Hom Hours Hours ≃ ZMod 12 where
  toFun f := f (1 : ZMod 12)
  invFun := times
  left_inv f := (eq_times f).symm
  right_inv c := mul_one c

/-- The homomorphisms out of the quotient are those out of the whole that do not separate what `α`
relates. -/
lemma card_out {σ : Signature.{s}} {A : Alg.{s, u} σ} {B : Alg.{s, v} σ} (α : Cong A) :
    Nat.card (Hom α.quotient B) = {f : Hom A B | ∀ a b, α.rel a b → f a = f b}.ncard := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun F => ⟨F.comp α.proj, fun a b h => congrArg F ((α.proj_eq a b).mpr h)⟩) ⟨?_, ?_⟩)
  · intro F G h
    have h' : F.comp α.proj = G.comp α.proj := congrArg Subtype.val h
    exact factor_unique (f := F.comp α.proj) (fun _ => rfl)
      fun a => (congrArg (fun k : Hom A B => k a) h').symm
  · exact fun ⟨f, h⟩ => ⟨α.factor f h, rfl⟩

/-- The homomorphisms with a property are counted by the hours `c = f 1`. -/
lemma ncard_homs (p : Hom Hours Hours → Prop) (S : Finset (ZMod 12)) (h : ∀ c, p (times c) ↔ c ∈ S) :
    {f | p f}.ncard = S.card := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ homEquiv.injective]
  congr 1
  ext c
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (h _).mp (eq_times f ▸ hf)
  · exact fun hc => ⟨times c, (h c).mpr hc, homEquiv.right_inv c⟩

/-- For the divisors `d` of `12`, "`d` divides the difference" says that the hours agree modulo `d`. -/
lemma diff_rel : ∀ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), ∀ a b : ZMod 12,
    (diff (d : ZMod 12)).rel a b ↔ a.val % d = b.val % d := by
  have key : ∀ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), ∀ a b : ZMod 12,
      (∃ c, a - b = (d : ZMod 12) * c) ↔ a.val % d = b.val % d := by decide
  exact key

/-- Drill `dev.alg.structures.first.once-for-all/count-maps-out`. The numbers are `12`, `4` and `6`. The
homomorphisms are the maps `x ↦ c x` with `c = f 1`, one for each hour `c`. Such a map has the same
value at `x` and `x + 4` exactly if `4 c = 0`, so for `c = 0, 3, 6, 9`, and at `x` and `x + 6` exactly if
`6 c = 0`, so for the six even `c`. There are four homomorphisms from the group of the four classes, and
six from the group of the six classes. -/
theorem count_maps_out :
    (Nat.card (Hom Hours Hours) = 12 ∧
      {f : Hom Hours Hours | ∀ x y : ZMod 12, x.val % 4 = y.val % 4 → f x = f y}.ncard = 4 ∧
      {f : Hom Hours Hours | ∀ x y : ZMod 12, x.val % 6 = y.val % 6 → f x = f y}.ncard = 6) ∧
    ((∀ f : Hom Hours Hours, ∀ x : ZMod 12, f x = (show ZMod 12 from f (1 : ZMod 12)) * x) ∧
      ∀ c : ZMod 12, ∃! f : Hom Hours Hours, ∀ x : ZMod 12, f x = (c * x : ZMod 12)) ∧
    ((∀ f : Hom Hours Hours, (∀ x y : ZMod 12, x.val % 4 = y.val % 4 → f x = f y) ↔
        ∀ x : ZMod 12, f (x + 4 : ZMod 12) = f x) ∧
      (∀ f : Hom Hours Hours, (∀ x y : ZMod 12, x.val % 6 = y.val % 6 → f x = f y) ↔
        ∀ x : ZMod 12, f (x + 6 : ZMod 12) = f x)) ∧
    ((∀ c : ZMod 12, (∀ x, c * (x + 4) = c * x) ↔ 4 * c = 0) ∧
      (∀ c : ZMod 12, 4 * c = 0 ↔ c = 0 ∨ c = 3 ∨ c = 6 ∨ c = 9) ∧
      (∀ c : ZMod 12, (∀ x, c * (x + 6) = c * x) ↔ 6 * c = 0) ∧
      ∀ c : ZMod 12, 6 * c = 0 ↔ c.val % 2 = 0) ∧
    ((∀ a b : ZMod 12, (diff (4 : ZMod 12)).rel a b ↔ a.val % 4 = b.val % 4) ∧
      (classes (diff (4 : ZMod 12)).rel).ncard = 4 ∧
      Nat.card (Hom (diff (4 : ZMod 12)).quotient Hours) = 4) ∧
    (∀ a b : ZMod 12, (diff (6 : ZMod 12)).rel a b ↔ a.val % 6 = b.val % 6) ∧
      (classes (diff (6 : ZMod 12)).rel).ncard = 6 ∧
      Nat.card (Hom (diff (6 : ZMod 12)).quotient Hours) = 6 := by
  have r4 : ∀ a b : ZMod 12, (diff (4 : ZMod 12)).rel a b ↔ a.val % 4 = b.val % 4 :=
    diff_rel 4 (by decide)
  have r6 : ∀ a b : ZMod 12, (diff (6 : ZMod 12)).rel a b ↔ a.val % 6 = b.val % 6 :=
    diff_rel 6 (by decide)
  have n4 : {f : Hom Hours Hours | ∀ x y : ZMod 12, x.val % 4 = y.val % 4 → f x = f y}.ncard = 4 :=
    ncard_homs _ {0, 3, 6, 9} (by
      change ∀ c : ZMod 12, (∀ x y : ZMod 12, x.val % 4 = y.val % 4 → c * x = c * y) ↔ _
      decide)
  have n6 : {f : Hom Hours Hours | ∀ x y : ZMod 12, x.val % 6 = y.val % 6 → f x = f y}.ncard = 6 :=
    ncard_homs _ {0, 2, 4, 6, 8, 10} (by
      change ∀ c : ZMod 12, (∀ x y : ZMod 12, x.val % 6 = y.val % 6 → c * x = c * y) ↔ _
      decide)
  have count (d : ℕ) (S : Finset ℕ)
      (hS : ∀ v ∈ S, ∃ x : ZMod 12, x.val % d = v) (hS' : ∀ x : ZMod 12, x.val % d ∈ S) :
      (classes fun a b : ZMod 12 => a.val % d = b.val % d).ncard = S.card := by
    rw [ncard_classes, ← Set.ncard_coe_finset]
    congr 1
    ext v
    exact ⟨fun ⟨x, hx⟩ => hx ▸ hS' x, hS v⟩
  refine ⟨⟨(Nat.card_congr homEquiv).trans (Nat.card_zmod 12), n4, n6⟩,
    ⟨fun f x => congrArg (fun k : Hom Hours Hours => k x) (eq_times f), fun c =>
      ⟨times c, fun _ => rfl, fun f hf => Hom.ext (funext hf)⟩⟩,
    ⟨fun f => ?_, fun f => ?_⟩, by decide, ⟨r4, ?_, ?_⟩, r6, ?_, ?_⟩
  · rw [eq_times f]
    generalize f (1 : ZMod 12) = c
    revert c
    change ∀ c : ZMod 12, (∀ x y : ZMod 12, x.val % 4 = y.val % 4 → c * x = c * y) ↔
      ∀ x : ZMod 12, c * (x + 4) = c * x
    decide
  · rw [eq_times f]
    generalize f (1 : ZMod 12) = c
    revert c
    change ∀ c : ZMod 12, (∀ x y : ZMod 12, x.val % 6 = y.val % 6 → c * x = c * y) ↔
      ∀ x : ZMod 12, c * (x + 6) = c * x
    decide
  · rw [show (diff (4 : ZMod 12)).rel = fun a b : ZMod 12 => a.val % 4 = b.val % 4 from
      funext fun a => funext fun b => propext (r4 a b)]
    exact count 4 (Finset.range 4) (by decide) (by decide)
  · rw [card_out, ← n4]
    exact congrArg Set.ncard (Set.ext fun f =>
      ⟨fun h x y e => h x y ((r4 x y).mpr e), fun h x y e => h x y ((r4 x y).mp e)⟩)
  · rw [show (diff (6 : ZMod 12)).rel = fun a b : ZMod 12 => a.val % 6 = b.val % 6 from
      funext fun a => funext fun b => propext (r6 a b)]
    exact count 6 (Finset.range 6) (by decide) (by decide)
  · rw [card_out, ← n6]
    exact congrArg Set.ncard (Set.ext fun f =>
      ⟨fun h x y e => h x y ((r6 x y).mpr e), fun h x y e => h x y ((r6 x y).mp e)⟩)

/-! ### Touched classes -/

/-- The chain `1 < 2 < … < 6`. -/
abbrev Chain : Alg.{0, 0} latticeSig := latticeAlg (Fin 6)

/-- The congruence with the classes `{1, 2}`, `{3}`, `{4, 5, 6}`. -/
def cut : Cong Chain := ker (mono (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) (by unfold Monotone; decide))

lemma cut_rel (a b : Fin 6) : cut.rel a b ↔
    (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) a = (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) b := Iff.rfl

/-- The part `{2, 5, 6}`. -/
def part : Subalg Chain where
  set := ({1, 4, 5} : Set (Fin 6))
  closed
    | .meet, _, h => (by decide : ∀ x y : Fin 6, (x = 1 ∨ x = 4 ∨ x = 5) → (y = 1 ∨ y = 4 ∨ y = 5) →
        (x ⊓ y = 1 ∨ x ⊓ y = 4 ∨ x ⊓ y = 5)) _ _ (h (0 : Fin 2)) (h (1 : Fin 2))
    | .join, _, h => (by decide : ∀ x y : Fin 6, (x = 1 ∨ x = 4 ∨ x = 5) → (y = 1 ∨ y = 4 ∨ y = 5) →
        (x ⊔ y = 1 ∨ x ⊔ y = 4 ∨ x ⊔ y = 5)) _ _ (h (0 : Fin 2)) (h (1 : Fin 2))

/-- The first three elements to `0`, the last three to `1`. -/
def halves : Hom Chain (latticeAlg (Fin 2)) :=
  mono ![0, 0, 0, 1, 1, 1] (by unfold Monotone; decide)

lemma cut_class_low (a : Fin 6) (h : a = 0 ∨ a = 1) :
    {b : Fin 6 | cut.rel a b} = ({0, 1} : Set (Fin 6)) := by
  ext b
  change (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) a = (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) b ↔
    b = 0 ∨ b = 1
  revert a b; decide

lemma cut_class_mid : {b : Fin 6 | cut.rel (2 : Fin 6) b} = ({2} : Set (Fin 6)) := by
  ext b
  change (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) 2 = (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) b ↔ b = 2
  revert b; decide

lemma cut_class_high (a : Fin 6) (h : a = 3 ∨ a = 4 ∨ a = 5) :
    {b : Fin 6 | cut.rel a b} = ({3, 4, 5} : Set (Fin 6)) := by
  ext b
  change (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) a = (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) b ↔
    b = 3 ∨ b = 4 ∨ b = 5
  revert a b; decide

lemma cut_classes : classes cut.rel = ({{0, 1}, {2}, {3, 4, 5}} : Set (Set (Fin 6))) := by
  ext C
  constructor
  · rintro ⟨(a : Fin 6), rfl⟩
    rcases (by decide : ∀ a : Fin 6, (a = 0 ∨ a = 1) ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) a with
      h | rfl | h
    · exact Or.inl (cut_class_low a h)
    · exact Or.inr (Or.inl cut_class_mid)
    · exact Or.inr (Or.inr (cut_class_high a h))
  · rintro (rfl | rfl | rfl)
    · exact ⟨(0 : Fin 6), cut_class_low 0 (by decide)⟩
    · exact ⟨(2 : Fin 6), cut_class_mid⟩
    · exact ⟨(3 : Fin 6), cut_class_high 3 (by decide)⟩

/-- Drill `dev.alg.structures.first.once-for-all/touch-in-a-chain`. The numbers are `2`, `5`, `2`. The
part touches `{1, 2}` and `{4, 5, 6}`, with the union `{1, 2, 4, 5, 6}`; the classes inside it are `{2}`
and `{5, 6}`. The quotient of the part and that of the union are chains with two elements. -/
theorem touch_in_a_chain :
    ((touched cut.rel part.set).ncard = 2 ∧ (⋃₀ touched cut.rel part.set).ncard = 5 ∧
      (classes (restrict cut part).rel).ncard = 2) ∧
    (classes cut.rel = ({{0, 1}, {2}, {3, 4, 5}} : Set (Set (Fin 6))) ∧
      part.set = ({1, 4, 5} : Set (Fin 6))) ∧
    (touched cut.rel part.set = ({{0, 1}, {3, 4, 5}} : Set (Set (Fin 6))) ∧
      ⋃₀ touched cut.rel part.set = ({0, 1, 3, 4, 5} : Set (Fin 6)) ∧
      inside cut part = ({{1}, {4, 5}} : Set (Set (Fin 6)))) ∧
    (enlarge cut part).set = ⋃₀ touched cut.rel part.set ∧
      Isomorphic (restrict cut part).quotient (latticeAlg (Fin 2)) ∧
      Isomorphic (restrict cut (enlarge cut part)).quotient (latticeAlg (Fin 2)) := by
  have t : touched cut.rel part.set = ({{0, 1}, {3, 4, 5}} : Set (Set (Fin 6))) := by
    rw [touched_eq cut.equiv]
    change (fun b : Fin 6 => {y : Fin 6 | cut.rel b y}) '' ({1, 4, 5} : Set (Fin 6)) = _
    rw [Set.image_insert_eq, Set.image_pair, cut_class_low 1 (by decide),
      cut_class_high 4 (by decide), cut_class_high 5 (by decide), Set.pair_eq_singleton]
  have un : ⋃₀ touched cut.rel part.set = ({0, 1, 3, 4, 5} : Set (Fin 6)) := by
    refine (congrArg Set.sUnion t).trans ((Set.sUnion_pair _ _).trans ?_)
    ext (b : Fin 6)
    change ((b = 0 ∨ b = 1) ∨ b = 3 ∨ b = 4 ∨ b = 5) ↔ b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5
    exact or_assoc
  have ins : inside cut part = ({{1}, {4, 5}} : Set (Set (Fin 6))) := by
    have low : {y : Fin 6 | y ∈ part.set ∧ cut.rel (1 : Fin 6) y} = ({1} : Set (Fin 6)) := by
      ext b
      change ((b = 1 ∨ b = 4 ∨ b = 5) ∧ (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) 1 =
        (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) b) ↔ b = 1
      revert b; decide
    have high (a : Fin 6) (h : a = 4 ∨ a = 5) :
        {y : Fin 6 | y ∈ part.set ∧ cut.rel a y} = ({4, 5} : Set (Fin 6)) := by
      ext b
      change ((b = 1 ∨ b = 4 ∨ b = 5) ∧ (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) a =
        (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) b) ↔ b = 4 ∨ b = 5
      revert a b; decide
    rw [inside_eq]
    change (fun b : Fin 6 => {y : Fin 6 | y ∈ part.set ∧ cut.rel b y}) '' ({1, 4, 5} : Set (Fin 6)) = _
    rw [Set.image_insert_eq, Set.image_pair, low, high 4 (by decide), high 5 (by decide),
      Set.pair_eq_singleton]
  have big : (enlarge cut part).set = ⋃₀ touched cut.rel part.set := by
    rw [touched_eq cut.equiv]
    ext a
    constructor
    · rintro ⟨b, hb, h⟩
      exact ⟨_, ⟨b, hb, rfl⟩, cut.equiv.symm h⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, h⟩
      exact ⟨b, hb, cut.equiv.symm h⟩
  have two (D : Subalg Chain) (hD : D.set ⊆ ({0, 1, 3, 4, 5} : Set (Fin 6)))
      (h1 : (1 : Fin 6) ∈ D.set) (h4 : (4 : Fin 6) ∈ D.set) :
      Isomorphic (restrict cut D).quotient (latticeAlg (Fin 2)) := by
    refine iso_of_ker (halves.comp (incl D)) ?_ ?_
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      exact (by decide : ∀ a b : Fin 6, (a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 5) →
        (b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5) →
        ((![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) a = (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) b ↔
          (![0, 0, 0, 1, 1, 1] : Fin 6 → Fin 2) a = (![0, 0, 0, 1, 1, 1] : Fin 6 → Fin 2) b))
        a b (hD ha) (hD hb)
    · exact Fin.forall_fin_two.mpr ⟨⟨⟨_, h1⟩, rfl⟩, ⟨⟨_, h4⟩, rfl⟩⟩
  have m1 : (1 : Fin 6) ∈ part.set := Or.inl rfl
  have m4 : (4 : Fin 6) ∈ part.set := Or.inr (Or.inl rfl)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨cut_classes, rfl⟩, ⟨t, un, ins⟩, big, two part ?_ m1 m4,
    two _ (big.trans un).subset (subset_enlarge _ _ m1) (subset_enlarge _ _ m4)⟩
  · rw [t]
    refine Set.ncard_pair fun h => ?_
    exact absurd ((Set.ext_iff.mp h 0).mp (Or.inl rfl)) (by decide)
  · refine (congrArg Set.ncard un).trans ?_
    change ({0, 1, 3, 4, 5} : Set (Fin 6)).ncard = 5
    rw [show ({0, 1, 3, 4, 5} : Set (Fin 6)) =
      (({0, 1, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) by simp, Set.ncard_coe_finset]
    decide
  · rw [ncard_inside, ins]
    refine Set.ncard_pair fun h => ?_
    exact absurd ((Set.ext_iff.mp h 1).mp rfl) (by decide)
  · exact (by decide : ∀ a : Fin 6, (a = 1 ∨ a = 4 ∨ a = 5) →
      (a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 5))

/-- The part `{0, 4, 8}` of the hours. -/
def fours : Subalg Hours where
  set := ({0, 4, 8} : Set (ZMod 12))
  closed
    | .zero, _, _ => Or.inl rfl
    | .neg, _, h => (by decide : ∀ x : ZMod 12, (x = 0 ∨ x = 4 ∨ x = 8) →
        (-x = 0 ∨ -x = 4 ∨ -x = 8)) _ (h (0 : Fin 1))
    | .add, _, h => (by decide : ∀ x y : ZMod 12, (x = 0 ∨ x = 4 ∨ x = 8) →
        (y = 0 ∨ y = 4 ∨ y = 8) → (x + y = 0 ∨ x + y = 4 ∨ x + y = 8)) _ _
        (h (0 : Fin 2)) (h (1 : Fin 2))

/-- Drill `dev.alg.structures.first.once-for-all/touch-on-the-clock`. The numbers are `3`, `6`, `3`. The
class of an hour `a` is `{a, a + 6}`. The part touches `{0, 6}`, `{4, 10}` and `{2, 8}`, and their union
is the set of the even hours. Inside the part different hours are not related, so the classes are `{0}`,
`{4}` and `{8}`. Sending the class of `b` to the class of `b` matches them with the touched classes. -/
theorem touch_on_the_clock :
    let α := diff (6 : ZMod 12)
    ((touched α.rel fours.set).ncard = 3 ∧ (⋃₀ touched α.rel fours.set).ncard = 6 ∧
      (classes (restrict α fours).rel).ncard = 3) ∧
    ((∀ a b : ZMod 12, α.rel a b ↔ a.val % 6 = b.val % 6) ∧
      fours.set = ({0, 4, 8} : Set (ZMod 12)) ∧
      ∀ a : ZMod 12, {b : ZMod 12 | α.rel a b} = {a, a + 6}) ∧
    (touched α.rel fours.set = ({{0, 6}, {4, 10}, {2, 8}} : Set (Set (ZMod 12))) ∧
      ⋃₀ touched α.rel fours.set = {a : ZMod 12 | a.val % 2 = 0} ∧
      (∀ a ∈ fours.set, ∀ b ∈ fours.set, α.rel a b → a = b) ∧
      inside α fours = ({{0}, {4}, {8}} : Set (Set (ZMod 12)))) ∧
    Set.BijOn (fun b => {y | α.rel b y}) fours.set (touched α.rel fours.set) ∧
      ∃ F : Hom (restrict α fours).quotient (restrict α (enlarge α fours)).quotient,
        Function.Bijective F ∧ ∀ b : fours.alg, F ((restrict α fours).proj b) =
          (restrict α (enlarge α fours)).proj ⟨b.1, subset_enlarge α fours b.2⟩ := by
  intro α
  have rel : ∀ a b : ZMod 12, α.rel a b ↔ a.val % 6 = b.val % 6 := diff_rel 6 (by decide)
  have cls (a : ZMod 12) : {b : ZMod 12 | α.rel a b} = {a, a + 6} := by
    ext b
    refine (rel a b).trans ?_
    exact (by decide : ∀ a b : ZMod 12, a.val % 6 = b.val % 6 ↔ b = a ∨ b = a + 6) a b
  have sep : ∀ a ∈ fours.set, ∀ b ∈ fours.set, α.rel a b → a = b := fun a ha b hb h =>
    (by decide : ∀ a b : ZMod 12, (a = 0 ∨ a = 4 ∨ a = 8) → (b = 0 ∨ b = 4 ∨ b = 8) →
      a.val % 6 = b.val % 6 → a = b) a b ha hb ((rel a b).mp h)
  have t : touched α.rel fours.set = ({{0, 6}, {4, 10}, {2, 8}} : Set (Set (ZMod 12))) := by
    rw [touched_eq α.equiv]
    change (fun b : ZMod 12 => {y : ZMod 12 | α.rel b y}) '' ({0, 4, 8} : Set (ZMod 12)) = _
    rw [Set.image_insert_eq, Set.image_pair, cls, cls, cls, show (0 + 6 : ZMod 12) = 6 by decide,
      show (4 + 6 : ZMod 12) = 10 by decide, show (8 + 6 : ZMod 12) = 2 by decide, Set.pair_comm 8 2]
  have un : ⋃₀ touched α.rel fours.set = {a : ZMod 12 | a.val % 2 = 0} := by
    refine (congrArg Set.sUnion t).trans ?_
    change ⋃₀ ({{0, 6}, {4, 10}, {2, 8}} : Set (Set (ZMod 12))) = _
    rw [Set.sUnion_insert, Set.sUnion_pair]
    ext (b : ZMod 12)
    change ((b = 0 ∨ b = 6) ∨ (b = 4 ∨ b = 10) ∨ b = 2 ∨ b = 8) ↔ b.val % 2 = 0
    revert b; decide
  have ins : inside α fours = ({{0}, {4}, {8}} : Set (Set (ZMod 12))) := by
    have one (a : ZMod 12) (h : a ∈ fours.set) :
        {y : ZMod 12 | y ∈ fours.set ∧ α.rel a y} = ({a} : Set (ZMod 12)) :=
      Set.ext fun y => ⟨fun hy => (sep a h y hy.1 hy.2).symm, fun e => by
        rw [Set.mem_singleton_iff.mp e]; exact ⟨h, α.equiv.refl a⟩⟩
    rw [inside_eq]
    change (fun b : ZMod 12 => {y : ZMod 12 | y ∈ fours.set ∧ α.rel b y}) ''
      ({0, 4, 8} : Set (ZMod 12)) = _
    rw [Set.image_insert_eq, Set.image_pair, one 0 (Or.inl rfl), one 4 (Or.inr (Or.inl rfl)),
      one 8 (Or.inr (Or.inr rfl))]
  have bij : Set.BijOn (fun b => {y | α.rel b y}) fours.set (touched α.rel fours.set) := by
    rw [touched_eq α.equiv]
    refine Set.InjOn.bijOn_image fun a ha b hb h => sep a ha b hb ?_
    exact (Set.ext_iff.mp h b).mpr (α.equiv.refl b)
  have three : fours.set.ncard = 3 :=
    (Set.ncard_eq_three (s := ({0, 4, 8} : Set (ZMod 12)))).mpr
      ⟨0, 4, 8, by decide, by decide, by decide, rfl⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨rel, rfl, cls⟩, ⟨t, un, sep, ins⟩, bij, (second α fours).2⟩
  · rw [← bij.image_eq, bij.injOn.ncard_image, three]
  · refine (congrArg Set.ncard un).trans ?_
    change {a : ZMod 12 | a.val % 2 = 0}.ncard = 6
    rw [show {a : ZMod 12 | a.val % 2 = 0} =
      ((Finset.univ.filter fun a => a.val % 2 = 0 : Finset (ZMod 12)) : Set (ZMod 12)) by ext; simp,
      Set.ncard_coe_finset]
    decide
  · rw [ncard_inside, ins]
    exact (Set.ncard_eq_three (s := ({{0}, {4}, {8}} : Set (Set (ZMod 12))))).mpr
      ⟨{0}, {4}, {8}, fun h => absurd (Set.singleton_injective h) (by decide),
      fun h => absurd (Set.singleton_injective h) (by decide),
      fun h => absurd (Set.singleton_injective h) (by decide), rfl⟩

/-! ### Quotients of quotients -/

/-- Every congruence on the hours is "same modulo `d`" for a divisor `d` of `12`. -/
lemma cong_hours (β : Cong Hours) : ∃ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), β = diff (d : ZMod 12) := by
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp
    (AddSubgroup.isAddCyclic (congSubgroup β))
  obtain ⟨d, hd, h⟩ := (by decide : ∀ g : ZMod 12, ∃ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ),
    ∀ x : ZMod 12, (∃ c, x = g * c) ↔ ∃ c, x = (d : ZMod 12) * c) g
  refine ⟨d, hd, congSubgroup.injective ?_⟩
  rw [congSubgroup_diff, ← hg]
  ext x
  rw [mem_iff_dvd, mem_iff_dvd]
  exact h x

/-- "Same modulo `n`" is contained in "same modulo `d`" exactly if `d` divides `n`. -/
lemma diff_le : ∀ n ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), ∀ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ),
    (diff (n : ZMod 12) ≤ diff (d : ZMod 12) ↔ d ∣ n) := by
  intro n hn d hd
  constructor
  · intro h
    have := (diff_rel d hd _ _).mp (h (n : ZMod 12) (0 : ZMod 12)
      (show (n : ZMod 12) ∣ (n : ZMod 12) - 0 from ⟨1, by ring⟩))
    clear h
    revert n d; decide
  · rintro ⟨k, rfl⟩ a b h
    exact dvd_trans (⟨(k : ZMod 12), by push_cast; rfl⟩ : (d : ZMod 12) ∣ ((d * k : ℕ) : ZMod 12)) h

/-- The congruences above "same modulo `n`" are counted by the divisors of `n`. -/
lemma count_above (n : ℕ) (hn : n ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) (D : Finset ℕ)
    (hD : ∀ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), d ∣ n ↔ d ∈ D)
    (hD' : D ⊆ {1, 2, 3, 4, 6, 12}) :
    {β : Cong Hours | diff (n : ZMod 12) ≤ β} = (fun d : ℕ => diff (d : ZMod 12)) '' D ∧
      {β : Cong Hours | diff (n : ZMod 12) ≤ β}.ncard = D.card := by
  have e : {β : Cong Hours | diff (n : ZMod 12) ≤ β} = (fun d : ℕ => diff (d : ZMod 12)) '' D := by
    ext β
    constructor
    · intro h
      obtain ⟨d, hd, rfl⟩ := cong_hours β
      exact ⟨d, (hD d hd).mp ((diff_le n hn d hd).mp h), rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact (diff_le n hn d (hD' hd)).mpr ((hD d (hD' hd)).mpr hd)
  refine ⟨e, ?_⟩
  rw [e, ← Set.ncard_coe_finset]
  refine Set.InjOn.ncard_image ?_
  intro a ha b hb (h : diff (a : ZMod 12) = diff (b : ZMod 12))
  exact Nat.dvd_antisymm ((diff_le b (hD' hb) a (hD' ha)).mp (h ▸ cong_le_refl _))
    ((diff_le a (hD' ha) b (hD' hb)).mp (h ▸ cong_le_refl _))

/-- On a chain a congruence is larger exactly if it has fewer borders. -/
lemma le_iff_cuts {m : ℕ} (α β : Cong (latticeAlg (Fin (m + 1)))) :
    α ≤ β ↔ cuts β ⊆ cuts α := by
  constructor
  · exact fun h i hi hα => hi (h _ _ hα)
  · intro h
    have key {i j : Fin (m + 1)} (l : i ≤ j) (r : α.rel i j) : β.rel i j :=
      (rel_iff_cuts β l).mpr fun k hk => (rel_iff_cuts α l).mp r k (h hk)
    intro (i : Fin (m + 1)) (j : Fin (m + 1)) r
    rcases le_total i j with l | l
    · exact key l r
    · exact β.equiv.symm (key l (α.equiv.symm r))

/-- Drill `dev.alg.structures.first.once-for-all/count-coarser`. The numbers are `3`, `4` and `4`. The
congruences on the group of the hours are "same modulo `d`" for the divisors `d` of `12`, and "same modulo
`d`" contains "same modulo `n`" exactly if `d` divides `n`; so the ones above belong to `1, 2, 4` and to
`1, 2, 3, 6`. On the chain the classes of a congruence are intervals. `cuts β` is the set of the borders
between neighbours in different classes. The given congruence has two borders, after `2` and after `3`,
and each set of these two belongs to exactly one congruence that contains it. -/
theorem count_coarser :
    ({β : Cong Hours | diff (4 : ZMod 12) ≤ β}.ncard = 3 ∧
      {β : Cong Hours | diff (6 : ZMod 12) ≤ β}.ncard = 4 ∧
      {β : Cong Chain | cut ≤ β}.ncard = 4) ∧
    ((∀ d : ℕ, d ∣ 12 → ∀ a b : ZMod 12, (diff (d : ZMod 12)).rel a b ↔ a.val % d = b.val % d) ∧
      (∀ β : Cong Hours, ∃ d : ℕ, d ∣ 12 ∧ β = diff (d : ZMod 12)) ∧
      (∀ n d : ℕ, n ∣ 12 → d ∣ 12 → (diff (n : ZMod 12) ≤ diff (d : ZMod 12) ↔ d ∣ n)) ∧
      Nat.divisors 4 = {1, 2, 4} ∧ Nat.divisors 6 = {1, 2, 3, 6}) ∧
    classes cut.rel = ({{0, 1}, {2}, {3, 4, 5}} : Set (Set (Fin 6))) ∧
      (∀ β : Cong Chain, IntervalClasses (n := 6) β.rel) ∧
      cuts (m := 5) cut = {1, 2} ∧
      Set.BijOn (cuts (m := 5)) {β : Cong Chain | cut ≤ β} (𝒫 {1, 2}) := by
  have div (d : ℕ) : d ∣ 12 ↔ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by
    rw [show ({1, 2, 3, 4, 6, 12} : Finset ℕ) = Nat.divisors 12 by decide, Nat.mem_divisors]
    exact ⟨fun h => ⟨h, by norm_num⟩, fun h => h.1⟩
  have c : cuts (m := 5) cut = {1, 2} := by
    ext i
    change ¬ ((![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) i.castSucc =
      (![0, 0, 1, 2, 2, 2] : Fin 6 → Fin 3) i.succ) ↔ i = 1 ∨ i = 2
    revert i; decide
  have bij : Set.BijOn (cuts (m := 5)) {β : Cong Chain | cut ≤ β} (𝒫 {1, 2}) := by
    refine ⟨fun β h => c ▸ (le_iff_cuts (m := 5) cut β).mp h, cuts_bijective.1.injOn, fun S hS => ?_⟩
    obtain ⟨β, rfl⟩ := cuts_bijective.2 S
    exact ⟨β, (le_iff_cuts (m := 5) cut β).mpr (c.symm ▸ hS), rfl⟩
  refine ⟨⟨(count_above 4 (by decide) {1, 2, 4} (by decide) (by decide)).2,
    (count_above 6 (by decide) {1, 2, 3, 6} (by decide) (by decide)).2, ?_⟩,
    ⟨fun d hd => diff_rel d ((div d).mp hd), fun β => ?_,
      fun n d hn hd => diff_le n ((div n).mp hn) d ((div d).mp hd), by decide, by decide⟩,
    cut_classes, classes_intervals, c, bij⟩
  · rw [← bij.injOn.ncard_image, bij.image_eq, Set.ncard_powerset,
      Set.ncard_pair (by decide)]
    norm_num
  · obtain ⟨d, hd, h⟩ := cong_hours β
    exact ⟨d, (div d).mpr hd, h⟩

/-- Drill `dev.alg.structures.first.once-for-all/same-quotient`. The answer is no. On the pairs of
remainders modulo `2` the relations "same first entry" and "same second entry" are different
congruences, and both quotients are the group of the remainders modulo `2`. In every algebra `β`
contains `α` exactly if the projection to the classes of `β` passes to the classes of `α`. -/
theorem same_quotient :
    (¬ ∀ (σ : Signature.{0}) (A : Alg.{0, 0} σ) (α β : Cong A),
      Isomorphic α.quotient β.quotient → α = β) ∧
    (∃ α β : Cong (abAlg (ZMod 2 × ZMod 2)),
      (∀ p q : ZMod 2 × ZMod 2, α.rel p q ↔ p.1 = q.1) ∧
      (∀ p q : ZMod 2 × ZMod 2, β.rel p q ↔ p.2 = q.2) ∧
      Isomorphic α.quotient (abAlg (ZMod 2)) ∧ Isomorphic β.quotient (abAlg (ZMod 2)) ∧
      Isomorphic α.quotient β.quotient ∧ α ≠ β) ∧
    ∀ (σ : Signature.{s}) (A : Alg.{s, u} σ) (α β : Cong A),
      α ≤ β ↔ ∃ F : Hom α.quotient β.quotient, ∀ a, F (α.proj a) = β.proj a := by
  have ex : ∃ α β : Cong (abAlg (ZMod 2 × ZMod 2)),
      (∀ p q : ZMod 2 × ZMod 2, α.rel p q ↔ p.1 = q.1) ∧
      (∀ p q : ZMod 2 × ZMod 2, β.rel p q ↔ p.2 = q.2) ∧
      Isomorphic α.quotient (abAlg (ZMod 2)) ∧ Isomorphic β.quotient (abAlg (ZMod 2)) ∧
      Isomorphic α.quotient β.quotient ∧ α ≠ β := by
    let f := abHom (AddMonoidHom.fst (ZMod 2) (ZMod 2))
    let g := abHom (AddMonoidHom.snd (ZMod 2) (ZMod 2))
    have hf : Isomorphic (ker f).quotient (abAlg (ZMod 2)) :=
      iso_of_ker f (fun _ _ => Iff.rfl) fun x => ⟨(x, (0 : ZMod 2)), rfl⟩
    have hg : Isomorphic (ker g).quotient (abAlg (ZMod 2)) :=
      iso_of_ker g (fun _ _ => Iff.rfl) fun x => ⟨((0 : ZMod 2), x), rfl⟩
    refine ⟨ker f, ker g, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, hf, hg, ?_, fun h => ?_⟩
    · obtain ⟨F, hF⟩ := hf
      obtain ⟨G, hG⟩ := hg
      obtain ⟨K, hl, hr⟩ := exists_inverse G hG
      exact ⟨K.comp F, (Function.bijective_iff_has_inverse.mpr ⟨G, hr, hl⟩).comp hF⟩
    · have h1 : (ker f).rel ((0, 0) : ZMod 2 × ZMod 2) ((0, 1) : ZMod 2 × ZMod 2) := rfl
      rw [h] at h1
      have h2 : (0 : ZMod 2) = 1 := h1
      exact absurd h2 (by decide)
  refine ⟨fun h => ?_, ex, fun σ A α β => ?_⟩
  · obtain ⟨α, β, -, -, -, -, i, ne⟩ := ex
    exact ne (h _ _ α β i)
  · rw [exists_factor_iff, ker_proj]

end Arche.Drills.Items.OnceForAll

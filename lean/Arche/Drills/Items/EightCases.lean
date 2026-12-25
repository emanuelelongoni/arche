import Arche.Lessons.First.W2Structures.OneClass
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.PNat.Factors
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.EightCases
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.OneClass (LatSym latSig latAlg)

/-!
Certificates for the drills of `library/drills/dev.alg.structures.distributive.eight-cases.yaml`.

An equation between two expressions is a pair of terms, and `Holds A t t'` says that it is true for all
elements of `A`. The expressions in `∩` and `∪` are the terms of `latSig`, with the symbols `meet` and
`join`. The remainders modulo `n` are `ZMod n`, and a homomorphism from their group goes to any group,
written with `+` and not assumed to be commutative.
-/

universe s u v w x

/-! ### Windows -/

/-- The family of the remainders by the members of `F` tells any two different hours apart. -/
def SeesAll (F : List ℕ) : Prop := ∀ x < 12, ∀ y < 12, (∀ m ∈ F, x % m = y % m) → x = y

/-- The least common multiple of the members of a list. -/
def lcmOf (F : List ℕ) : ℕ := F.foldr Nat.lcm 1

lemma alike_iff (F : List ℕ) (a b : ℕ) :
    ((∀ m ∈ F, a % m = b % m) ↔ ∀ m ∈ F, (m : ℤ) ∣ b - a) ∧
      ((∀ m ∈ F, (m : ℤ) ∣ b - a) ↔ (lcmOf F : ℤ) ∣ b - a) := by
  refine ⟨forall₂_congr fun m _ => Nat.modEq_iff_dvd, ?_⟩
  simp only [Int.natCast_dvd]
  induction F with
  | nil => simp [lcmOf]
  | cons m F ih =>
    rw [List.forall_mem_cons, ih]
    exact Nat.lcm_dvd_iff.symm

/-- Drill `dev.alg.structures.distributive.eight-cases/which-remainders-see-all`. The families `4, 3`,
`6, 4` and `6, 4, 2` tell all hours apart; `6, 2` and `2, 3` do not, for `0` and `6` look alike in them.
For every family, two numbers look alike exactly if their difference is divisible by all members, and
exactly if it is divisible by the least common multiple. -/
theorem which_remainders_see_all :
    (SeesAll [4, 3] ∧ ¬ SeesAll [6, 2] ∧ SeesAll [6, 4] ∧ ¬ SeesAll [2, 3] ∧ SeesAll [6, 4, 2]) ∧
    ((∀ m ∈ [6, 2], 0 % m = 6 % m) ∧ ∀ m ∈ [2, 3], 0 % m = 6 % m) ∧
    (∀ (F : List ℕ) (a b : ℕ), ((∀ m ∈ F, a % m = b % m) ↔ ∀ m ∈ F, (m : ℤ) ∣ b - a) ∧
      ((∀ m ∈ F, (m : ℤ) ∣ b - a) ↔ (lcmOf F : ℤ) ∣ b - a)) ∧
    lcmOf [4, 3] = 12 ∧ lcmOf [6, 4] = 12 ∧ lcmOf [6, 4, 2] = 12 ∧ lcmOf [6, 2] = 6 ∧
      lcmOf [2, 3] = 6 := by
  refine ⟨?_, by decide, alike_iff, by decide, by decide, by decide, by decide, by decide⟩
  unfold SeesAll
  decide

/-- Drill `dev.alg.structures.distributive.eight-cases/law-in-the-windows`. Yes. If three homomorphisms
onto commutative groups together tell all elements of `G` apart, `G` is commutative. And for algebras
of any signature, any equation and any family of homomorphisms that together tell all elements apart,
an equation that holds in all the targets holds in the algebra. -/
theorem law_in_the_windows :
    (∀ (G : Type u) (H₁ H₂ H₃ : Type v) [Group G] [CommGroup H₁] [CommGroup H₂] [CommGroup H₃]
      (f₁ : G →* H₁) (f₂ : G →* H₂) (f₃ : G →* H₃),
      Function.Surjective f₁ → Function.Surjective f₂ → Function.Surjective f₃ →
      (∀ x y, x ≠ y → f₁ x ≠ f₁ y ∨ f₂ x ≠ f₂ y ∨ f₃ x ≠ f₃ y) → ∀ x y : G, x * y = y * x) ∧
    ∀ (σ : Signature.{s}) (A : Alg.{s, u} σ) (I : Type w) (B : I → Alg.{s, v} σ)
      (f : ∀ i, Hom A (B i)), (∀ a b : A, a ≠ b → ∃ i, f i a ≠ f i b) →
      ∀ (X : Type x) (t t' : Term σ X), (∀ i, Holds (B i) t t') → Holds A t t' := by
  constructor
  · intro G H₁ H₂ H₃ _ _ _ _ f₁ f₂ f₃ _ _ _ h x y
    by_contra ne
    rcases h _ _ ne with k | k | k <;> exact k (by rw [map_mul, map_mul, mul_comm])
  · intro σ A I B f h X t t' ht a
    by_contra ne
    obtain ⟨i, k⟩ := h _ _ ne
    exact k (by rw [(f i).map_value, (f i).map_value]; exact ht i _)

/-! ### Clocks -/

/-- `C_n` is one piece: two different elements have the same value under every homomorphism that is not
injective. -/
def OnePiece (n : ℕ) : Prop :=
  ∃ a b : ZMod n, a ≠ b ∧ ∀ (H : Type u) [AddGroup H] (f : ZMod n →+ H),
    ¬ Function.Injective f → f a = f b

/-- The elements that have the value of `0` under every homomorphism that glues two different
elements. -/
def sure (n : ℕ) : Set (ZMod n) :=
  {a | ∀ (H : Type u) [AddGroup H] (f : ZMod n →+ H), (∃ x y, x ≠ y ∧ f x = f y) → f a = f 0}

lemma glues_iff {n : ℕ} {H : Type u} [AddGroup H] (f : ZMod n →+ H) :
    (∃ x y, x ≠ y ∧ f x = f y) ↔ ¬ Function.Injective f := by
  simp only [Function.Injective, not_forall, exists_prop, and_comm]

/-- The elements with the value of `0` form a subgroup, and it has more than one element if two
different elements are glued. -/
lemma glued_subgroup {n : ℕ} {H : Type u} [AddGroup H] (f : ZMod n →+ H)
    (h : ¬ Function.Injective f) :
    ∃ K : AddSubgroup (ZMod n), (K : Set (ZMod n)) = {a | f a = f 0} ∧ K ≠ ⊥ :=
  ⟨f.ker, Set.ext fun a => by simp [AddMonoidHom.mem_ker], fun e => h ((f.ker_eq_bot_iff).mp e)⟩

/-- Two elements are always glued exactly if their difference is in all subgroups other than `{0}`. -/
lemma always_iff {n : ℕ} (a b : ZMod n) :
    (∀ (H : Type u) [AddGroup H] (f : ZMod n →+ H), ¬ Function.Injective f → f a = f b) ↔
      ∀ K : AddSubgroup (ZMod n), K ≠ ⊥ → a - b ∈ K := by
  constructor
  · intro h K hK
    let f : ZMod n →+ ULift.{u} (ZMod n ⧸ K) :=
      AddEquiv.ulift.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' K)
    have hf (x y : ZMod n) : f x = f y ↔ x - y ∈ K :=
      (AddEquiv.ulift.symm.injective.eq_iff).trans QuotientAddGroup.eq_iff_sub_mem
    refine (hf a b).mp (h _ f fun inj => hK ((AddSubgroup.eq_bot_iff_forall K).mpr fun x hx => ?_))
    exact inj ((hf x 0).mpr (by rwa [sub_zero]))
  · intro h H _ f hf
    have := h f.ker fun e => hf ((f.ker_eq_bot_iff).mp e)
    rwa [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this

lemma mem_sure {n : ℕ} (a : ZMod n) :
    a ∈ sure.{u} n ↔ ∀ K : AddSubgroup (ZMod n), K ≠ ⊥ → a ∈ K := by
  have := always_iff.{u} a 0
  rw [sub_zero] at this
  rw [← this]
  simp only [sure, glues_iff, Set.mem_ofPred_eq]

/-- If `c` is a multiple of every element other than `0`, it is in every subgroup other than `{0}`. -/
lemma mem_of_multiples {n : ℕ} {c : ZMod n} (h : ∀ x : ZMod n, x ≠ 0 → ∃ m : ZMod n, m * x = c)
    (K : AddSubgroup (ZMod n)) (hK : K ≠ ⊥) : c ∈ K := by
  obtain ⟨⟨x, hx⟩, ne'⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hK
  have ne : x ≠ 0 := fun e => ne' (Subtype.ext e)
  obtain ⟨m, rfl⟩ := h x ne
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective m
  rw [← zsmul_eq_mul]
  exact K.zsmul_mem hx k

lemma eight (K : AddSubgroup (ZMod 8)) : K ≠ ⊥ → 4 ∈ K := mem_of_multiples (by decide) K
lemma nine (K : AddSubgroup (ZMod 9)) : K ≠ ⊥ → 3 ∈ K := mem_of_multiples (by decide) K
lemma seven (K : AddSubgroup (ZMod 7)) (h : K ≠ ⊥) : K = ⊤ :=
  (AddSubgroup.eq_top_iff' K).mpr fun c =>
    mem_of_multiples ((by decide : ∀ c x : ZMod 7, x ≠ 0 → ∃ m : ZMod 7, m * x = c) c) K h

/-- If `c ≠ 0` is in every subgroup other than `{0}`, then `c` and `0` are the pair. -/
lemma onePiece_of {n : ℕ} (c : ZMod n) (hc : c ≠ 0)
    (h : ∀ K : AddSubgroup (ZMod n), K ≠ ⊥ → c ∈ K) : OnePiece.{u} n :=
  ⟨c, 0, hc, (always_iff c 0).mpr fun K hK => by rw [sub_zero]; exact h K hK⟩

/-- Remainder modulo `4` and modulo `3`. -/
def byFour : ZMod 12 →+ ZMod 4 := (ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4)).toAddMonoidHom
def byThree : ZMod 12 →+ ZMod 3 := (ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3)).toAddMonoidHom

lemma byFour_byThree : ∀ a b : ZMod 12, byFour a = byFour b → byThree a = byThree b → a = b := by
  change ∀ a b : ZMod 12, ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) a =
    ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) b → ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3) a =
    ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3) b → a = b
  decide

lemma byFour_not : ¬ Function.Injective byFour := fun h =>
  absurd (h (show byFour 0 = byFour 4 from
    (by decide : ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) 0 =
      ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) 4)))
    (by decide)

lemma byThree_not : ¬ Function.Injective byThree := fun h =>
  absurd (h (show byThree 0 = byThree 3 from
    (by decide : ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3) 0 =
      ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3) 3)))
    (by decide)

/-- Drill `dev.alg.structures.distributive.eight-cases/one-piece-clocks`. `C_n` is one piece for
`n = 8, 9, 7` and not for `n = 12, 1`. A homomorphism that is not injective glues `0` with a subgroup
other than `{0}`. Each such subgroup contains `4` for `n = 8`, contains `3` for `n = 9`, and is
everything for `n = 7`. For `n = 12` the remainders modulo `4` and modulo `3` are homomorphisms that are
not injective, and together they tell all elements apart. For `n = 1` there are no two elements. -/
theorem one_piece_clocks :
    (OnePiece.{u} 8 ∧ OnePiece.{u} 9 ∧ ¬ OnePiece.{u} 12 ∧ OnePiece.{u} 7 ∧ ¬ OnePiece.{u} 1) ∧
    (∀ (n : ℕ) (H : Type u) [AddGroup H] (f : ZMod n →+ H), ¬ Function.Injective f →
      ∃ K : AddSubgroup (ZMod n), (K : Set (ZMod n)) = {a | f a = f 0} ∧ K ≠ ⊥) ∧
    ((∀ K : AddSubgroup (ZMod 8), K ≠ ⊥ → 4 ∈ K) ∧ (∀ K : AddSubgroup (ZMod 9), K ≠ ⊥ → 3 ∈ K) ∧
      ∀ K : AddSubgroup (ZMod 7), K ≠ ⊥ → K = ⊤) ∧
    (¬ Function.Injective byFour ∧ ¬ Function.Injective byThree ∧
      (∀ a : ZMod 12, (byFour a).val = a.val % 4 ∧ (byThree a).val = a.val % 3) ∧
      ∀ a b : ZMod 12, byFour a = byFour b → byThree a = byThree b → a = b) ∧
    ∀ a b : ZMod 1, a = b := by
  refine ⟨⟨onePiece_of 4 (by decide) eight, onePiece_of 3 (by decide) nine, ?_,
    onePiece_of 1 (by decide) fun K h => seven K h ▸ AddSubgroup.mem_top _, ?_⟩,
    fun n H _ f hf => glued_subgroup f hf, ⟨eight, nine, seven⟩,
    ⟨byFour_not, byThree_not, ?_, byFour_byThree⟩, by decide⟩
  · rintro ⟨a, b, ne, h⟩
    have h' := (always_iff a b).mp h
    refine ne (byFour_byThree a b ?_ ?_)
    · exact (always_iff.{0} a b).mpr h' _ byFour byFour_not
    · exact (always_iff.{0} a b).mpr h' _ byThree byThree_not
  · rintro ⟨a, b, ne, -⟩
    exact ne ((by decide : ∀ a b : ZMod 1, a = b) a b)
  · change ∀ a : ZMod 12, (ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) a).val = a.val % 4 ∧
      (ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3) a).val = a.val % 3
    decide

/-- `x ↦ c x`. -/
def times {n : ℕ} (c : ZMod n) : ZMod n →+ ZMod n := AddMonoidHom.mulLeft c

/-- If a set `S` lies in every subgroup other than `{0}`, and is what one homomorphism `x ↦ d x` glues
with `0`, then it is what is always glued with `0`. -/
lemma sure_eq {n : ℕ} (d : ZMod n) (S : Finset (ZMod n)) (hS : ∀ a, times d a = times d 0 ↔ a ∈ S)
    (two : ∃ x ∈ S, x ≠ 0)
    (all : ∀ c ∈ S, ∀ x : ZMod n, x ≠ 0 → ∃ m : ZMod n, m * x = c) :
    sure.{u} n = S := by
  ext a
  rw [mem_sure]
  constructor
  · intro h
    obtain ⟨x, hx, ne⟩ := two
    have := h (times d).ker fun e => ne ((AddSubgroup.eq_bot_iff_forall _).mp e x
      (by rw [AddMonoidHom.mem_ker, (hS x).mpr hx, map_zero]))
    rw [AddMonoidHom.mem_ker] at this
    exact (hS a).mp (this.trans (map_zero _).symm)
  · exact fun ha K hK => mem_of_multiples (all a ha) K hK

/-- Drill `dev.alg.structures.distributive.eight-cases/always-glued-with-zero`. The numbers are `2`,
`3`, `5`, `1`: the elements that have the value of `0` under every homomorphism that glues two different
elements are `{0, 4}`, `{0, 9, 18}`, `{0, 5, 10, 15, 20}` and `{0}`. The elements with the value of `0`
always form a subgroup with more than one element. Each of the first three sets is all that some
homomorphism glues with `0`. For `6` both `{0, 3}` and `{0, 2, 4}` occur, with only `0` in common. -/
theorem always_glued_with_zero :
    ((sure.{u} 8).ncard = 2 ∧ (sure.{u} 27).ncard = 3 ∧ (sure.{u} 25).ncard = 5 ∧
      (sure.{u} 6).ncard = 1) ∧
    (sure.{u} 8 = {0, 4} ∧ sure.{u} 27 = {0, 9, 18} ∧ sure.{u} 25 = {0, 5, 10, 15, 20} ∧
      sure.{u} 6 = {0}) ∧
    (∀ (n : ℕ) (H : Type u) [AddGroup H] (f : ZMod n →+ H), (∃ x y, x ≠ y ∧ f x = f y) →
      ∃ K : AddSubgroup (ZMod n), (K : Set (ZMod n)) = {a | f a = f 0} ∧ ∃ a ∈ K, a ≠ 0) ∧
    ((∃ f : ZMod 8 →+ ZMod 8, {a | f a = f 0} = {0, 4}) ∧
      (∃ f : ZMod 27 →+ ZMod 27, {a | f a = f 0} = {0, 9, 18}) ∧
      ∃ f : ZMod 25 →+ ZMod 25, {a | f a = f 0} = {0, 5, 10, 15, 20}) ∧
    (∃ f : ZMod 6 →+ ZMod 6, {a | f a = f 0} = {0, 3}) ∧
      (∃ f : ZMod 6 →+ ZMod 6, {a | f a = f 0} = {0, 2, 4}) ∧
      ({0, 3} ∩ {0, 2, 4} : Set (ZMod 6)) = {0} := by
  have k8 : ∀ a : ZMod 8, 2 * a = 2 * 0 ↔ a ∈ ({0, 4} : Finset (ZMod 8)) := by decide
  have k27 : ∀ a : ZMod 27, 3 * a = 3 * 0 ↔ a ∈ ({0, 9, 18} : Finset (ZMod 27)) := by decide
  have k25 : ∀ a : ZMod 25, 5 * a = 5 * 0 ↔ a ∈ ({0, 5, 10, 15, 20} : Finset (ZMod 25)) := by decide
  have k6 : ∀ a : ZMod 6, 2 * a = 2 * 0 ↔ a ∈ ({0, 3} : Finset (ZMod 6)) := by decide
  have k6' : ∀ a : ZMod 6, 3 * a = 3 * 0 ↔ a ∈ ({0, 2, 4} : Finset (ZMod 6)) := by decide
  have occurs {n : ℕ} (d : ZMod n) (S : Finset (ZMod n)) (h : ∀ a, d * a = d * 0 ↔ a ∈ S) :
      ∃ f : ZMod n →+ ZMod n, {a | f a = f 0} = S := ⟨times d, Set.ext h⟩
  have meet : ({0, 3} ∩ {0, 2, 4} : Set (ZMod 6)) = {0} := by
    ext a
    change ((a = 0 ∨ a = 3) ∧ (a = 0 ∨ a = 2 ∨ a = 4)) ↔ a = 0
    revert a; decide
  have s8 : sure.{u} 8 = ({0, 4} : Finset (ZMod 8)) := sure_eq 2 _ k8 (by decide) (by decide)
  have s27 : sure.{u} 27 = ({0, 9, 18} : Finset (ZMod 27)) :=
    sure_eq 3 _ k27 (by decide) (by decide +kernel)
  have s25 : sure.{u} 25 = ({0, 5, 10, 15, 20} : Finset (ZMod 25)) :=
    sure_eq 5 _ k25 (by decide) (by decide +kernel)
  have s6 : sure.{u} 6 = {0} := by
    ext a
    rw [mem_sure]
    refine ⟨fun h => ?_, fun e K _ => (show a = 0 from e) ▸ K.zero_mem⟩
    have ker_mem (d x : ZMod 6) (hx : x ≠ 0) (e : d * x = 0) : d * a = 0 :=
      h (times d).ker fun b => hx ((AddSubgroup.eq_bot_iff_forall _).mp b x e)
    exact (by decide : ∀ a : ZMod 6, 2 * a = 0 → 3 * a = 0 → a = 0) a
      (ker_mem 2 3 (by decide) (by decide)) (ker_mem 3 2 (by decide) (by decide))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨by simp [s8], by simp [s27], by simp [s25], s6⟩, ?_,
    ⟨?_, ?_, ?_⟩, ?_, ?_, meet⟩
  · rw [s8, Set.ncard_coe_finset]; decide
  · rw [s27, Set.ncard_coe_finset]; decide
  · rw [s25, Set.ncard_coe_finset]; decide
  · rw [s6, Set.ncard_singleton]
  · intro n H _ f hf
    obtain ⟨K, e, hK⟩ := glued_subgroup f ((glues_iff f).mp hf)
    refine ⟨K, e, ?_⟩
    by_contra no
    push Not at no
    exact hK ((AddSubgroup.eq_bot_iff_forall K).mpr no)
  · simpa using occurs _ _ k8
  · simpa using occurs _ _ k27
  · simpa using occurs _ _ k25
  · simpa using occurs _ _ k6
  · simpa using occurs _ _ k6'

/-! ### Zeros and ones -/

/-- The chain `0 < 1`. -/
abbrev Two : Alg.{0, 0} latSig := latAlg (Fin 2)

/-- A question that respects both operations gives a homomorphism to `0 < 1`, which is `1` for "yes". -/
noncomputable def ask {A : Alg.{0, u} latSig} (P : A → Prop)
    (hm : ∀ a, P (A.op .meet a) ↔ P (a (0 : Fin 2)) ∧ P (a (1 : Fin 2)))
    (hj : ∀ a, P (A.op .join a) ↔ P (a (0 : Fin 2)) ∨ P (a (1 : Fin 2))) : Hom A Two := by
  classical
  refine ⟨fun a => if P a then (1 : Fin 2) else (0 : Fin 2), ?_⟩
  rintro (_ | _) a
  · change (if _ then (1 : Fin 2) else 0) =
      (if _ then (1 : Fin 2) else 0) ⊓ (if _ then (1 : Fin 2) else 0)
    by_cases h : P (a (0 : Fin 2)) <;> by_cases k : P (a (1 : Fin 2)) <;> simp [hm, h, k]
  · change (if _ then (1 : Fin 2) else 0) =
      (if _ then (1 : Fin 2) else 0) ⊔ (if _ then (1 : Fin 2) else 0)
    by_cases h : P (a (0 : Fin 2)) <;> by_cases k : P (a (1 : Fin 2)) <;> simp [hj, h, k]

lemma ask_iff {A : Alg.{0, u} latSig} (P : A → Prop) (hm hj) (a : A) :
    ask P hm hj a = (1 : Fin 2) ↔ P a := by
  classical
  change (if P a then (1 : Fin 2) else 0) = 1 ↔ P a
  by_cases h : P a <;> simp [h]

/-- Does the point `p` lie in the subset? -/
noncomputable def at' {S : Type u} (p : S) : Hom (latAlg (Set S)) Two :=
  ask (fun X : Set S => p ∈ X) (fun _ => Iff.rfl) (fun _ => Iff.rfl)

lemma at_iff {S : Type u} (p : S) (X : Set S) : at' p X = (1 : Fin 2) ↔ p ∈ X := ask_iff _ _ _ _

lemma two_ext {i j : Fin 2} (h : i = 1 ↔ j = 1) : i = j := by revert i j; decide

/-- Zeros and ones as the subsets of a set with a point. -/
def full (S : Type u) : Hom Two (latAlg (Set S)) where
  toFun i := {_p | i = (1 : Fin 2)}
  map_op
    | .meet, a => Set.ext fun _ =>
        (by decide : ∀ i j : Fin 2, i ⊓ j = 1 ↔ i = 1 ∧ j = 1) (a (0 : Fin 2)) (a (1 : Fin 2))
    | .join, a => Set.ext fun _ =>
        (by decide : ∀ i j : Fin 2, i ⊔ j = 1 ↔ i = 1 ∨ j = 1) (a (0 : Fin 2)) (a (1 : Fin 2))

/-- An equation that holds for the subsets of one set with a point holds for zeros and ones. -/
lemma two_of_sets {S : Type u} [Nonempty S] {X : Type x} {t t' : Term latSig X}
    (h : Holds (latAlg (Set S)) t t') : Holds Two t t' := by
  intro a
  have := h fun y => full S (a y)
  rw [← (full S).map_value, ← (full S).map_value] at this
  exact two_ext (Set.ext_iff.mp this (Classical.arbitrary S))

lemma sets_of_two {X : Type x} {t t' : Term latSig X} (h : Holds Two t t') (S : Type u) :
    Holds (latAlg (Set S)) t t' := by
  intro a
  refine Set.ext fun p => (at_iff p _).symm.trans (Iff.trans ?_ (at_iff p _))
  rw [(at' p).map_value, (at' p).map_value, h]

/-- The value of an expression for given subsets. -/
def result {S : Type u} {X : Type x} (a : X → Set S) (t : Term latSig X) : Set S :=
  value (A := latAlg (Set S)) a t

/-- Drill `dev.alg.structures.distributive.eight-cases/which-hold-for-all-sets`. The first, second and
fifth equation hold for all subsets of any set. The third and the fourth fail at every point that lies
only in `A`, and there are such sets. An equation in three letters holds for all subsets of all sets
exactly if it holds in the eight cases with zeros and ones; which case a point is in decides whether it
lies in the value. The remaining sentences are those of the explanation. -/
theorem which_hold_for_all_sets :
    ((∀ (S : Type u) (A B _C : Set S), A ∪ (A ∩ B) = A) ∧
      (∀ (S : Type u) (A B C : Set S), (A ∪ B) ∩ (B ∪ C) = B ∪ (A ∩ C)) ∧
      (¬ ∀ (S : Type u) (A B C : Set S), A ∪ (B ∩ C) = (A ∪ B) ∩ C) ∧
      (¬ ∀ (S : Type u) (A B C : Set S), (A ∩ B) ∪ (B ∩ C) ∪ (C ∩ A) = A ∪ B ∪ C) ∧
      ∀ (S : Type u) (A B C : Set S), (A ∪ B) ∩ (B ∪ C) = B ∪ ((A ∪ B) ∩ C ∩ A)) ∧
    (∀ (S : Type u) (A B C : Set S) (p : S), p ∈ A → p ∉ B → p ∉ C →
      (p ∈ A ∪ (B ∩ C) ∧ p ∉ (A ∪ B) ∩ C) ∧
      p ∈ A ∪ B ∪ C ∧ p ∉ A ∩ B ∧ p ∉ B ∩ C ∧ p ∉ C ∩ A) ∧
    ((∀ (t t' : Term latSig (Fin 3)),
        (∀ S : Type u, Holds (latAlg (Set S)) t t') ↔ Holds Two t t') ∧
      Nat.card (Fin 3 → Fin 2) = 8 ∧
      ∀ (S : Type u) (a : Fin 3 → Set S) (p : S) (c : Fin 3 → Fin 2),
        (∀ i, c i = 1 ↔ p ∈ a i) → ∀ t : Term latSig (Fin 3),
          p ∈ result a t ↔ value (A := Two) c t = (1 : Fin 2)) ∧
    ∀ (S : Type u) (A B C : Set S), A ∩ B ⊆ A ∧ ∀ p,
      (p ∈ (A ∪ B) ∩ (B ∪ C) ↔ p ∈ B ∨ p ∈ A ∩ C) ∧ (p ∈ B ∪ (A ∩ C) ↔ p ∈ B ∨ p ∈ A ∩ C) ∧
      (p ∈ B ∪ ((A ∪ B) ∩ C ∩ A) ↔ p ∈ B ∨ p ∈ A ∩ C) := by
  have only (S : Type u) (A B C : Set S) (p : S) (a : p ∈ A) (b : p ∉ B) (c : p ∉ C) :
      (p ∈ A ∪ (B ∩ C) ∧ p ∉ (A ∪ B) ∩ C) ∧
      p ∈ A ∪ B ∪ C ∧ p ∉ A ∩ B ∧ p ∉ B ∩ C ∧ p ∉ C ∩ A :=
    ⟨⟨Or.inl a, fun h => c h.2⟩, Or.inl (Or.inl a), fun h => b h.2, fun h => b h.1, fun h => c h.1⟩
  have one := only PUnit Set.univ ∅ ∅ PUnit.unit trivial id id
  refine ⟨⟨fun S A B _ => ?_, fun S A B C => ?_, fun h => ?_, fun h => ?_, fun S A B C => ?_⟩, only,
    ⟨fun t t' => ⟨fun h => two_of_sets (h PUnit), sets_of_two⟩, by simp, ?_⟩,
    fun S A B C => ⟨Set.inter_subset_left, fun p => ?_⟩⟩
  · exact Set.union_eq_self_of_subset_right Set.inter_subset_left
  · ext p; simp only [Set.mem_union, Set.mem_inter_iff]; tauto
  · exact one.1.2 (h PUnit Set.univ ∅ ∅ ▸ one.1.1)
  · have := (h PUnit Set.univ ∅ ∅).symm ▸ one.2.1
    exact this.elim (fun k => k.elim one.2.2.1 one.2.2.2.1) one.2.2.2.2
  · ext p; simp only [Set.mem_union, Set.mem_inter_iff]; tauto
  · intro S a p c hc t
    refine (at_iff p _).symm.trans (Eq.congr_left (((at' p).map_value a t).trans ?_))
    rw [show (fun i => at' p (a i)) = c from funext fun i => two_ext ((at_iff p _).trans (hc i).symm)]
  · simp only [Set.mem_union, Set.mem_inter_iff]; tauto

/-- The positive whole numbers, with the greatest common divisor for `∩` and the least common multiple
for `∪`. -/
def numbers : Alg.{0, 0} latSig where
  carrier := ℕ+
  op
    | .meet, a => PNat.gcd (a (0 : Fin 2)) (a (1 : Fin 2))
    | .join, a => PNat.lcm (a (0 : Fin 2)) (a (1 : Fin 2))

lemma pow_dvd_lcm {p k : ℕ} (hp : p.Prime) (m n : ℕ+) :
    p ^ k ∣ (PNat.lcm m n : ℕ) ↔ p ^ k ∣ (m : ℕ) ∨ p ^ k ∣ (n : ℕ) := by
  rw [PNat.lcm_coe, hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero m.ne_zero n.ne_zero),
    hp.pow_dvd_iff_le_factorization m.ne_zero, hp.pow_dvd_iff_le_factorization n.ne_zero,
    Nat.factorization_lcm m.ne_zero n.ne_zero, Finsupp.sup_apply, le_sup_iff]

lemma pow_dvd_gcd (d : ℕ) (m n : ℕ+) :
    d ∣ (PNat.gcd m n : ℕ) ↔ d ∣ (m : ℕ) ∧ d ∣ (n : ℕ) := by
  rw [PNat.gcd_coe]
  exact Nat.dvd_gcd_iff

/-- Does `p ^ k` divide the number? -/
noncomputable def divides {p : ℕ} (hp : p.Prime) (k : ℕ) : Hom numbers Two :=
  ask (fun n : ℕ+ => p ^ k ∣ (n : ℕ)) (fun _ => pow_dvd_gcd _ _ _) (fun _ => pow_dvd_lcm hp _ _)

lemma divides_iff {p : ℕ} (hp : p.Prime) (k : ℕ) (n : ℕ+) :
    divides hp k n = (1 : Fin 2) ↔ p ^ k ∣ (n : ℕ) := ask_iff _ _ _ _

lemma eq_of_prime_powers {m n : ℕ+}
    (h : ∀ p k : ℕ, p.Prime → 1 ≤ k → (p ^ k ∣ (m : ℕ) ↔ p ^ k ∣ (n : ℕ))) : m = n := by
  have all (p k : ℕ) (hp : p.Prime) : p ^ k ∣ (m : ℕ) ↔ p ^ k ∣ (n : ℕ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact h p k hp hk
  exact PNat.eq (Nat.dvd_antisymm
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp => (all p k hp).mp)
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp => (all p k hp).mpr))

/-- Drill `dev.alg.structures.distributive.eight-cases/one-point-is-enough`. Yes: an equation in any
letters that holds for all subsets of a set with one element holds for all positive whole numbers, with
the greatest common divisor and the least common multiple. The steps are those of the explanation:
what a prime power divides; the answers calculate like the subsets of a set with one element; and two
numbers divisible by the same prime powers are equal. -/
theorem one_point_is_enough :
    (∀ (P : Type u), Nat.card P = 1 → ∀ (X : Type x) (t t' : Term latSig X),
      Holds (latAlg (Set P)) t t' → Holds numbers t t') ∧
    (∀ p k : ℕ, p.Prime → 1 ≤ k → ∀ m n : ℕ+,
      (p ^ k ∣ (PNat.gcd m n : ℕ) ↔ p ^ k ∣ (m : ℕ) ∧ p ^ k ∣ (n : ℕ)) ∧
      (p ^ k ∣ (PNat.lcm m n : ℕ) ↔ p ^ k ∣ (m : ℕ) ∨ p ^ k ∣ (n : ℕ))) ∧
    (∀ (P : Type u) (p k : ℕ), p.Prime → 1 ≤ k → ∃ f : Hom numbers (latAlg (Set P)),
      ∀ n : ℕ+, f n = {_q : P | p ^ k ∣ (n : ℕ)}) ∧
    ∀ m n : ℕ+, (∀ p k : ℕ, p.Prime → 1 ≤ k → (p ^ k ∣ (m : ℕ) ↔ p ^ k ∣ (n : ℕ))) → m = n := by
  refine ⟨fun P hP X t t' h a => ?_, fun p k hp _ m n => ⟨pow_dvd_gcd _ m n, pow_dvd_lcm hp m n⟩,
    fun P p k hp _ => ⟨(full P).comp (divides hp k), fun n => Set.ext fun _ => divides_iff hp k n⟩,
    fun m n => eq_of_prime_powers⟩
  have : Nonempty P := (Nat.card_eq_one_iff_unique.mp hP).2
  have two := two_of_sets h
  refine eq_of_prime_powers fun p k hp _ => ?_
  refine (divides_iff hp k _).symm.trans (Iff.trans ?_ (divides_iff hp k _))
  rw [(divides hp k).map_value, (divides hp k).map_value, two]

/-! ### Counting windows -/

/-- The homomorphisms onto the chain `0 < 1`. -/
def windows (A : Alg.{0, u} latSig) : Set (Hom A Two) := {f | Function.Surjective f}

/-- The chain `1 < 2 < 3 < 4 < 5`. -/
abbrev Five := {k : ℕ // 1 ≤ k ∧ k ≤ 5}

/-- The divisors of `12` with the greatest common divisor and the least common multiple. -/
def divisorsAlg : Alg.{0, 0} latSig where
  carrier := {d : ℕ // d ∣ 12}
  op
    | .meet, a => ⟨Nat.gcd (a (0 : Fin 2)).1 (a (1 : Fin 2)).1,
        (Nat.gcd_dvd_left _ _).trans (a (0 : Fin 2)).2⟩
    | .join, a => ⟨Nat.lcm (a (0 : Fin 2)).1 (a (1 : Fin 2)).1,
        Nat.lcm_dvd (a (0 : Fin 2)).2 (a (1 : Fin 2)).2⟩

/-- The set `{1, 2, 3}`. -/
abbrev Three := ({1, 2, 3} : Set ℕ)

/-- A window is known from the elements at which it shows `1`. If the windows are those that ask the
questions `R q` for the members `q` of `Q`, and different `q` ask different questions, there are as many
as members of `Q`. -/
lemma count {A : Alg.{0, u} latSig} {I : Type v} (Q : Set I) (R : I → A → Prop)
    (h : windows A = {f | ∃ q ∈ Q, ∀ a, f a = (1 : Fin 2) ↔ R q a})
    (ex : ∀ q ∈ Q, ∃ f : Hom A Two, ∀ a, f a = (1 : Fin 2) ↔ R q a)
    (inj : ∀ q ∈ Q, ∀ r ∈ Q, (∀ a, R q a ↔ R r a) → q = r) : (windows A).ncard = Q.ncard := by
  have : Nonempty (Hom A Two) := ⟨ask (fun _ => False) (by simp) (by simp)⟩
  choose! w hw using ex
  have e : windows A = w '' Q := by
    rw [h]
    ext f
    constructor
    · rintro ⟨q, hq, hf⟩
      exact ⟨q, hq, Hom.ext (funext fun a => two_ext ((hw q hq a).trans (hf a).symm))⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, hw q hq⟩
  rw [e]
  refine Set.InjOn.ncard_image fun q hq r hr k => inj q hq r hr fun a => ?_
  rw [← hw q hq, ← hw r hr, k]

lemma surjective_of {A : Alg.{0, u} latSig} {f : Hom A Two} {a b : A} (ha : f a = (1 : Fin 2))
    (hb : f b ≠ (1 : Fin 2)) : Function.Surjective f :=
  Fin.forall_fin_two.mpr ⟨⟨b, (by decide : ∀ i : Fin 2, i ≠ 1 → i = 0) _ hb⟩, a, ha⟩

lemma zero_ne_one' : ¬ (0 : Fin 2) = 1 := by decide
lemma one_meet : ∀ i j : Fin 2, i ⊓ j = 1 ↔ i = 1 ∧ j = 1 := by decide
lemma one_join : ∀ i j : Fin 2, i ⊔ j = 1 ↔ i = 1 ∨ j = 1 := by decide

/-- What a homomorphism to `0 < 1` does with the two operations. -/
lemma hom_meet {A : Alg.{0, u} latSig} (f : Hom A Two) (a b : A) :
    f (A.op .meet (![a, b] : Fin 2 → A)) = (1 : Fin 2) ↔ f a = (1 : Fin 2) ∧ f b = (1 : Fin 2) := by
  exact (Eq.congr_left (f.map_op LatSym.meet _)).trans (one_meet _ _)

lemma hom_join {A : Alg.{0, u} latSig} (f : Hom A Two) (a b : A) :
    f (A.op .join (![a, b] : Fin 2 → A)) = (1 : Fin 2) ↔ f a = (1 : Fin 2) ∨ f b = (1 : Fin 2) := by
  exact (Eq.congr_left (f.map_op LatSym.join _)).trans (one_join _ _)

/-! The chain -/

noncomputable def cutAt (c : ℕ) : Hom (latAlg Five) Two :=
  ask (fun k : Five => c ≤ k.1)
    (fun a => (by intro i j; exact ⟨fun h => ⟨h.trans (inf_le_left : i ⊓ j ≤ i), h.trans
        (inf_le_right : i ⊓ j ≤ j)⟩, fun h => (min_choice i j).elim (fun e => e.symm ▸ h.1)
        fun e => e.symm ▸ h.2⟩ : ∀ i j : Five, c ≤ (i ⊓ j).1 ↔ c ≤ i.1 ∧ c ≤ j.1)
        (a (0 : Fin 2)) (a (1 : Fin 2)))
    (fun a => (by intro i j; exact ⟨fun h => (max_choice i j).elim (fun e => Or.inl (e ▸ h))
        fun e => Or.inr (e ▸ h), fun h => h.elim (fun k => k.trans (le_sup_left : i ≤ i ⊔ j))
        fun k => k.trans (le_sup_right : j ≤ i ⊔ j)⟩ : ∀ i j : Five, c ≤ (i ⊔ j).1 ↔ c ≤ i.1 ∨ c ≤ j.1)
        (a (0 : Fin 2)) (a (1 : Fin 2)))

lemma chain_mono (f : Hom (latAlg Five) Two) {a b : Five} (h : a ≤ b) (ha : f a = (1 : Fin 2)) :
    f b = (1 : Fin 2) := by
  have e' : a ⊓ b = a := inf_eq_left.mpr h
  have e : (latAlg Five).op .meet (![a, b] : Fin 2 → Five) = a := e'
  exact ((hom_meet f a b).mp ((congrArg f e).trans ha)).2

lemma chain_windows : windows (latAlg Five) =
    {f | ∃ c ∈ ({2, 3, 4, 5} : Set ℕ), ∀ k : Five, f k = (1 : Fin 2) ↔ c ≤ k.1} := by
  ext f
  constructor
  · intro hf
    obtain ⟨a, ha⟩ := hf (1 : Fin 2)
    obtain ⟨b, hb⟩ := hf (0 : Fin 2)
    classical
    have ex : ∃ n, ∃ h : 1 ≤ n ∧ n ≤ 5, f (⟨n, h⟩ : Five) = (1 : Fin 2) := ⟨a.1, a.2, ha⟩
    obtain ⟨hc, fc⟩ := Nat.find_spec ex
    have least : ∀ k : Five, f k = (1 : Fin 2) ↔ Nat.find ex ≤ k.1 := fun k =>
      ⟨fun h => Nat.find_min' ex ⟨k.2, h⟩, fun h => chain_mono f (a := ⟨_, hc⟩) h fc⟩
    refine ⟨Nat.find ex, ?_, least⟩
    have : Nat.find ex ≠ 1 := fun e => by
      exact zero_ne_one' (hb.symm.trans ((least b).mpr (e.trans_le b.2.1)))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · rintro ⟨c, hc, h⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    exact surjective_of (a := (⟨5, by omega⟩ : Five)) (b := (⟨1, by omega⟩ : Five))
      ((h _).mpr (by change c ≤ 5; omega)) fun k => by
        have : c ≤ 1 := (h _).mp k
        omega

/-! The divisors -/

/-- A divisor of `12`. -/
abbrev dv (d : ℕ) (h : d ∣ 12 := by decide) : divisorsAlg := ⟨d, h⟩

/-! The six divisors. -/
abbrev d1 := dv 1
abbrev d2 := dv 2
abbrev d3 := dv 3
abbrev d4 := dv 4
abbrev d6 := dv 6
abbrev d12 := dv 12

lemma divisor_cases {P : divisorsAlg → Prop} (h1 : P d1) (h2 : P d2) (h3 : P d3)
    (h4 : P d4) (h6 : P d6) (h12 : P d12) (d : divisorsAlg) : P d := by
  obtain ⟨d, hd⟩ := d
  have : d ∈ Nat.divisors 12 := Nat.mem_divisors.mpr ⟨hd, by decide⟩
  rw [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} by decide] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

lemma divisor_windows : windows divisorsAlg =
    {f | ∃ q ∈ ({2, 4, 3} : Set ℕ), ∀ d : divisorsAlg, f d = (1 : Fin 2) ↔ q ∣ d.1} := by
  ext f
  constructor
  · intro hf
    -- the values at the six divisors, by `12 = lcm 4 3`, `6 = lcm 2 3`, `1 = gcd 4 3`, `2 = gcd 4 6`
    have e12 : f d12 = (1 : Fin 2) ↔ f d4 = (1 : Fin 2) ∨ f d3 = (1 : Fin 2) :=
      hom_join f d4 d3
    have e6 : f d6 = (1 : Fin 2) ↔ f d2 = (1 : Fin 2) ∨ f d3 = (1 : Fin 2) :=
      hom_join f d2 d3
    have e1 : f d1 = (1 : Fin 2) ↔ f d4 = (1 : Fin 2) ∧ f d3 = (1 : Fin 2) :=
      hom_meet f d4 d3
    have e1' : f d1 = (1 : Fin 2) ↔ f d2 = (1 : Fin 2) ∧ f d3 = (1 : Fin 2) :=
      hom_meet f d2 d3
    have e4 : f d4 = (1 : Fin 2) ↔ f d4 = (1 : Fin 2) ∨ f d2 = (1 : Fin 2) :=
      hom_join f d4 d2
    have some1 : ¬ ∀ d, ¬ f d = (1 : Fin 2) := fun h => (hf (1 : Fin 2)).elim h
    have some0 : ¬ ∀ d, f d = (1 : Fin 2) := fun h => (hf (0 : Fin 2)).elim fun d hd =>
      zero_ne_one' (hd.symm.trans (h d))
    have no1 : ¬ f d1 = (1 : Fin 2) := fun h1 => by
      have := e1.mp h1; have := e1'.mp h1
      exact some0 (divisor_cases h1 (by tauto) (by tauto) (by tauto) (by tauto) (by tauto))
    have yes12 : f d12 = (1 : Fin 2) := by
      by_contra h
      exact some1 (divisor_cases no1 (by tauto) (by tauto) (by tauto) (by tauto) h)
    have yes {q d : ℕ} {h : d ∣ 12} (hf : f (dv d h) = (1 : Fin 2)) (hd : q ∣ d) :
        f (dv d h) = (1 : Fin 2) ↔ q ∣ (dv d h).1 := iff_of_true hf hd
    have no {q d : ℕ} {h : d ∣ 12} (hf : ¬ f (dv d h) = (1 : Fin 2)) (hd : ¬ q ∣ d) :
        f (dv d h) = (1 : Fin 2) ↔ q ∣ (dv d h).1 := iff_of_false hf hd
    by_cases h3 : f d3 = (1 : Fin 2)
    · exact ⟨3, by simp, divisor_cases (no no1 (by decide))
        (no (fun h => no1 (e1'.mpr ⟨h, h3⟩)) (by decide)) (yes h3 (by decide))
        (no (fun h => no1 (e1.mpr ⟨h, h3⟩)) (by decide)) (yes (e6.mpr (Or.inr h3)) (by decide))
        (yes yes12 (by decide))⟩
    · have h4 : f d4 = (1 : Fin 2) := (e12.mp yes12).resolve_right h3
      by_cases h2 : f d2 = (1 : Fin 2)
      · exact ⟨2, by simp, divisor_cases (no no1 (by decide)) (yes h2 (by decide))
          (no h3 (by decide)) (yes h4 (by decide)) (yes (e6.mpr (Or.inl h2)) (by decide))
          (yes yes12 (by decide))⟩
      · exact ⟨4, by simp, divisor_cases (no no1 (by decide)) (no h2 (by decide))
          (no h3 (by decide)) (yes h4 (by decide))
          (no (fun h => (e6.mp h).elim h2 h3) (by decide)) (yes yes12 (by decide))⟩
  · rintro ⟨q, hq, h⟩
    have hq' : q ∣ 12 ∧ ¬ q ∣ 1 := by
      rcases hq with rfl | rfl | rfl <;> decide
    exact surjective_of (a := d12) (b := d1) ((h _).mpr hq'.1) fun k => hq'.2 ((h _).mp k)

/-- Does `q` divide the divisor? For `q = 2, 4, 3`. -/
lemma divisor_ask (q : ℕ) (hq : q ∈ ({2, 4, 3} : Set ℕ)) :
    ∃ f : Hom divisorsAlg Two, ∀ d : divisorsAlg, f d = (1 : Fin 2) ↔ q ∣ d.1 := by
  have key : ∀ d e : ℕ, d ∣ 12 → e ∣ 12 → (q ∣ Nat.lcm d e ↔ q ∣ d ∨ q ∣ e) := by
    intro d e hd he
    have pos : ∀ {d}, d ∣ 12 → 0 < d := fun h => Nat.pos_of_dvd_of_pos h (by decide)
    have := fun (p k : ℕ) (hp : p.Prime) => pow_dvd_lcm (k := k) hp ⟨d, pos hd⟩ ⟨e, pos he⟩
    simp only [PNat.mk_coe] at this
    rcases hq with rfl | rfl | rfl
    · exact this 2 1 Nat.prime_two
    · exact this 2 2 Nat.prime_two
    · exact this 3 1 Nat.prime_three
  exact ⟨ask (fun d : divisorsAlg => q ∣ d.1) (fun _ => Nat.dvd_gcd_iff)
    (fun a => key _ _ (a (0 : Fin 2)).2 (a (1 : Fin 2)).2), ask_iff _ _ _⟩

/-! The subsets -/

lemma subset_windows (S : Type u) [Finite S] : windows (latAlg (Set S)) =
    {f | ∃ s ∈ (Set.univ : Set S), ∀ X : Set S, f X = (1 : Fin 2) ↔ s ∈ X} := by
  ext f
  have meet (X Y : Set S) : f (X ∩ Y : Set S) = (1 : Fin 2) ↔ f X = (1 : Fin 2) ∧ f Y = (1 : Fin 2) :=
    hom_meet f X Y
  have join (X Y : Set S) : f (X ∪ Y : Set S) = (1 : Fin 2) ↔ f X = (1 : Fin 2) ∨ f Y = (1 : Fin 2) :=
    hom_join f X Y
  constructor
  · intro hf
    obtain ⟨X, hX⟩ := hf (1 : Fin 2)
    obtain ⟨Y, hY⟩ := hf (0 : Fin 2)
    change Set S at X Y
    have empty : ¬ f (∅ : Set S) = (1 : Fin 2) := fun h => by
      have := ((meet ∅ Y).mp (by rwa [Set.empty_inter])).2
      exact zero_ne_one' (hY.symm.trans this)
    -- a set with the value `1` has a point `s` with the value `1` at `{s}`
    have point : ∀ Z : Set S, f Z = (1 : Fin 2) → ∃ s, f ({s} : Set S) = (1 : Fin 2) := by
      intro Z
      refine Set.Finite.induction_on (motive := fun Z _ => f Z = (1 : Fin 2) → _) Z Z.toFinite
        (fun h => (empty h).elim) ?_
      intro s Z _ _ ih h
      rw [Set.insert_eq] at h
      exact ((join _ _).mp h).elim (fun k => ⟨s, k⟩) ih
    obtain ⟨s, hs⟩ := point X hX
    refine ⟨s, trivial, fun Z => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra k
      exact empty (by simpa [Set.singleton_inter_eq_empty.mpr k] using (meet {s} Z).mpr ⟨hs, h⟩)
    · exact ((meet {s} Z).mp (by rwa [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h)])).2
  · rintro ⟨s, -, h⟩
    exact surjective_of (a := (Set.univ : Set S)) (b := (∅ : Set S)) ((h _).mpr trivial)
      fun k => (h _).mp k

/-- Drill `dev.alg.structures.distributive.eight-cases/count-the-windows`. The numbers are `4`, `3`, `3`.
The maps from the chain keep the order, take both values, and are the four cuts, below `2`, `3`, `4` or
`5`. The divisors of `12` are the numbers `2 ^ i * 3 ^ j` with `i ≤ 2` and `j ≤ 1`, their greatest lower
and least upper bounds are the greatest common divisor and the least common multiple, and the three maps
ask whether `2`, `4` or `3` divides. The three maps from the subsets of `{1, 2, 3}` ask whether one of the
three elements lies in the subset. -/
theorem count_the_windows :
    ((windows (latAlg Five)).ncard = 4 ∧ (windows divisorsAlg).ncard = 3 ∧
      (windows (latAlg (Set Three))).ncard = 3) ∧
    ((∀ f ∈ windows (latAlg Five), (∀ a b : Five, a ≤ b → (show Fin 2 from f a) ≤ (show Fin 2 from f b)) ∧
        (∃ a, f a = (0 : Fin 2)) ∧ ∃ a, f a = (1 : Fin 2)) ∧
      windows (latAlg Five) =
        {f | ∃ c ∈ ({2, 3, 4, 5} : Set ℕ), ∀ k : Five, f k = (1 : Fin 2) ↔ c ≤ k.1}) ∧
    ((∀ d : ℕ, d ∣ 12 ↔ ∃ i ≤ 2, ∃ j ≤ 1, d = 2 ^ i * 3 ^ j) ∧
      (∀ d : ℕ, d ∣ 12 ↔ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)) ∧
      (∀ d e m : ℕ, (m ∣ Nat.gcd d e ↔ m ∣ d ∧ m ∣ e) ∧ (Nat.lcm d e ∣ m ↔ d ∣ m ∧ e ∣ m)) ∧
      windows divisorsAlg =
        {f | ∃ q ∈ ({2, 4, 3} : Set ℕ), ∀ d : divisorsAlg, f d = (1 : Fin 2) ↔ q ∣ d.1}) ∧
    windows (latAlg (Set Three)) =
      {f | ∃ s ∈ (Set.univ : Set Three), ∀ X : Set Three, f X = (1 : Fin 2) ↔ s ∈ X} := by
  have twelve (d : ℕ) : d ∣ 12 ↔ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by
    rw [show ({1, 2, 3, 4, 6, 12} : Finset ℕ) = Nat.divisors 12 by decide, Nat.mem_divisors]
    simp
  refine ⟨⟨?_, ?_, ?_⟩, ⟨fun f hf => ⟨fun a b h => ?_, hf (0 : Fin 2), hf (1 : Fin 2)⟩, chain_windows⟩,
    ⟨fun d => ?_, twelve, fun d e m => ⟨Nat.dvd_gcd_iff, Nat.lcm_dvd_iff⟩, divisor_windows⟩,
    subset_windows Three⟩
  · rw [count _ _ chain_windows (fun c _ => ⟨cutAt c, fun k => ask_iff _ _ _ k⟩) ?_]
    · rw [show ({2, 3, 4, 5} : Set ℕ) = (({2, 3, 4, 5} : Finset ℕ) : Set ℕ) by simp,
        Set.ncard_coe_finset]
      decide
    · intro q hq r hr h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq hr
      have h1 : r ≤ q := (h ⟨q, by omega⟩).mp le_rfl
      have h2 : q ≤ r := (h ⟨r, by omega⟩).mpr le_rfl
      omega
  · rw [count _ _ divisor_windows divisor_ask ?_]
    · exact Set.ncard_eq_three.mpr ⟨2, 4, 3, by decide, by decide, by decide, rfl⟩
    · intro q hq r hr h
      have dvd : ∀ {q : ℕ}, q ∈ ({2, 4, 3} : Set ℕ) → q ∣ 12 := by
        rintro q (rfl | rfl | rfl) <;> decide
      exact Nat.dvd_antisymm ((h ⟨r, dvd hr⟩).mpr dvd_rfl) ((h ⟨q, dvd hq⟩).mp dvd_rfl)
  · rw [count _ _ (subset_windows Three) (fun s _ => ⟨at' s, at_iff s⟩)
      fun q _ r _ h => ((h ({q} : Set Three)).mp rfl).symm, Set.ncard_univ, Nat.card_coe_set_eq]
    exact Set.ncard_eq_three.mpr ⟨1, 2, 3, by decide, by decide, by decide, rfl⟩
  · by_cases ha : f a = (1 : Fin 2)
    · exact le_of_eq (ha.trans (chain_mono f h ha).symm)
    · exact (by decide : ∀ i j : Fin 2, i ≠ 1 → i ≤ j) _ _ ha
  · rw [twelve]
    constructor
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, by decide, 0, by decide, rfl⟩, ⟨1, by decide, 0, by decide, rfl⟩,
        ⟨0, by decide, 1, by decide, rfl⟩, ⟨2, by decide, 0, by decide, rfl⟩,
        ⟨1, by decide, 1, by decide, rfl⟩, ⟨2, by decide, 1, by decide, rfl⟩]
    · rintro ⟨i, hi, j, hj, rfl⟩
      interval_cases i <;> interval_cases j <;> decide

end Arche.Drills.Items.EightCases

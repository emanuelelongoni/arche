import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Order.Preorder.Chain
import Mathlib.Tactic

/-!
# Chain conditions, and the fixed-point theorem of Bourbaki and Witt

The ascending chain condition against the maximal condition, by choosing larger elements for ever;
and two proofs that an inflationary map fixes a point above each given one, by the least tower and
by transfinite iteration.
-/

namespace Arche.Lessons.GroupProofs.Order.ChainsAndFixedPoints

/-! ### Chain conditions -/

/-- No infinite strictly ascending sequence. -/
def ACC (P : Type*) [PartialOrder P] : Prop := ¬ ∃ x : ℕ → P, ∀ n, x n < x (n + 1)

/-- No infinite strictly descending sequence. -/
def DCC (P : Type*) [PartialOrder P] : Prop := ¬ ∃ x : ℕ → P, ∀ n, x (n + 1) < x n

/-- Every non-empty subset has a maximal element. -/
def MaximalCondition (P : Type*) [PartialOrder P] : Prop :=
  ∀ S : Set P, S.Nonempty → ∃ m ∈ S, ¬ ∃ y ∈ S, m < y

/-- Every non-empty subset has a minimal element. -/
def MinimalCondition (P : Type*) [PartialOrder P] : Prop :=
  ∀ S : Set P, S.Nonempty → ∃ m ∈ S, ¬ ∃ y ∈ S, y < m

/-- The first half, for every poset, so that it can be applied to the dual. -/
theorem acc_iff (P : Type*) [PartialOrder P] : ACC P ↔ MaximalCondition P := by
  constructor
  · intro hacc
    by_contra hmax
    unfold MaximalCondition at hmax
    push Not at hmax
    obtain ⟨S, ⟨x₁, h₁⟩, hS⟩ := hmax
    -- choose `x₁` in `S`, then again and again a strictly larger element of `S`
    choose! next hmem hlt using hS
    let x : ℕ → S := fun n => Nat.rec ⟨x₁, h₁⟩ (fun _ y => ⟨next y.1, hmem y.1 y.2⟩) n
    exact hacc ⟨fun n => (x n).1, fun n => hlt (x n).1 (x n).2⟩
  · rintro hmax ⟨x, hx⟩
    -- the terms of an ascending sequence have no maximal element
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hmax (Set.range x) ⟨x 0, 0, rfl⟩
    exact hi ⟨x (i + 1), ⟨i + 1, rfl⟩, hx i⟩

/-- Atom `grp.order.acc-iff-maximal-condition.proof-keep-choosing-a-larger-element`.
A non-empty subset without a maximal element gives an ascending sequence by choosing larger
elements one after another; the terms of such a sequence have no maximal element. The dual
statement is the first one for the dual poset. -/
theorem chain_conditions (P : Type*) [PartialOrder P] :
    (ACC P ↔ MaximalCondition P) ∧ (DCC P ↔ MinimalCondition P) :=
  ⟨acc_iff P, acc_iff Pᵒᵈ⟩

/-! ### The fixed-point theorem -/

/-- Every (non-empty) chain has a supremum. -/
def ChainsHaveSuprema (P : Type*) [PartialOrder P] : Prop :=
  ∀ C : Set P, C.Nonempty → IsChain (· ≤ ·) C → ∃ s, IsLUB C s

/-- The theorem of Bourbaki and Witt for `P`: an inflationary map has a fixed point above every
element, and has a fixed point if `P` is not empty. No monotonicity is assumed. -/
def FixedPointClaim (P : Type*) [PartialOrder P] : Prop :=
  ChainsHaveSuprema P → ∀ f : P → P, (∀ x, x ≤ f x) →
    (∀ a, ∃ m, a ≤ m ∧ f m = m) ∧ (Nonempty P → ∃ m, f m = m)

/-- The remark on the empty chain: the hypothesis with the empty set allowed says that there is a
least element and that every non-empty chain has a supremum. -/
theorem empty_chain_allowed (P : Type*) [PartialOrder P] :
    (∀ C : Set P, IsChain (· ≤ ·) C → ∃ s, IsLUB C s) ↔
      (∃ b : P, ∀ x, b ≤ x) ∧ ChainsHaveSuprema P := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h ∅ (by simp)
    exact ⟨⟨b, fun x => hb.2 (by simp)⟩, fun C _ hC => h C hC⟩
  · rintro ⟨⟨b, hb⟩, h⟩ C hC
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨b, by simp, fun x _ => hb x⟩
    · exact h C hne hC

section Tower

variable {P : Type*} [PartialOrder P]

/-- The conditions (T1), (T2), (T3). -/
structure IsTower (f : P → P) (a : P) (T : Set P) : Prop where
  base : a ∈ T
  step : ∀ x ∈ T, f x ∈ T
  sup : ∀ C ⊆ T, C.Nonempty → IsChain (· ≤ ·) C → ∀ s, IsLUB C s → s ∈ T

/-- The intersection of all towers. -/
def leastTower (f : P → P) (a : P) : Set P := ⋂₀ {T | IsTower f a T}

variable {f : P → P} {a : P}

theorem leastTower_isTower : IsTower f a (leastTower f a) where
  base := fun _ (hT : IsTower f a _) => hT.base
  step := fun x hx T (hT : IsTower f a T) => hT.step x (hx T hT)
  sup := fun C hC hne hch s hs T (hT : IsTower f a T) =>
    hT.sup C (fun _ hx => hC hx T hT) hne hch s hs

/-- To prove a property for all of the least tower, show that its elements with the property form a
tower. -/
theorem all_of_tower {p : P → Prop} (h : IsTower f a {x | x ∈ leastTower f a ∧ p x}) :
    ∀ x ∈ leastTower f a, p x := fun _ hx => (hx _ h).2

/-- Step 1: `a` is the least element of the least tower. -/
theorem base_le (hf : ∀ x, x ≤ f x) : ∀ x ∈ leastTower f a, a ≤ x := by
  have hU : IsTower f a {x | a ≤ x} :=
    { base := le_refl a
      step := fun x hx => le_trans hx (hf x)
      sup := fun C hC ⟨c, hc⟩ _ s hs => le_trans (hC hc) (hs.1 hc) }
  exact fun x hx => hx _ hU

/-- Step 2: `f x ≤ c` for every `x < c` of the least tower. -/
def Extreme (f : P → P) (a c : P) : Prop := ∀ x ∈ leastTower f a, x < c → f x ≤ c

/-- Lemma 1. -/
theorem lemma_one (hf : ∀ x, x ≤ f x) {c : P} (hcM : c ∈ leastTower f a) (hc : Extreme f a c) :
    ∀ x ∈ leastTower f a, x ≤ c ∨ f c ≤ x := by
  refine all_of_tower
    { base := ⟨leastTower_isTower.base, Or.inl (base_le hf c hcM)⟩
      step := ?_
      sup := ?_ }
  · rintro x ⟨hx, h⟩
    refine ⟨leastTower_isTower.step x hx, ?_⟩
    rcases h with h | h
    · rcases h.lt_or_eq with h | rfl
      · exact Or.inl (hc x hx h)
      · exact Or.inr le_rfl
    · exact Or.inr (h.trans (hf x))
  · intro C hC hne hch s hs
    refine ⟨leastTower_isTower.sup C (fun x hx => (hC hx).1) hne hch s hs, ?_⟩
    by_cases h : ∀ x ∈ C, x ≤ c
    · exact Or.inl (hs.2 h)
    · push Not at h
      obtain ⟨x, hx, hxc⟩ := h
      exact Or.inr (((hC hx).2.resolve_left hxc).trans (hs.1 hx))

/-- Lemma 2: every element of the least tower is extreme. -/
theorem lemma_two (hf : ∀ x, x ≤ f x) : ∀ c ∈ leastTower f a, Extreme f a c := by
  refine all_of_tower
    { base := ⟨leastTower_isTower.base, fun x hx h => absurd (base_le hf x hx) h.not_ge⟩
      step := ?_
      sup := ?_ }
  · rintro c ⟨hcM, hc⟩
    refine ⟨leastTower_isTower.step c hcM, fun x hx hlt => ?_⟩
    have hxc : x ≤ c := (lemma_one hf hcM hc x hx).resolve_right hlt.not_ge
    rcases hxc.lt_or_eq with h | rfl
    · exact (hc x hx h).trans (hf c)
    · exact le_rfl
  · intro C hC hne hch s hs
    refine ⟨leastTower_isTower.sup C (fun x hx => (hC hx).1) hne hch s hs, fun x hx hlt => ?_⟩
    have : ¬ ∀ c ∈ C, c ≤ x := fun h => hlt.not_ge (hs.2 h)
    push Not at this
    obtain ⟨c, hc, hcx⟩ := this
    obtain ⟨hcM, hce⟩ := hC hc
    have hxc : x ≤ c := (lemma_one hf hcM hce x hx).resolve_right
      fun h => hcx ((hf c).trans h)
    exact (hce x hx (lt_of_le_of_ne hxc fun h => hcx h.ge)).trans (hs.1 hc)

/-- Step 3: the least tower is a chain. -/
theorem leastTower_isChain (hf : ∀ x, x ≤ f x) : IsChain (· ≤ ·) (leastTower f a) := by
  intro x hx c hc _
  exact (lemma_one hf hc (lemma_two hf c hc) x hx).imp id fun h => (hf c).trans h

end Tower

/-- Atom `grp.order.bourbaki-witt.proof-the-least-tower-is-a-chain`.
The least tower above `a` is a chain by Lemmas 1 and 2; its supremum lies in it and is fixed. The
second conjunct is the remark on the empty chain. -/
theorem fixed_point_by_least_tower (P : Type*) [PartialOrder P] :
    FixedPointClaim P ∧
    ((∀ C : Set P, IsChain (· ≤ ·) C → ∃ s, IsLUB C s) ↔
      (∃ b : P, ∀ x, b ≤ x) ∧ ChainsHaveSuprema P) := by
  refine ⟨fun hsup f hf => ?_, empty_chain_allowed P⟩
  have key : ∀ a, ∃ m, a ≤ m ∧ f m = m := by
    intro a
    have hT : IsTower f a (leastTower f a) := leastTower_isTower
    have hch : IsChain (· ≤ ·) (leastTower f a) := leastTower_isChain hf
    obtain ⟨m, hm⟩ := hsup _ ⟨a, hT.base⟩ hch
    have hmM : m ∈ leastTower f a := hT.sup _ subset_rfl ⟨a, hT.base⟩ hch m hm
    exact ⟨m, hm.1 hT.base, le_antisymm (hm.1 (hT.step m hmM)) (hf m)⟩
  exact ⟨key, fun ⟨a⟩ => (key a).imp fun _ h => h.2⟩

section Ordinals

universe u

variable {P : Type u} [PartialOrder P]

open Classical in
/-- The climb: `x₀ = a`, `x_{α+1} = f(x_α)`, and at a limit the supremum of the earlier terms if
they have one, `a` otherwise. -/
noncomputable def climb (f : P → P) (a : P) (o : Ordinal.{u}) : P :=
  Ordinal.limitRecOn (motive := fun _ => P) o a (fun _ x => f x)
    (fun l _ ih => if h : ∃ s, IsLUB (Set.range fun b : Set.Iio l => ih b.1 b.2) s
      then h.choose else a)

variable {f : P → P} {a : P}

theorem climb_zero : climb f a 0 = a := Ordinal.limitRecOn_zero ..

theorem climb_succ (o : Ordinal.{u}) : climb f a (o + 1) = f (climb f a o) :=
  Ordinal.limitRecOn_add_one ..

theorem climb_limit {l : Ordinal.{u}} (hl : Order.IsSuccLimit l)
    (h : ∃ s, IsLUB (climb f a '' Set.Iio l) s) :
    IsLUB (climb f a '' Set.Iio l) (climb f a l) := by
  have he : climb f a '' Set.Iio l = Set.range fun b : Set.Iio l => climb f a b.1 :=
    Set.image_eq_range _ _
  rw [he] at h ⊢
  have : climb f a l = h.choose := by
    unfold climb
    rw [Ordinal.limitRecOn_limit _ _ _ _ hl]
    exact dite_eq_left h
  rw [this]
  exact h.choose_spec

/-- The induction: the terms up to `α` increase. -/
theorem climb_mono (hsup : ChainsHaveSuprema P) (hf : ∀ x, x ≤ f x) (α : Ordinal.{u}) :
    ∀ β ≤ α, climb f a β ≤ climb f a α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro β hβ
    rw [nonpos_iff_eq_zero.mp hβ]
  | add_one δ ih =>
    intro β hβ
    rcases hβ.lt_or_eq with h | rfl
    · rw [climb_succ]
      exact (ih β (Order.lt_add_one_iff.mp h)).trans (hf _)
    · exact le_rfl
  | limit l hl ih =>
    -- the earlier terms form a chain, so the term at the limit is their supremum
    have hch : IsChain (· ≤ ·) (climb f a '' Set.Iio l) := by
      rintro _ ⟨β, hβ, rfl⟩ _ ⟨γ, hγ, rfl⟩ _
      rcases le_total β γ with h | h
      · exact Or.inl (ih γ hγ β h)
      · exact Or.inr (ih β hβ γ h)
    have hlub := climb_limit hl (hsup _ ⟨_, 0, hl.bot_lt, rfl⟩ hch)
    intro β hβ
    rcases hβ.lt_or_eq with h | rfl
    · exact hlub.1 ⟨β, h, rfl⟩
    · exact le_rfl

end Ordinals

/-- Atom `grp.order.bourbaki-witt.proof-iterate-through-the-ordinals`.
Iterate `f` from `a` through the ordinals, with suprema at limits. The terms increase; if none were
fixed they would increase strictly, and the ordinals would inject into `P`, against Hartogs'
lemma. -/
theorem fixed_point_by_ordinals (P : Type*) [PartialOrder P] :
    FixedPointClaim P ∧
    ((∀ C : Set P, IsChain (· ≤ ·) C → ∃ s, IsLUB C s) ↔
      (∃ b : P, ∀ x, b ≤ x) ∧ ChainsHaveSuprema P) := by
  refine ⟨fun hsup f hf => ?_, empty_chain_allowed P⟩
  have key : ∀ a, ∃ m, a ≤ m ∧ f m = m := by
    intro a
    by_contra hno
    push Not at hno
    have hmono := climb_mono (a := a) hsup hf
    have habove : ∀ α, a ≤ climb f a α := fun α => by
      simpa only [climb_zero] using hmono α 0 zero_le
    have hstrict : StrictMono (climb f a) := by
      intro β γ h
      calc climb f a β < f (climb f a β) :=
            lt_of_le_of_ne (hf _) (hno _ (habove β)).symm
        _ = climb f a (β + 1) := (climb_succ β).symm
        _ ≤ climb f a γ := hmono γ _ (Order.add_one_le_of_lt h)
    exact not_injective_of_ordinal _ hstrict.injective
  exact ⟨key, fun ⟨a⟩ => (key a).imp fun _ h => h.2⟩

end Arche.Lessons.GroupProofs.Order.ChainsAndFixedPoints

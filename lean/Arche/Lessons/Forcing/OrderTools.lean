import Arche.Lessons.Forcing.Shared
import Mathlib.SetTheory.Cardinal.Aleph

/-! Auxiliary lemmas for the certificates on Martin's axiom: the index set `ω₁`, choices along it
that see only countably many earlier choices, and two forms of the countable chain condition. -/

namespace Arche.Lessons.Forcing

open Set Cardinal Ordinal

universe u v

/-- The well ordered set `ω₁`, as an index set. -/
abbrev Omega1 : Type := (ω₁ : Ordinal.{0}).ToType

theorem mk_omega1 : #Omega1 = ℵ₁ := by simp [Omega1]

theorem uncountable_omega1 : Uncountable Omega1 := by
  rw [← aleph0_lt_mk_iff, mk_omega1]
  exact aleph0_lt_aleph_one

instance : Nonempty Omega1 := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact uncountable_omega1.not_countable inferInstance

theorem countable_before (a : Omega1) : (Iio a).Countable := by
  have h : #(Iio a) < #Omega1 := mk_Iio_lt a (by simp [Omega1])
  rw [mk_omega1, ← succ_aleph0, Order.lt_succ_iff] at h
  exact le_aleph0_iff_set_countable.mp h

/-- An uncountable set of indices goes beyond every index. -/
theorem uncountable_beyond (a : Omega1) : ¬ (Ici a).Countable := fun h =>
  uncountable_omega1.not_countable (countable_univ_iff.mp
    (((countable_before a).union h).mono fun b _ => lt_or_ge b a))

theorem exists_after (a : Omega1) : ∃ b, a < b := by
  by_contra! h
  exact uncountable_beyond a ((countable_singleton a).mono fun b hb => (h b).antisymm hb)

/-- Countably many indices have a common upper bound. -/
theorem exists_above {S : Set Omega1} (hS : S.Countable) : ∃ b, ∀ a ∈ S, a ≤ b := by
  by_contra! h
  refine uncountable_omega1.not_countable (countable_univ_iff.mp
    ((hS.biUnion fun a _ => countable_before a).mono fun b _ => ?_))
  obtain ⟨a, ha, l⟩ := h b
  exact mem_biUnion ha l

/-- A set of indices with members beyond every index is uncountable. -/
theorem uncountable_of_unbounded {S : Set Omega1} (h : ∀ a, ∃ b ∈ S, a < b) : ¬ S.Countable := by
  intro hS
  obtain ⟨b, hb⟩ := exists_above hS
  obtain ⟨c, hc, l⟩ := h b
  exact l.not_ge (hb c hc)

/-- Choice by recursion on `ω₁`: if for every countable set of earlier choices there is a next
one, all choices can be made. -/
theorem choose_along {X : Type v} (Q : Set X → X → Prop)
    (h : ∀ S : Set X, S.Countable → ∃ x, Q S x) :
    ∃ x : Omega1 → X, ∀ a, Q (x '' Iio a) (x a) := by
  classical
  choose f hf using h
  let F : ∀ a : Omega1, (∀ b : Omega1, b < a → X) → X := fun a g =>
    f (range fun b : Iio a => g b.1 b.2)
      (by have := (countable_before a).to_subtype; exact countable_range _)
  let x : Omega1 → X := (wellFounded_lt (α := Omega1)).fix F
  refine ⟨x, fun a => ?_⟩
  have e : x a = F a fun b _ => x b := WellFounded.fix_eq _ F a
  have r : x '' Iio a = range fun b : Iio a => x b.1 := image_eq_range _ _
  rw [e, r]
  exact hf _ _

section Conditions
variable {P : Type u} [Preorder P]

theorem compatible_self (p : P) : Compatible p p := ⟨p, le_rfl, le_rfl⟩

theorem Compatible.symm {p q : P} (h : Compatible p q) : Compatible q p := by
  obtain ⟨r, a, b⟩ := h
  exact ⟨r, b, a⟩

/-- If conditions with the same label are compatible and there are countably many labels, the
countable chain condition holds. -/
theorem ccc_of_label {Y : Type v} [Countable Y] (f : P → Y)
    (h : ∀ p q, f p = f q → Compatible p q) : CCC P := by
  intro A hA
  rw [← countable_coe_iff]
  refine Function.Injective.countable (f := fun p : A => f p) fun p q e => ?_
  by_contra ne
  exact hA p p.2 q q.2 (fun k => ne (Subtype.ext k)) (h _ _ e)

/-- The chain condition for families: among `ω₁` conditions two are compatible. -/
theorem CCC.exists_pair (h : CCC P) (p : Omega1 → P) : ∃ a b, a ≠ b ∧ Compatible (p a) (p b) := by
  by_contra! k
  have inj : Function.Injective p := fun a b e => by
    by_contra ne
    exact k a b ne (e ▸ compatible_self _)
  have := h (range p) (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ne
    exact k a b fun e => ne (congrArg p e))
  have all : p ⁻¹' range p = Set.univ := preimage_range p
  exact uncountable_omega1.not_countable (countable_univ_iff.mp (all ▸ this.preimage inj))

/-- An uncountable set contains the values of an injective family on `ω₁`. -/
theorem exists_family {X : Type u} {A : Set X} (h : ¬ A.Countable) :
    ∃ p : Omega1 → X, Function.Injective p ∧ ∀ a, p a ∈ A := by
  have l : lift.{u} #Omega1 ≤ lift.{0} #A := by
    rw [mk_omega1, lift_aleph, Ordinal.lift_one, Cardinal.lift_uzero, ← succ_aleph0, Order.succ_le_iff]
    exact lt_of_not_ge fun k => h (le_aleph0_iff_set_countable.mp k)
  obtain ⟨e⟩ := lift_mk_le'.mp l
  exact ⟨fun a => e a, Subtype.val_injective.comp e.injective, fun a => (e a).2⟩

/-- Conversely the chain condition may be tested on injective families. -/
theorem ccc_of_pairs (h : ∀ p : Omega1 → P, ∃ a b, a ≠ b ∧ Compatible (p a) (p b)) : CCC P := by
  intro A hA
  by_contra k
  obtain ⟨p, inj, hp⟩ := exists_family k
  obtain ⟨a, b, ne, c⟩ := h p
  exact hA _ (hp a) _ (hp b) (inj.ne ne) c

end Conditions
end Arche.Lessons.Forcing

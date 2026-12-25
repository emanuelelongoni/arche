import Arche.Developments.NameTheNumbers.Claim3

set_option autoImplicit false

namespace Arche.Developments.NameTheNumbers.Claim5

/-!
Certificate for the claim `m5` of `dev.logic.objects.evidence.name-the-numbers`, stated in the problem
"What does "not not" do to a set?". In Mathlib's notation `aᶜ` is the page's `¬ a`, and `⊥`, `⊤` are
`0`, `1`; in the algebra of open sets `⊥` is the empty set and `⊤` the whole space.
-/

open TopologicalSpace (Opens)
open Arche.Lessons.First.W1Types.Heyting (open_iff)

universe u

section
variable {H : Type u} [HeytingAlgebra H]

/-- `c ≤ ¬a` says exactly that `c ∧ a = 0`. -/
theorem le_neg_iff {a c : H} : c ≤ aᶜ ↔ c ⊓ a = ⊥ := by
  rw [← himp_bot, le_himp_iff, le_bot_iff]

theorem le_neg_neg (a : H) : a ≤ aᶜᶜ :=
  le_neg_iff.2 (inf_comm a aᶜ ▸ le_neg_iff.1 (le_refl aᶜ))

theorem neg_anti {a b : H} (h : a ≤ b) : bᶜ ≤ aᶜ :=
  le_neg_iff.2 (le_bot_iff.1 ((inf_le_inf_left _ h).trans (le_neg_iff.1 (le_refl bᶜ)).le))

theorem triple (a : H) : aᶜᶜᶜ = aᶜ := le_antisymm (neg_anti (le_neg_neg a)) (le_neg_neg aᶜ)

/-- The third part, by the solution of the page. -/
theorem em_iff_dne : (∀ a : H, a ⊔ aᶜ = ⊤) ↔ ∀ a : H, aᶜᶜ = a := by
  constructor
  · intro h a
    refine le_antisymm (Claim3.by_cases_rule (a := a) (b := aᶜ) (h a ▸ le_top) inf_le_right ?_)
      (le_neg_neg a)
    exact (le_neg_iff.1 (le_refl aᶜᶜ)).le.trans bot_le
  · intro h a
    have h0 : (a ⊔ aᶜ)ᶜ = ⊥ := le_bot_iff.1 <|
      (le_inf (neg_anti le_sup_right) (neg_anti le_sup_left)).trans (le_neg_iff.1 (le_refl aᶜᶜ)).le
    rw [← h (a ⊔ aᶜ), h0, compl_bot]

end

/-- A point belongs to `¬U` exactly if some interval around it does not meet `U`. -/
theorem mem_neg {U : Opens ℝ} {x : ℝ} :
    x ∈ Uᶜ ↔ ∃ a b, a < x ∧ x < b ∧ ∀ y, a < y → y < b → y ∉ U := by
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, hs⟩ := (open_iff _).1 (Uᶜ).isOpen x h
    refine ⟨a, b, ha, hb, fun y h1 h2 hy => ?_⟩
    have : y ∈ Uᶜ ⊓ U := ⟨hs ⟨h1, h2⟩, hy⟩
    rw [compl_inf_self] at this
    exact this
  · rintro ⟨a, b, ha, hb, h⟩
    exact Opens.mem_compl.2 ⟨⟨Set.Ioo a b, isOpen_Ioo⟩, disjoint_iff.2 (Opens.ext
      (Set.eq_empty_of_forall_notMem fun y hy => h y hy.1.1 hy.1.2 hy.2)), ha, hb⟩

/-- In every space `¬¬U` is the interior of the closure of `U`. -/
theorem neg_neg_eq {X : Type u} [TopologicalSpace X] (U : Opens X) :
    ((Uᶜᶜ : Opens X) : Set X) = interior (closure (U : Set X)) := by
  rw [Opens.coe_compl_eq_interior_compl, Opens.coe_compl_eq_interior_compl,
    interior_compl (s := (U : Set X)), compl_compl]

/-- The line without the point `0`. -/
def punctured : Opens ℝ := ⟨{x | x ≠ 0}, isOpen_ne⟩

/-- All `x` with `0 < x < 1` or `1 < x < 2`. -/
def twoPieces : Opens ℝ := ⟨Set.Ioo 0 1 ∪ Set.Ioo 1 2, isOpen_Ioo.union isOpen_Ioo⟩

theorem punctured_neg : puncturedᶜ = ⊥ := by
  refine Opens.ext (Set.eq_empty_of_forall_notMem fun x hx => ?_)
  obtain ⟨a, b, ha, hb, h⟩ := mem_neg.1 hx
  obtain ⟨y, h1, h2⟩ := exists_between hb
  obtain ⟨z, h3, h4⟩ := exists_between h2
  have hy : y = 0 := not_not.1 (h y (ha.trans h1) h2)
  have hz : z = 0 := not_not.1 (h z (ha.trans (h1.trans h3)) h4)
  linarith

theorem twoPieces_neg {x : ℝ} : x ∈ twoPiecesᶜ ↔ x < 0 ∨ 2 < x := by
  rw [mem_neg]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    by_contra hn
    obtain ⟨h0, h2⟩ := not_or.1 hn
    rw [not_lt] at h0 h2
    rcases lt_or_ge x 1 with h1 | h1
    · obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hb h1)
      exact h y (ha.trans hy) (hy'.trans_le (min_le_left _ _))
        (Or.inl ⟨h0.trans_lt hy, hy'.trans_le (min_le_right _ _)⟩)
    · rcases h2.lt_or_eq with h2 | rfl
      · obtain ⟨y, hy, hy'⟩ := exists_between (lt_min hb h2)
        exact h y (ha.trans hy) (hy'.trans_le (min_le_left _ _))
          (Or.inr ⟨h1.trans_lt hy, hy'.trans_le (min_le_right _ _)⟩)
      · obtain ⟨y, hy, hy'⟩ := exists_between (max_lt ha one_lt_two)
        exact h y ((le_max_left _ _).trans_lt hy) (hy'.trans hb)
          (Or.inr ⟨(le_max_right _ _).trans_lt hy, hy'⟩)
  · rintro (hx | hx)
    · refine ⟨x - 1, 0, by linarith, hx, fun y _ hy => ?_⟩
      rintro (h | h) <;> linarith [h.1]
    · refine ⟨2, x + 1, hx, by linarith, fun y hy _ => ?_⟩
      rintro (h | h) <;> linarith [h.2]

theorem twoPieces_neg_neg {x : ℝ} : x ∈ twoPiecesᶜᶜ ↔ 0 < x ∧ x < 2 := by
  rw [mem_neg]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    constructor
    · by_contra hn
      obtain ⟨y, hy, hy'⟩ := exists_between ha
      exact h y hy (hy'.trans hb) (twoPieces_neg.2 (Or.inl (hy'.trans_le (not_lt.1 hn))))
    · by_contra hn
      obtain ⟨y, hy, hy'⟩ := exists_between hb
      exact h y (ha.trans hy) hy' (twoPieces_neg.2 (Or.inr ((not_lt.1 hn).trans_lt hy)))
  · rintro ⟨h0, h2⟩
    refine ⟨0, 2, h0, h2, fun y hy hy' h => ?_⟩
    rcases twoPieces_neg.1 h with h | h <;> linarith

/-- The claim `m5`. -/
theorem certificate :
    -- in every Heyting algebra: `a ≤ ¬¬a`; `a ≤ b` gives `¬b ≤ ¬a`; `¬¬¬a = ¬a`
    (∀ (H : Type u) [HeytingAlgebra H], (∀ a : H, a ≤ aᶜᶜ) ∧ (∀ a b : H, a ≤ b → bᶜ ≤ aᶜ) ∧
      (∀ a : H, aᶜᶜᶜ = aᶜ) ∧
      -- `a ∨ ¬a = 1` for all `a` exactly if `¬¬a = a` for all `a`
      ((∀ a : H, a ⊔ aᶜ = ⊤) ↔ ∀ a : H, aᶜᶜ = a)) ∧
    -- `U` the line without `0`: `¬U` is empty and `¬¬U` is the whole line
    ((punctured : Set ℝ) = {0}ᶜ ∧ ((puncturedᶜ : Opens ℝ) : Set ℝ) = ∅ ∧
      ((puncturedᶜᶜ : Opens ℝ) : Set ℝ) = Set.univ) ∧
    -- `U = (0,1) ∪ (1,2)`: `¬U = {x < 0 or x > 2}` and `¬¬U = (0,2)`
    ((twoPieces : Set ℝ) = Set.Ioo 0 1 ∪ Set.Ioo 1 2 ∧
      ((twoPiecesᶜ : Opens ℝ) : Set ℝ) = {x | x < 0 ∨ 2 < x} ∧
      ((twoPiecesᶜᶜ : Opens ℝ) : Set ℝ) = Set.Ioo 0 2) ∧
    -- in every topological space, so on the line, `¬¬U` is the interior of the closure of `U`
    ∀ (X : Type u) [TopologicalSpace X] (U : Opens X),
      ((Uᶜᶜ : Opens X) : Set X) = interior (closure (U : Set X)) := by
  refine ⟨fun H _ => ⟨le_neg_neg, fun a b => neg_anti, triple, em_iff_dne⟩,
    ⟨rfl, by rw [punctured_neg, Opens.coe_bot], by rw [punctured_neg, compl_bot, Opens.coe_top]⟩,
    ⟨rfl, Set.ext fun _ => twoPieces_neg, Set.ext fun _ => twoPieces_neg_neg⟩,
    fun X _ U => neg_neg_eq U⟩

end Arche.Developments.NameTheNumbers.Claim5

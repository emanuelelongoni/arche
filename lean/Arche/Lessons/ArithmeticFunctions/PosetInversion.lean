import Mathlib

namespace Arche.Lessons.ArithmeticFunctions.PosetInversion
open Finset
noncomputable section
variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]

def mu (x y : P) : ℤ :=
  if x = y then 1 else
    -∑ z : Ico x y, mu x z.val
termination_by (Icc x y).card
decreasing_by
  obtain ⟨hl, hr⟩ := mem_Ico.mp z.property
  exact card_lt_card (Icc_ssubset_Icc_right (hl.trans hr.le) le_rfl hr)

@[simp] lemma diag (x : P) : mu x x = 1 := by rw [mu, ite_eq_left rfl]

theorem row {x y : P} (h : x ≤ y) :
    ∑ z ∈ Icc x y, mu x z = if x = y then 1 else 0 := by
  by_cases e : x = y
  · subst y
    simp
  rw [← add_sum_erase _ _ (right_mem_Icc.mpr h), Icc_erase_right, ite_eq_right e]
  conv_lhs => lhs; rw [mu, ite_eq_right e]
  rw [← attach_eq_univ, sum_attach, neg_add_cancel]

-- Uniqueness on any initial segment, also used to transport intervals.
theorem uniqueRow (x b : P) (r : P → ℤ)
    (eq : ∀ t ∈ Icc x b, ∑ z ∈ Icc x t, r z = if x = t then 1 else 0)
    (y : P) (hy : y ∈ Icc x b) : r y = mu x y := by
  obtain ⟨l,u⟩ := mem_Icc.mp hy
  have E := (eq y hy).trans (row l).symm
  rw [← add_sum_erase _ _ (right_mem_Icc.mpr l),
      ← add_sum_erase _ (mu x) (right_mem_Icc.mpr l), Icc_erase_right] at E
  have S : ∑ z ∈ Ico x y, r z = ∑ z ∈ Ico x y, mu x z := by
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨a,c⟩ := mem_Ico.mp hz
    exact uniqueRow x b r eq z (mem_Icc.mpr ⟨a,c.le.trans u⟩)
  rw [S] at E
  exact add_right_cancel E
termination_by (Icc x y).card
decreasing_by exact card_lt_card (Icc_ssubset_Icc_right (a.trans c.le) le_rfl c)

/-- nt.functions.poset-inversion.proof (a), families on comparable pairs. -/
theorem existenceUnique (P : Type*) [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P] :
    ∃! m : ∀ x y : P, x ≤ y → ℤ, ∀ x y, x ≤ y →
      (∑ z : Icc x y, m x z.val (mem_Icc.mp z.property).1) =
        if x = y then 1 else 0 := by
  refine ⟨fun x y _ => mu x y, ?_, ?_⟩
  · intro x y h
    simpa [← attach_eq_univ, sum_attach] using row h
  intro m hm
  funext x y h
  classical
  let r := fun t => if a : x ≤ t then m x t a else 0
  have E : ∀ t ∈ Icc x y, ∑ z ∈ Icc x t, r z = if x = t then 1 else 0 := by
    intro t ht
    rw [← hm x t (mem_Icc.mp ht).1, ← sum_attach, attach_eq_univ]
    exact sum_congr rfl fun z _ => dite_eq_left (mem_Icc.mp z.property).1
  simpa [r,h] using uniqueRow x y r E y (right_mem_Icc.mpr h)

def nu (x y : P) := mu (OrderDual.toDual y) (OrderDual.toDual x)

lemma colNu {x y : P} (h : x ≤ y) :
    ∑ z ∈ Icc x y, nu z y = if x = y then 1 else 0 := by
  have H := row (P := Pᵒᵈ) (x := OrderDual.toDual y) (y := OrderDual.toDual x) h
  refine H.trans ?_
  change (if y = x then (1 : ℤ) else 0) = _
  split <;> split <;> grind

variable [DecidableLE P]

omit [LocallyFiniteOrder P] [DecidableEq P] in
lemma exchange {B : Type*} [AddCommMonoid B] (s : Finset P) (F : P → P → B) :
    ∑ w ∈ s, ∑ z ∈ s with z ≤ w, F z w =
    ∑ z ∈ s, ∑ w ∈ s with z ≤ w, F z w := by
  simp only [sum_filter]
  exact sum_comm

lemma compareEnds {x y : P} (h : x ≤ y) : nu x y = mu x y := by
  have E := exchange (Icc x y) (fun z w => mu x z * nu w y)
  have L (w) (hw : w ∈ Icc x y) :
      ∑ z ∈ Icc x y with z ≤ w, mu x z * nu w y =
      if x = w then nu w y else 0 := by
    have H : (Icc x y).filter (· ≤ w) = Icc x w := by
      ext; simp; grind [le_trans]
    rw [H, ← sum_mul, row (mem_Icc.mp hw).1]
    split <;> simp
  have R (z) (hz : z ∈ Icc x y) :
      ∑ w ∈ Icc x y with z ≤ w, mu x z * nu w y =
      if z = y then mu x z else 0 := by
    have H : (Icc x y).filter (z ≤ ·) = Icc z y := by
      ext; simp; grind [le_trans]
    rw [H, ← mul_sum, colNu (mem_Icc.mp hz).2]
    split <;> simp
  rw [sum_congr rfl L, sum_congr rfl R] at E
  simpa [h] using E

/-- nt.functions.poset-inversion.proof (b), the second summation law. -/
theorem column {x y : P} (h : x ≤ y) :
    ∑ z ∈ Icc x y, mu z y = if x = y then 1 else 0 := by
  rw [← colNu h]
  exact sum_congr rfl fun z hz => (compareEnds (mem_Icc.mp hz).2).symm

variable [LocallyFiniteOrderBot P] {A : Type*} [CommRing A]

omit [DecidableEq P] in
lemma rearrange (y : P) (a : P → P → ℤ) (f : P → A) :
    ∑ x ∈ Iic y, ∑ w ∈ Iic x, (a w x : A) * f w =
    ∑ w ∈ Iic y, ((∑ x ∈ Icc w y, a w x : ℤ) : A) * f w := by
  refine Eq.trans ?_ ((exchange (Iic y) (fun w x => (a w x : A) * f w)).trans ?_)
  · refine sum_congr rfl fun x hx => ?_
    have H : (Iic y).filter (· ≤ x) = Iic x := by
      ext; simp; grind [le_trans]
    rw [H]
  · refine sum_congr rfl fun w _ => ?_
    have H : (Iic y).filter (w ≤ ·) = Icc w y := by ext; simp [and_comm]
    rw [H, Int.cast_sum, sum_mul]

/-- nt.functions.poset-inversion.proof (c), both substitutions. -/
theorem inversion (f g : P → A) :
    (∀ y, g y = ∑ x ∈ Iic y, f x) ↔
    (∀ y, f y = ∑ x ∈ Iic y, (mu x y : A) * g x) := by
  constructor
  · intro h y
    simp only [h, mul_sum]
    rw [rearrange y (fun _ x => mu x y) f]
    symm
    rw [sum_eq_single y]
    · simp
    · intro w hw ne
      simp [column (mem_Iic.mp hw), ne]
    · simp
  · intro h y
    simp only [h]
    rw [rearrange y mu g]
    symm
    rw [sum_eq_single y]
    · simp
    · intro w hw ne
      simp [row (mem_Iic.mp hw), ne]
    · simp
end
end Arche.Lessons.ArithmeticFunctions.PosetInversion

import Arche.Lessons.FiniteChance.Entropy

/-!
# One of three cards

A result is a pair: the card that is drawn, and the card that the receiver is told.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Entropy.ThreeCards
open Finset Real
open Arche.Lessons.FiniteChance.Space Arche.Lessons.FiniteChance.Entropy
open scoped Classical

/-- Each card is drawn with the chance `1/3`, and then each of the two other cards is told with the
chance `1/2`. -/
def deal : Law (Fin 3 × Fin 3) where
  w z := 1 / 3 * if z.2 = z.1 then 0 else 1 / 2
  pos z := by split_ifs <;> norm_num
  total := by simp [Fintype.sum_prod_type, Fin.sum_univ_three]; norm_num

/-- The card drawn. -/
def X (z : Fin 3 × Fin 3) : Fin 3 := z.1
/-- What the receiver knows. -/
def Y (z : Fin 3 × Fin 3) : Fin 3 := z.2

/-- If exactly `n` values have a positive chance, and all these chances are equal, the entropy is
`log₂ n`. -/
lemma equal {Ω α : Type} [Fintype Ω] [Fintype α] (p : Law Ω) (Z : Ω → α) (n : ℕ)
    (c : #(supp p Z) = n) (h : ∀ x ∈ supp p Z, mass p Z x = (n : ℝ)⁻¹) :
    H p Z = log n / log 2 :=
  (supportBound p Z n c.le).2.2.mpr ⟨c, h⟩

/-- Step 1: six pairs with the same chance, three values of `Y` with the same chance. -/
lemma part_a : C deal X Y = 1 := by
  have m (z : Fin 3 × Fin 3) : mass deal (pair X Y) z = if z.2 = z.1 then 0 else 1 / 6 := by
    have : mass deal (pair X Y) z = deal.w z := by simp [mass, pair, X, Y]
    rw [this]; simp only [deal]; split_ifs <;> norm_num
  have s : supp deal (pair X Y) = univ.filter fun z : Fin 3 × Fin 3 => z.2 ≠ z.1 := by
    refine filter_congr fun z _ => ?_
    rw [m]; split_ifs with h <;> simp [h]
  have six : H deal (pair X Y) = log (6 : ℕ) / log 2 := by
    refine equal _ _ 6 ?_ fun z hz => ?_
    · rw [s]
      convert (by decide : #(univ.filter fun z : Fin 3 × Fin 3 => z.2 ≠ z.1) = 6)
    · rw [s] at hz
      rw [m, ite_eq_right (mem_filter.mp hz).2]; norm_num
  have my (y : Fin 3) : mass deal Y y = 1 / 3 := by
    fin_cases y <;> simp [mass, Y, deal, Fintype.sum_prod_type, Fin.sum_univ_three] <;> norm_num
  have three : H deal Y = log (3 : ℕ) / log 2 := by
    refine equal _ _ 3 ?_ fun y _ => by rw [my]; norm_num
    rw [supp, filter_true_of_mem fun y _ => by rw [my]; norm_num]; simp
  have l : log ((6 : ℕ) : ℝ) = log 2 + log ((3 : ℕ) : ℝ) := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  rw [C, six, three, l]
  field_simp [two.ne']
  ring

/-- With `n` messages the sender, who knows what the receiver knows, can always succeed. -/
def Informed (n : ℕ) : Prop := ∃ (t : Fin 3 → Fin 3 → Fin n) (g : Fin n → Fin 3 → Fin 3),
  ∀ z, 0 < deal.w z → g (t (X z) (Y z)) (Y z) = X z

/-- With `n` messages the sender, who sees only the card drawn, can always succeed. -/
def Uninformed (n : ℕ) : Prop := ∃ (t : Fin 3 → Fin n) (g : Fin n → Fin 3 → Fin 3),
  ∀ z, 0 < deal.w z → g (t (X z)) (Y z) = X z

lemma possible (z : Fin 3 × Fin 3) : 0 < deal.w z ↔ z.2 ≠ z.1 := by
  simp only [deal]; split_ifs with h <;> simp [h]

/-- For any two cards there is a third one, which the receiver may have been told. -/
lemma third : ∀ a b : Fin 3, ∃ y, y ≠ a ∧ y ≠ b := by decide

/-- Step 2: "it is the first" or "it is the second" of the two cards that are left. -/
lemma part_b : IsLeast {n | Informed n} 2 := by
  constructor
  · -- the message `0` means the first of the two cards other than `y`
    let g : Fin 2 → Fin 3 → Fin 3 := fun m y =>
      if m = 0 then (if y = 0 then 1 else 0) else (if y = 2 then 1 else 2)
    refine ⟨fun x y => if x = g 0 y then 0 else 1, g, fun z hz => ?_⟩
    rw [possible] at hz
    obtain ⟨x, y⟩ := z
    simp only [X, Y, g] at hz ⊢
    fin_cases x <;> fin_cases y <;> simp_all
  · rintro n ⟨t, g, h⟩
    -- the cards `0` and `1` are both possible for the receiver who knows the card `2`
    have ne : t 0 2 ≠ t 1 2 := fun e => by
      have a := h (0, 2) ((possible _).mpr (by decide))
      have b := h (1, 2) ((possible _).mpr (by decide))
      simp only [X, Y] at a b
      rw [e, b] at a
      exact absurd a (by decide)
    by_contra! small
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact ne (Subsingleton.elim _ _)

/-- Step 3: two cards cannot have the same message. -/
lemma part_c : IsLeast {n | Uninformed n} 3 := by
  refine ⟨⟨id, fun m _ => m, fun z _ => rfl⟩, ?_⟩
  rintro n ⟨t, g, h⟩
  have inj : Function.Injective t := fun a b e => by
    obtain ⟨y, ya, yb⟩ := third a b
    have ha := h (a, y) ((possible _).mpr ya)
    have hb := h (b, y) ((possible _).mpr yb)
    simp only [X, Y] at ha hb
    rw [← ha, e, hb]
  simpa using Fintype.card_le_of_injective t inj

/-- x.prob.entropy.three-cards.solution. (a) `H(X | Y) = 1`. (b) Two messages are needed and
sufficient if the sender knows what the receiver knows. (c) Three, if not. -/
theorem three_cards :
    C deal X Y = 1 ∧ IsLeast {n | Informed n} 2 ∧ IsLeast {n | Uninformed n} 3 :=
  ⟨part_a, part_b, part_c⟩

end Arche.Lessons.Next.N12Entropy.ThreeCards

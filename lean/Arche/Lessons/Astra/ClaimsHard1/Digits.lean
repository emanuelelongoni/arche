import Mathlib

/-! Decimal places for guests and cards, in "All in one row". -/

namespace Arche.Lessons.Astra.ClaimsHard1.Digits

open Finset

variable {A : Type*} {n : ℕ}

/-- Number in base ten, in any fixed order of the places, units first. -/
def number (order : Fin n ≃ A) (d : A → ℕ) :=
  ∑ i : Fin n, d (order i) * 10 ^ i.val

lemma decimal (f : Fin n → ℕ) :
    Nat.ofDigits 10 (List.ofFn f) = ∑ i : Fin n, f i * 10 ^ i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ih, Fin.sum_univ_succ, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

lemma places (order : Fin n ≃ A) {d t : A → ℕ}
    (hd : ∀ a, d a < 10) (ht : ∀ a, t a < 10) :
    number order d = number order t ↔ ∀ a, d a = t a := by
  constructor
  · intro eq a
    unfold number at eq
    rw [← decimal (fun i => d (order i)), ← decimal (fun i => t (order i))] at eq
    have l := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) (by simp)
      (List.forall_mem_ofFn_iff.mpr fun i => hd (order i))
      (List.forall_mem_ofFn_iff.mpr fun i => ht (order i)) eq
    simpa using congrFun (List.ofFn_injective l) (order.symm a)
  · intro h
    rw [funext h]

variable {G C : Type*} [DecidableEq G] [DecidableEq C] [Fintype C]

/-- A wish names a guest and a decision. A card is a finite set of wishes. -/
abbrev Wish (G : Type*) := G × Bool

variable (cards : C → Finset (Wish G)) (order : Fin n ≃ G ⊕ C)

def happy (f : G → Bool) := ∀ c, ∃ w ∈ cards c, f w.1 = w.2

def guest (w : Wish G) : G ⊕ C → ℕ
  | .inl g => if w.1 = g then 1 else 0
  | .inr c => if w ∈ cards c then 1 else 0

def extra (c : C) : G ⊕ C → ℕ
  | .inl _ => 0
  | .inr j => if c = j then 1 else 0

def target : G ⊕ C → ℕ
  | .inl _ => 1
  | .inr _ => 3

/-- S selects guest numbers. For each card, P selects among two separately
labelled copies of its one-place number. -/
def total (S : Finset (Wish G)) (P : C → Finset Bool) : ℕ :=
  (∑ w ∈ S, number order (guest cards w)) +
    ∑ c : C, ∑ _ ∈ P c, number order (extra c)

def columns (S : Finset (Wish G)) (P : C → Finset Bool) : G ⊕ C → ℕ
  | .inl g => (if (g, true) ∈ S then 1 else 0) + (if (g, false) ∈ S then 1 else 0)
  | .inr c => (S ∩ cards c).card + (P c).card

lemma add_column (S : Finset (Wish G)) (P : C → Finset Bool) (a : G ⊕ C) :
    (∑ w ∈ S, guest cards w a) + (∑ c, ∑ _ ∈ P c, extra c a) = columns cards S P a := by
  cases a with
  | inl g =>
    have split (w : Wish G) : guest cards w (.inl g) =
        (if (g, true) = w then 1 else 0) + (if (g, false) = w then 1 else 0) := by
      rcases w with ⟨x, b⟩
      cases b <;> simp [guest, eq_comm]
    simp only [split, sum_add_distrib, sum_ite_eq, extra, sum_const_zero, add_zero, columns]
  | inr c =>
    have eq : S.filter (fun w => w ∈ cards c) = S ∩ cards c := by ext; simp
    simp only [guest, extra, sum_boole, eq, columns]
    simp [apply_ite Finset.card]

lemma add_numbers (S : Finset (Wish G)) (P : C → Finset Bool) :
    total cards order S P = number order (columns cards S P) := by
  unfold total number
  rw [sum_comm (s := S), show (∑ c : C, ∑ _ ∈ P c, ∑ i, extra c (order i) * 10 ^ i.val) =
      ∑ i, ∑ c : C, ∑ _ ∈ P c, extra c (order i) * 10 ^ i.val by
        rw [sum_comm (s := univ) (t := univ) (f := fun i c => ∑ _ ∈ P c, extra c (order i) * 10 ^ i.val)]
        exact sum_congr rfl fun c _ => sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_column, add_mul, sum_mul, sum_mul]
  simp_rw [sum_mul]

omit [DecidableEq C] [Fintype C] in
lemma no_carry (small : ∀ c, (cards c).card ≤ 3)
    (S : Finset (Wish G)) (P : C → Finset Bool) (a : G ⊕ C) :
    columns cards S P a ≤ 5 := by
  cases a with
  | inl g => simp only [columns]; split_ifs <;> decide
  | inr c =>
    have hc := (card_le_card (inter_subset_right (s₁ := S) (s₂ := cards c))).trans (small c)
    have hp : (P c).card ≤ 2 := by simpa using card_le_univ (P c)
    exact Nat.add_le_add hc hp

lemma fill {j : ℕ} (lo : 0 < j) (hi : j ≤ 3) :
    ∃ p : Finset Bool, j + p.card = 3 := by
  interval_cases j
  · exact ⟨{true, false}, by decide⟩
  · exact ⟨{true}, by decide⟩
  · exact ⟨∅, by decide⟩

/-- For any assignment of decimal places, the constructed sum problem has
a solution precisely when the cards have a satisfying invitation. -/
theorem sums_that_think [Fintype G] (small : ∀ c, (cards c).card ≤ 3) :
    (∃ S P, total cards order S P = number order target) ↔ ∃ f, happy cards f := by
  have match_digits (S : Finset (Wish G)) (P : C → Finset Bool) :
      total cards order S P = number order target ↔
        ∀ a, columns cards S P a = target a := by
    rw [add_numbers]
    exact places order (fun a => lt_of_le_of_lt (no_carry cards small S P a) (by decide))
      (fun a => by cases a <;> norm_num [target])
  constructor
  · rintro ⟨S, P, he⟩
    have eq := (match_digits S P).mp he
    refine ⟨fun g => decide ((g, true) ∈ S), fun c => ?_⟩
    have hcard := eq (.inr c)
    simp only [columns, target] at hcard
    have hp : (P c).card ≤ 2 := by simpa using card_le_univ (P c)
    have pos : 0 < (S ∩ cards c).card := by omega
    obtain ⟨⟨g, b⟩, h⟩ := card_pos.mp pos
    obtain ⟨hs, hc⟩ := mem_inter.mp h
    refine ⟨(g, b), hc, ?_⟩
    have guest_eq := eq (.inl g)
    cases b
    · by_cases hh : (g, true) ∈ S
      · simp [columns, target, hs, hh] at guest_eq
      · simp [hh]
    · simp [hs]
  · rintro ⟨f, hf⟩
    let S : Finset (Wish G) := univ.filter (fun w => f w.1 = w.2)
    have choice (c : C) : ∃ p : Finset Bool, (S ∩ cards c).card + p.card = 3 := by
      obtain ⟨w, hw, h⟩ := hf c
      apply fill
      · exact card_pos.mpr ⟨w, mem_inter.mpr ⟨by simp [S, h], hw⟩⟩
      · exact (card_le_card inter_subset_right).trans (small c)
    choose P hp using choice
    refine ⟨S, P, (match_digits S P).mpr ?_⟩
    rintro (g|c)
    · cases h : f g <;> simp [columns, target, S, h]
    · exact hp c

end Arche.Lessons.Astra.ClaimsHard1.Digits

import Arche.Lessons.Astra.ClaimsHard1.Cards

namespace Arche.Lessons.Astra.ClaimsHard1.Count
open Cards
variable {α : Type}

/-- Charge one step for each invocation of emit, including its base case. -/
def writes : Card α → ℕ
| _ :: y :: z :: l => 1 + writes (y :: z :: l)
| _ => 1

/-- One visit per card, one per tail element to compute the next name,
and two per produced card (emit and append). -/
def work : List (Card α) → ℕ
| [] => 0
| [] :: cs => 1 + work cs
| (_::l) :: cs => 1 + l.length + 2 * writes l + work cs

lemma writes_le (l : Card α) : writes l ≤ l.length + 1 := by
  induction l using writes.induct <;> simp [writes] at * <;> omega

lemma writes_match (l : Card α) (k : ℕ) (x : Wish (α ⊕ ℕ)) :
    writes l = (emit k x l).length := by
  induction k,x,l using emit.induct <;> simp_all [writes,emit, Nat.add_comm]

lemma linear (cs : List (Card α)) : work cs ≤ 3 * size cs := by
  induction cs with
  | nil => simp [work]
  | cons c cs ih =>
    change _ ≤ 3 * (c.length + 1 + size cs)
    cases c with
    | nil => simp only [List.length_nil,work]; omega
    | cons a l => simp only [List.length_cons,work]; have := writes_le l; omega

noncomputable section
variable {P K : Type} [Fintype P] [Fintype K] [DecidableEq K]

open Frame

/-- Full scans, including every rejected candidate. Charge an iteration
for each board position, each position-tile pair in each of two passes,
each exclusion pair and each directed adjacency test. -/
def scans (P K : Type) [Fintype P] [Fintype K] :=
  (enum P).length + 2*(enum (P × K)).length + (enum (P × K × K)).length +
    (enum (P × Bool × K × K)).length

theorem certificate :
    (∀ (α : Type) (C : List (Card α)), short (cut 0 C) ∧
      work C ≤ 3 * size C ∧ (possible (cut 0 C) ↔ possible C)) ∧
    (∀ (P K : Type) [Fintype P] [Fintype K] [DecidableEq K] (J : Frame P K),
      short (cut 0 J.cards) ∧
      scans P K + 2 * size J.cards + work J.cards ≤
        6 * Fintype.card P * (1 + 3*Fintype.card K + 9*Fintype.card K^2) ∧
      (possible (cut 0 J.cards) ↔ ∃ u, J.valid u)) := by
  constructor
  · intro A cs
    obtain ⟨h,_,e⟩ := cut_correct cs
    exact ⟨h,linear cs,e⟩
  intro A B _ _ _ J
  obtain ⟨h,_,e⟩ := Cards.certificate.2 A B J
  refine ⟨h,?_,e⟩
  have w := linear J.cards
  have b := cost J
  simp only [scans,len_enum,Fintype.card_prod,Fintype.card_bool]
  nlinarith [Nat.zero_le (Fintype.card A * Fintype.card B),
    Nat.zero_le (Fintype.card A * Fintype.card B ^ 2)]
end
end Arche.Lessons.Astra.ClaimsHard1.Count

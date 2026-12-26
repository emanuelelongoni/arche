import Arche.Lessons.Next.N8Choice.PairsToFour
import Mathlib.Data.ZMod.Basic

/-! `set.choice.fair-rule.proof`: turn the round table. -/

namespace Arche.Lessons.Next.N8Choice.FairRule

open SmallSets

universe u v

variable {S : Type u} {T : Type v}

/-! ### Step 1: rules for one, two and four elements -/

/-- One element is its own winner. -/
lemma rule_one : HasFairRule.{u} 2 1 :=
  fairRule_of_description (fun _ _ _ => True)
    (fun S hS _ => by
      obtain ⟨_, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.mp hS
      exact ⟨x, trivial, fun _ _ => Subsingleton.elim _ _⟩)
    (fun _ _ _ _ _ _ _ _ => trivial)

/-- Of two elements the chosen one is the winner. -/
lemma rule_two : HasFairRule.{u} 2 2 := by
  refine fairRule_of_description (fun S c x => ∃ P, (c P).1 = x) (fun S hS c => ?_)
    (fun S T g c d h x => ?_)
  · have : Finite S := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite S
    have full : Fintype.card S = 2 := by rw [← Nat.card_eq_fintype_card, hS]
    refine ⟨_, ⟨⟨Finset.univ, full⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    obtain rfl := (Finset.card_eq_iff_eq_univ P).mp (hP.trans full.symm)
    rfl
  · rintro ⟨P, rfl⟩
    exact ⟨image g P, h P⟩

/-- A bijection that carries one vote to another respects the numbers of votes. -/
lemma votes_carried {g : S ≃ T} {c : Choices 2 S} {d : Choices 2 T} (h : Carries g c d) (x : S) :
    PairsToFour.votes d (g x) = PairsToFour.votes c x := by
  refine Nat.card_congr ⟨fun Q => ⟨image g.symm Q.1, ?_⟩, fun P => ⟨image g P.1, ?_⟩, ?_, ?_⟩
  · rw [h.symm, Q.2, g.symm_apply_apply]
  · rw [h, P.2]
  · exact fun Q => Subtype.ext (image_symm g Q.1)
  · exact fun P => Subtype.ext (by simpa using image_symm g.symm P.1)

/-- For four elements the rule for `set.choice.pairs-to-four` is fair. It speaks only of the numbers
of votes and of the choice from a pair. -/
lemma rule_four : HasFairRule.{u} 2 4 := by
  refine fairRule_of_description (fun S c x => PairsToFour.IsWinner c x)
    (fun S hS c => PairsToFour.one_winner hS c) ?_
  rintro S T g c d h x ⟨M, hM, hx⟩
  have mem : ∀ y, g y ∈ M.map g.toEmbedding ↔ y ∈ M := fun y => by simp
  refine ⟨M.map g.toEmbedding, fun y => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := g.surjective y
    rw [mem, hM, votes_carried h, ← g.forall_congr_right]
    simp only [votes_carried h]
  · have size : (M.map g.toEmbedding).card = M.card := Finset.card_map _
    rcases hx with ⟨h1, hx⟩ | ⟨h2, rfl⟩ | ⟨h3, hx⟩
    · exact .inl ⟨size.trans h1, (mem x).mpr hx⟩
    · exact .inr (.inl ⟨size.trans h2, h ⟨M, h2⟩⟩)
    · exact .inr (.inr ⟨size.trans h3, fun hn => hx ((mem x).mp hn)⟩)

/-! ### Votes given by a relation -/

/-- If of two different elements exactly one beats the other, one may choose from every pair the one
that beats the other. Every bijection that respects "beats" respects this vote. -/
lemma vote_of_relation {S : Type} (beats : S → S → Prop)
    (total : ∀ x y, x ≠ y → beats x y ∨ beats y x) (asymm : ∀ x y, beats x y → ¬ beats y x) :
    ∃ c : Choices 2 S, ∀ g : S ≃ S, (∀ x y, beats x y → beats (g x) (g y)) → Carries g c c := by
  classical
  have best : ∀ P : {P : Finset S // P.card = 2}, ∃ x : S, x ∈ P.1 ∧ ∀ y ∈ P.1, y ≠ x → beats x y := by
    rintro ⟨P, hP⟩
    obtain ⟨a, b, ne, rfl⟩ := Finset.card_eq_two.mp hP
    rcases total a b ne with h | h
    · exact ⟨a, by simp, by simp [h]⟩
    · exact ⟨b, by simp, by simp [h]⟩
  choose f mem hf using best
  refine ⟨fun P => ⟨f P, mem P⟩, fun g hg P => ?_⟩
  change f (image g P) = g (f P)
  by_contra ne
  obtain ⟨y, hy⟩ := g.surjective (f (image g P))
  have yP : y ∈ P.1 := mem_image.mp (hy ▸ mem (image g P))
  have h1 := hf _ _ (mem_image.mpr (mem P)) (Ne.symm ne)
  have h2 := hg _ _ (hf P y yP (by rintro rfl; exact ne hy.symm))
  rw [hy] at h2
  exact asymm _ _ h1 h2

/-! ### Step 3: one round table -/

/-- `y` is one of the `(n - 1)/2` next ones after `x`. -/
def Ahead (n : ℕ) (x y : ZMod n) : Prop := 1 ≤ (y - x).val ∧ (y - x).val ≤ (n - 1) / 2

lemma val_back {n : ℕ} [NeZero n] {x y : ZMod n} (ne : x ≠ y) :
    (x - y).val + (y - x).val = n ∧ 1 ≤ (y - x).val ∧ 1 ≤ (x - y).val := by
  have h0 : y - x ≠ 0 := sub_ne_zero.mpr ne.symm
  have : NeZero (y - x) := ⟨h0⟩
  have h := ZMod.val_neg_of_ne_zero (y - x)
  rw [neg_sub] at h
  have lt := ZMod.val_lt (y - x)
  have pos : (y - x).val ≠ 0 := fun e => h0 ((ZMod.val_eq_zero _).mp e)
  omega

/-- For each pair the choice falls on exactly one of the two. -/
lemma ahead_total {n : ℕ} (odd : Odd n) (x y : ZMod n) (ne : x ≠ y) : Ahead n x y ∨ Ahead n y x := by
  obtain ⟨m, rfl⟩ := odd
  have := val_back ne
  unfold Ahead
  omega

lemma ahead_asymm {n : ℕ} (odd : Odd n) (x y : ZMod n) (h : Ahead n x y) : ¬ Ahead n y x := by
  obtain ⟨m, rfl⟩ := odd
  have ne : x ≠ y := by
    rintro rfl
    simp [Ahead] at h
  have := val_back ne
  unfold Ahead at h ⊢
  omega

/-- Turning the table by one seat. -/
def turn (n : ℕ) : ZMod n ≃ ZMod n := Equiv.addRight 1

lemma turn_ahead {n : ℕ} (x y : ZMod n) (h : Ahead n x y) : Ahead n (turn n x) (turn n y) := by
  simpa [Ahead, turn] using h

lemma turn_moves {n : ℕ} (hn : 3 ≤ n) (x : ZMod n) : turn n x ≠ x := by
  have : Fact (1 < n) := ⟨by omega⟩
  simp [turn]

/-- Step 3. For odd `n ≥ 3` there is no fair rule. -/
lemma no_rule_odd {n : ℕ} (hn : 3 ≤ n) (odd : Odd n) : ¬ HasFairRule.{u} 2 n := by
  obtain ⟨c, hc⟩ := vote_of_relation (Ahead n) (ahead_total odd) (ahead_asymm odd)
  exact no_fairRule (Nat.card_zmod n) c {turn n} (by rintro _ rfl; exact hc _ turn_ahead)
    (fun x => ⟨_, rfl, turn_moves hn x⟩)

/-! ### Step 4: two round tables -/

/-- At each table the vote of Step 3; from two elements at different tables the one at the first. -/
def Beats (m n : ℕ) : ZMod m ⊕ ZMod n → ZMod m ⊕ ZMod n → Prop
  | .inl x, .inl y => Ahead m x y
  | .inr x, .inr y => Ahead n x y
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False

/-- Step 4. For even `n ≥ 6` there is no fair rule: use tables with `3` and with `n - 3` seats. -/
lemma no_rule_even {n : ℕ} (hn : 6 ≤ n) (even : Even n) : ¬ HasFairRule.{u} 2 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 + m := ⟨n - 3, by omega⟩
  have hm : 3 ≤ m := by omega
  have odd : Odd m := by
    rw [Nat.even_iff] at even
    rw [Nat.odd_iff]
    omega
  have three : Odd 3 := by decide
  obtain ⟨c, hc⟩ := vote_of_relation (Beats 3 m)
    (by
      rintro (x | x) (y | y) ne
      · exact ahead_total three x y (by simpa using ne)
      · exact .inl trivial
      · exact .inr trivial
      · exact ahead_total odd x y (by simpa using ne))
    (by
      rintro (x | x) (y | y) h
      · exact ahead_asymm three x y h
      · exact id
      · exact h.elim
      · exact ahead_asymm odd x y h)
  let first : ZMod 3 ⊕ ZMod m ≃ ZMod 3 ⊕ ZMod m := Equiv.sumCongr (turn 3) (Equiv.refl _)
  let second : ZMod 3 ⊕ ZMod m ≃ ZMod 3 ⊕ ZMod m := Equiv.sumCongr (Equiv.refl _) (turn m)
  have : NeZero m := ⟨by omega⟩
  refine no_fairRule (by rw [Nat.card_sum, Nat.card_zmod, Nat.card_zmod]) c {first, second} ?_ ?_
  · rintro _ (rfl | rfl)
    · refine hc _ ?_
      rintro (x | x) (y | y) h
      · exact turn_ahead x y h
      · trivial
      · exact h.elim
      · exact h
    · refine hc _ ?_
      rintro (x | x) (y | y) h
      · exact h
      · trivial
      · exact h.elim
      · exact turn_ahead x y h
  · rintro (x | x)
    · exact ⟨first, .inl rfl, fun h => turn_moves le_rfl x (Sum.inl_injective h)⟩
    · exact ⟨second, .inr rfl, fun h => turn_moves hm x (Sum.inr_injective h)⟩

/-- `set.choice.fair-rule.proof`. For `n ≥ 1` there is a fair rule for `n` elements, starting from a
vote, if and only if `n` is `1`, `2` or `4`. -/
theorem fair_rule (n : ℕ) (hn : 1 ≤ n) : HasFairRule.{u} 2 n ↔ n = 1 ∨ n = 2 ∨ n = 4 := by
  constructor
  · intro rule
    by_contra! h
    rcases Nat.even_or_odd n with even | odd
    · have := Nat.even_iff.mp even
      exact no_rule_even (by omega) even rule
    · exact no_rule_odd (by omega) odd rule
  · rintro (rfl | rfl | rfl)
    exacts [rule_one, rule_two, rule_four]

end Arche.Lessons.Next.N8Choice.FairRule

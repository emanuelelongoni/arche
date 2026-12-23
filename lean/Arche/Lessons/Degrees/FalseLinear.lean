import Arche.Lessons.Degrees.Chains
import Arche.Lessons.Degrees.Incomparable
import TauCeti.Computability.FriedbergMuchnik.Basic

/-! # Two sets built against each other (logic.degrees.false-linear.witness) -/

noncomputable section
open Encodable
namespace Arche.Lessons.Degrees.FalseLinear
open Shared Oracle Jump Incomparable Chains

/-- logic.degrees.false-linear: any two sets can be ranked. -/
def Claim : Prop := ∀ A B : Set ℕ, A ≤ₜ B ∨ B ≤ₜ A

/-- The sets of logic.degrees.incomparable cannot be ranked. -/
theorem not_claim : ¬ Claim := by
  obtain ⟨A, B, -, ⟨hA, hB⟩, -⟩ := incomparable
  exact fun h => (h A B).elim hA hB

/-- By the theorem of Friedberg and Muchnik (logic.degrees.friedberg-muchnik, here cited from TauCeti)
there are even two listable sets with this property. -/
theorem listable_pair :
    ∃ A B : Set ℕ, (Listable A ∅ ∧ Listable B ∅) ∧ ¬ A ≤ₜ B ∧ ¬ B ≤ₜ A := by
  obtain ⟨A, B, hA, hB, h, h'⟩ := TauCeti.friedberg_muchnik
  exact ⟨A, B, ⟨listable_empty_iff.2 hA, listable_empty_iff.2 hB⟩,
    fun k => h (red_iff_turingReducible.1 k), fun k => h' (red_iff_turingReducible.1 k)⟩

/-! ### What is true -/

/-- `{2x : x ∈ A} ∪ {2x + 1 : x ∈ B}`. -/
def join (A B : Set ℕ) : Set ℕ := {n | ∃ x ∈ A, n = 2 * x} ∪ {n | ∃ x ∈ B, n = 2 * x + 1}

lemma chi_join (A B : Set ℕ) (n : ℕ) :
    chi (join A B) n = if n % 2 = 0 then chi A (n / 2) else chi B (n / 2) := by
  refine Bool.eq_iff_iff.2 ?_
  rw [chi_iff]
  split_ifs with h <;> rw [chi_iff] <;> constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · simpa using hx
    · omega
  · exact fun hx => .inl ⟨_, hx, by omega⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · omega
    · rwa [show (2 * x + 1) / 2 = x by omega]
  · exact fun hx => .inr ⟨_, hx, by omega⟩

/-- If `χ_B(x) = χ_A(h(x))` for a computable `h`, then `B ≤_T A`. -/
lemma red_of_map {A B : Set ℕ} {h : ℕ → ℕ} (hh : Primrec h) (hB : ∀ x, chi B x = chi A (h x)) :
    B ≤ₜ A :=
  red_iff_computableIn.2 (RecursiveIn.of_eq
    ((red_iff_computableIn.1 (red_refl A)).comp hh.computableIn) fun x => by rw [hB])

/-- Both sets are computable from the union. -/
lemma red_join_left (A B : Set ℕ) : A ≤ₜ join A B :=
  red_of_map (Primrec.nat_mul.comp (.const 2) .id) fun x => by simp [chi_join]

lemma red_join_right (A B : Set ℕ) : B ≤ₜ join A B :=
  red_of_map (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id)) fun x => by
    rw [chi_join, ite_eq_right (by simp only [id]; omega)]
    congr 1; simp only [id]; omega

/-- The union is computable from each set from which both are. -/
lemma join_red {A B C : Set ℕ} (hA : A ≤ₜ C) (hB : B ≤ₜ C) : join A B ≤ₜ C := by
  have hif : Primrec fun q : ℕ × Bool × Bool => if q.1 % 2 = 0 then q.2.1 else q.2.2 :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .fst (.const 2)) (.const 0))
      (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)
  have hhalf : ComputableIn {C.oracle} fun n : ℕ => n / 2 :=
    (Primrec.nat_div.comp .id (.const 2)).computableIn
  exact red_iff_computableIn.2 (RecursiveIn.of_eq (hif.computableIn.comp (ComputableIn.id.pair
    (((red_iff_computableIn.1 hA).comp hhalf).pair ((red_iff_computableIn.1 hB).comp hhalf))))
    fun n => by rw [chi_join]; rfl)

/-- logic.degrees.false-linear.witness. The claim is false: there are sets `A, B ≤_T ∅'` with `A ≰_T B`
and `B ≰_T A`, and even two listable ones. What is true: the degree of `{2x : x ∈ A} ∪ {2x + 1 : x ∈ B}`
is the least upper bound of the degrees of `A` and `B`. -/
theorem falseLinear : ¬ Claim ∧
    (∃ A B : Set ℕ, (Listable A ∅ ∧ Listable B ∅) ∧ ¬ A ≤ₜ B ∧ ¬ B ≤ₜ A) ∧
    (∀ A B : Set ℕ, A ≤ₜ join A B ∧ B ≤ₜ join A B ∧
      ∀ C : Set ℕ, A ≤ₜ C → B ≤ₜ C → join A B ≤ₜ C) ∧
    ∀ a b : Degree, ∃ s, a ≤ s ∧ b ≤ s ∧ ∀ c, a ≤ c → b ≤ c → s ≤ c := by
  refine ⟨not_claim, listable_pair,
    fun A B => ⟨red_join_left A B, red_join_right A B, fun _ => join_red⟩, fun a b => ?_⟩
  induction a, b using Quotient.inductionOn₂ with | _ A B
  refine ⟨⟦join A B⟧, red_join_left A B, red_join_right A B, fun c hA hB => ?_⟩
  induction c using Quotient.inductionOn with | _ C
  exact join_red hA hB

end Arche.Lessons.Degrees.FalseLinear

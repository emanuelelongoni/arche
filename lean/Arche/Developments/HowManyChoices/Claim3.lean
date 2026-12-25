import Arche.Lessons.First.W9Counting.Multinomial

set_option autoImplicit false

namespace Arche.Developments.HowManyChoices.Claim3

/-!
Certificate for the claim `m3` of `dev.comb.tally.multinomial.how-many-choices`, stated in the section
"How many words belong to one selection?".

The letters are `Y = 0`, `P = 1`, `A = 2`, and `letters` says how often each occurs. `Named letters` is
the type of the six letters with names, pairs of a letter and a number: `Y1, P1, P2, A1, A2, A3`.
`Word 6 letters` is the type of the words of length `6` with these letters.
-/

open Finset Function Arche.Lessons.First.W9Counting.Words Arche.Lessons.First.W9Counting.Multinomial

/-- If one forgets in steps, the sizes of the fibres are multiplied. -/
theorem fibres_multiply {X Y Z : Type*} [Finite X] [Finite Y] (f : X → Y) (g : Y → Z) (a b : ℕ)
    (hf : ∀ y, Nat.card {x // f x = y} = a) (hg : ∀ z, Nat.card {y // g y = z} = b) (z : Z) :
    Nat.card {x // g (f x) = z} = a * b := by
  rw [← hg z]
  refine card_of_fibres (fun x : {x // g (f x) = z} => (⟨f x.1, x.2⟩ : {y // g y = z})) a ?_
  rintro ⟨y, hy⟩
  rw [← hf y]
  exact Nat.card_congr
    { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
      invFun := fun x => ⟨⟨x.1, by rw [x.2, hy]⟩, Subtype.ext x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- One `Y`, two `P`, three `A`. -/
def letters : Fin 3 → ℕ := ![1, 2, 3]

/-- The sum of the numbers of letters is `6`. -/
theorem six : 6 = ∑ i, letters i := by decide

/-- The sets of three places among six. -/
abbrev Places := {s : Finset (Fin 6) // #s = 3}

/-- The set of the places of the letter `A` in a word. -/
def placesA (w : Word 6 letters) : Places := ⟨univ.filter fun p => w.1 p = 2, card_lastPlaces w⟩

/-- The set of the places of the letter `P` in a word. -/
def placesP (w : Word 6 letters) : Finset (Fin 6) := {p | w.1 p = 1}

/-- There are 60 words. -/
theorem card_word : Nat.card (Word 6 letters) = 60 := by
  have h := formula_by_names six
  norm_num [letters, Fin.prod_univ_three, Nat.factorial] at h
  exact_mod_cast h

/-- There are 20 sets of three places. -/
theorem card_places : Nat.card Places = 20 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]
  rfl

/-- Two of the three places that are left can be chosen in 3 ways. -/
theorem card_second (s : Places) : Nat.card {t : Finset (Fin 6) // #t = 2 ∧ Disjoint s.1 t} = 3 := by
  have h : Nat.card (powersetCard 2 s.1ᶜ) = 3 := by
    rw [Nat.card_eq_finsetCard, card_powersetCard, card_compl, s.2]
    rfl
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)).trans h
  rw [mem_powersetCard, subset_compl_iff_disjoint_left, and_comm]

/-- The two choices, one after the other. -/
abbrev Choices := Σ s : Places, {t : Finset (Fin 6) // #t = 2 ∧ Disjoint s.1 t}

/-- The two choices that belong to a word: the places of `A` and the places of `P`. -/
def choices (w : Word 6 letters) : Choices :=
  ⟨placesA w, placesP w, by
    have h := w.2 1
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h, by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [placesA, placesP, mem_filter, mem_univ, true_and] at hp hp'
    rw [hp] at hp'
    exact absurd hp' (by decide)⟩

/-- `20 · 3 = 60`. -/
theorem card_choices : Nat.card Choices = 60 := by
  rw [Nat.card_sigma, sum_congr rfl fun s _ => card_second s, sum_const, card_univ,
    ← Nat.card_eq_fintype_card, card_places]
  rfl

/-- A word is known when the places of `A` and of `P` are known, and every choice gives a word. -/
theorem choices_bijective : Bijective choices := by
  refine Injective.bijective_of_nat_card_le (fun v w h => ?_) (by rw [card_word, card_choices])
  have h1 : (placesA v).1 = (placesA w).1 := congrArg (fun c : Choices => c.1.1) h
  have h2 : placesP v = placesP w := congrArg (fun c : Choices => c.2.1) h
  apply Subtype.ext
  funext p
  have e1 := Finset.ext_iff.1 h1 p
  have e2 := Finset.ext_iff.1 h2 p
  simp only [placesA, placesP, mem_filter, mem_univ, true_and] at e1 e2
  omega

/-- Every fibre of the map from the words to the sets of places of `A` has 3 elements. -/
theorem card_fibre_placesA (s : Places) : Nat.card {w // placesA w = s} = 3 := by
  refine Eq.trans ?_ (card_second s)
  refine Nat.card_eq_of_bijective (fun w => ⟨placesP w.1, ?_⟩) ⟨fun v w h => ?_, fun t => ?_⟩
  · obtain ⟨w, rfl⟩ := w
    exact (choices w).2.2
  · obtain ⟨v, rfl⟩ := v
    obtain ⟨w, hw⟩ := w
    refine Subtype.ext (choices_bijective.1 (Sigma.subtype_ext hw.symm ?_))
    exact congrArg Subtype.val h
  · obtain ⟨w, hw⟩ := choices_bijective.2 ⟨s, t⟩
    exact ⟨⟨w, congrArg Sigma.fst hw⟩, Subtype.ext (congrArg (fun c : Choices => c.2.1) hw)⟩

/-- Every fibre of the map that forgets the names has 12 elements. -/
theorem card_fibre_forget (w : Word 6 letters) : Nat.card {a // forget six a = w} = 12 := by
  rw [card_names, card_name_choices]
  decide

/-- The claim `m3`. -/
theorem certificate :
    -- if one forgets in steps, the sizes of the fibres are multiplied
    (∀ (X Y Z : Type*) [Finite X] [Finite Y] [Finite Z] (f : X → Y) (g : Y → Z) (a b : ℕ),
      (∀ y, Nat.card {x // f x = y} = a) → (∀ z, Nat.card {y // g y = z} = b) →
      (∀ z, Nat.card {x // (g ∘ f) x = z} = a * b) ∧
      Nat.card X = a * Nat.card Y ∧ a * Nat.card Y = a * b * Nat.card Z) ∧
    -- 720 arrangements of the six letters with names, 60 words, 20 sets of three places
    (Nat.card (Arrangement 6 (Named letters)) = 720 ∧ Nat.card (Word 6 letters) = 60 ∧
      Nat.card Places = 20) ∧
    -- `forget` replaces each letter with a name by the letter
    (∀ (a : Arrangement 6 (Named letters)) (p : Fin 6), (forget six a).1 p = (a.1 p).1) ∧
    -- the fibres: 12, 3 and 36 = 3! 3!
    ((∀ w, Nat.card {a // forget six a = w} = 12) ∧ (∀ s, Nat.card {w // placesA w = s} = 3) ∧
      (∀ s, Nat.card {a // placesA (forget six a) = s} = 36) ∧
      36 = Nat.factorial 3 * Nat.factorial 3) ∧
    -- three places for `A` in 20 ways, then two of the other three for `P` in 3 ways, give each word
    -- exactly once, and `20 · 3 = 60`
    ((∀ s : Places, Nat.card {t : Finset (Fin 6) // #t = 2 ∧ Disjoint s.1 t} = 3) ∧
      Bijective choices ∧ 20 * 3 = 60) := by
  refine ⟨fun X Y Z _ _ _ f g a b hf hg => ⟨fibres_multiply f g a b hf hg, card_of_fibres f a hf, ?_⟩,
    ⟨?_, card_word, card_places⟩, fun _ _ => rfl, ⟨card_fibre_forget, card_fibre_placesA,
      fibres_multiply _ _ 12 3 card_fibre_forget card_fibre_placesA, by decide⟩,
    card_second, choices_bijective, by norm_num⟩
  · rw [card_of_fibres g b hg, mul_assoc]
  · rw [card_full_arrangements (card_named six)]
    rfl

end Arche.Developments.HowManyChoices.Claim3

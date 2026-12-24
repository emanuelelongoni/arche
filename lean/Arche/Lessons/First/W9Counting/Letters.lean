import Arche.Lessons.First.W9Counting.Multinomial

/-!
# The letters of a river

The words with the letters of MISSISSIPPI are counted, first all of them and then those in which no
two letters S are neighbours (`x.comb.tally.letters`).
-/

namespace Arche.Lessons.First.W9Counting.Letters

open Finset Words Multinomial

/-! ### Gaps -/

/-- The number of elements of `T` below `p`. -/
def below (T : Finset ℕ) (p : ℕ) : ℕ := #{q ∈ T | q < p}

/-- The gap that contains the place `p`, if `T` is the set of the places of the letters S: the
number of places before `p` that carry another letter. -/
def gap (T : Finset ℕ) (p : ℕ) : ℕ := p - below T p

/-- The place of the letter S that is put into the gap `g`, if `G` is the set of the gaps used:
before it stand `g` other letters and one S for each smaller gap in `G`. -/
def place (G : Finset ℕ) (g : ℕ) : ℕ := g + below G g

/-- No two elements are neighbours. -/
def Separated (T : Finset ℕ) : Prop := ∀ p ∈ T, p + 1 ∉ T

theorem below_mono (T : Finset ℕ) {p q : ℕ} (h : p ≤ q) : below T p ≤ below T q :=
  card_le_card fun x hx => by
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩

theorem below_lt (T : Finset ℕ) {p q : ℕ} (hp : p ∈ T) (h : p < q) : below T p < below T q :=
  card_lt_card <| Finset.ssubset_iff_of_subset
    (fun x hx => by
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, by omega⟩) |>.2 ⟨p, by simp [hp, h]⟩

theorem below_le (T : Finset ℕ) (p : ℕ) : below T p ≤ p := by
  have h : {q ∈ T | q < p} ⊆ range p := fun x hx => mem_range.2 (mem_filter.1 hx).2
  exact (card_le_card h).trans_eq (card_range p)

/-- `gap T p` counts the places before `p` outside `T`. -/
theorem gap_eq (T : Finset ℕ) (p : ℕ) : gap T p = #(range p \ T) := by
  have h : {q ∈ T | q < p} = range p ∩ T := by ext; simp [and_comm]
  have := card_sdiff_add_card_inter (range p) T
  rw [card_range, ← h] at this
  unfold gap below
  omega

theorem place_strictMono (G : Finset ℕ) : StrictMono (place G) := fun g h hgh => by
  have := below_mono G hgh.le
  unfold place
  omega

/-- No two letters S are neighbours exactly if each gap contains at most one of them. -/
theorem separated_iff (T : Finset ℕ) : Separated T ↔ Set.InjOn (gap T) T := by
  constructor
  · intro hT
    have key {p q : ℕ} (hp : p ∈ T) (hq : q ∈ T) (h : p < q) : gap T p < gap T q := by
      have h1 : p + 1 ∉ T := hT p hp
      have h2 : p + 1 < q := lt_of_le_of_ne h fun e => h1 (e ▸ hq)
      rw [gap_eq, gap_eq]
      refine card_lt_card <| Finset.ssubset_iff_of_subset
        (fun x hx => ?_) |>.2 ⟨p + 1, by simp [h1, h2]⟩
      simp only [mem_sdiff, mem_range] at hx ⊢
      exact ⟨by omega, hx.2⟩
    intro p hp q hq h
    rcases lt_trichotomy p q with h' | h' | h'
    · exact absurd h (key hp hq h').ne
    · exact h'
    · exact absurd h (key hq hp h').ne'
  · intro hinj p hp hp1
    have : gap T p = gap T (p + 1) := by
      rw [gap_eq, gap_eq, range_add_one, insert_sdiff_of_mem _ hp]
    have := hinj hp hp1 this
    omega

theorem gap_mono (T : Finset ℕ) {p q : ℕ} (h : p ≤ q) : gap T p ≤ gap T q := by
  rw [gap_eq, gap_eq]
  exact card_le_card (sdiff_subset_sdiff (range_mono h) subset_rfl)

/-- The set `T` is recovered from the set of the gaps that contain one of its elements. -/
theorem place_gap (T : Finset ℕ) (hT : Separated T) :
    (T.image (gap T)).image (place (T.image (gap T))) = T := by
  have hinj := (separated_iff T).1 hT
  have h (p) (hp : p ∈ T) : place (T.image (gap T)) (gap T p) = p := by
    have : below (T.image (gap T)) (gap T p) = below T p := by
      unfold below
      rw [filter_image, card_image_of_injOn (hinj.mono fun x hx => (mem_filter.1 hx).1)]
      congr 1
      ext q
      simp only [mem_filter]
      refine and_congr_right fun hq => ⟨fun h => ?_, fun h => ?_⟩
      · by_contra h'
        exact absurd (gap_mono T (not_lt.1 h')) (not_le.2 h)
      · exact lt_of_le_of_ne (gap_mono T h.le) fun e => h.ne (hinj hq hp e)
    have := below_le T p
    unfold place gap at *
    omega
  rw [image_image]
  exact (image_congr h).trans image_id

theorem below_place (G : Finset ℕ) (g : ℕ) : below (G.image (place G)) (place G g) = below G g := by
  unfold below
  rw [filter_image, card_image_of_injective _ (place_strictMono G).injective]
  simp only [(place_strictMono G).lt_iff_lt]

/-- Every set `G` of gaps is possible. -/
theorem gap_place (G : Finset ℕ) : (G.image (place G)).image (gap (G.image (place G))) = G := by
  rw [image_image]
  refine (image_congr fun g _ => ?_).trans image_id
  change place G g - below (G.image (place G)) (place G g) = g
  rw [below_place, place, Nat.add_sub_cancel]

theorem separated_place (G : Finset ℕ) : Separated (G.image (place G)) := by
  intro p hp hp1
  obtain ⟨g, hg, rfl⟩ := mem_image.1 hp
  obtain ⟨h, _, hh⟩ := mem_image.1 hp1
  have hlt : g < h := (place_strictMono G).lt_iff_lt.1 (by omega)
  have := below_lt G hg hlt
  unfold place at hh
  omega

/-- If `m` letters S stand at `m` of `m + l` places, there are `l + 1` gaps, and the separated sets
of places correspond to the sets of `m` gaps. -/
theorem card_separated (m l : ℕ) :
    Nat.card {T : Finset ℕ // (T ⊆ range (l + m) ∧ #T = m) ∧ Separated T} = (l + 1).choose m := by
  have h : Nat.card (powersetCard m (range (l + 1))) = (l + 1).choose m := by
    rw [Nat.card_eq_finsetCard, card_powersetCard, card_range]
  rw [← h]
  refine Nat.card_eq_of_bijective (fun T => ⟨T.1.image (gap T.1), ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨T, ⟨hT, hm⟩, hs⟩ := T
    refine mem_powersetCard.2 ⟨fun g hg => ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hg
      have h1 := gap_mono T (mem_range.1 (hT hp)).le
      rw [gap_eq T (l + m), card_sdiff_of_subset hT, card_range, hm] at h1
      change gap T p ∈ _
      exact mem_range.2 (by omega)
    · exact (card_image_of_injOn ((separated_iff T).1 hs)).trans hm
  · rintro ⟨T, _, hT⟩ ⟨T', _, hT'⟩ h
    have h' : T.image (gap T) = T'.image (gap T') := congrArg Subtype.val h
    apply Subtype.ext
    change T = T'
    rw [← place_gap T hT, ← place_gap T' hT', h']
  · rintro ⟨G, hG⟩
    obtain ⟨hG, hm⟩ := mem_powersetCard.1 hG
    refine ⟨⟨G.image (place G), ⟨fun p hp => ?_, ?_⟩, separated_place G⟩,
      Subtype.ext (gap_place G)⟩
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hp
      have h1 := below_lt G hg (mem_range.1 (hG hg))
      have h2 : below G (l + 1) ≤ m := hm ▸ card_filter_le _ _
      have := mem_range.1 (hG hg)
      unfold place
      exact mem_range.2 (by omega)
    · rw [card_image_of_injective _ (place_strictMono G).injective, hm]

/-! ### The words -/

/-- The four letters M, I, P, S; the letter S is the last one. -/
abbrev M : Fin 4 := 0
@[inherit_doc M] abbrev I : Fin 4 := 1
@[inherit_doc M] abbrev P : Fin 4 := 2
@[inherit_doc M] abbrev S : Fin 4 := 3

/-- One M, four I, two P and four S. -/
def letters : Fin 4 → ℕ := ![1, 4, 2, 4]

/-- The word MISSISSIPPI has these letters. -/
theorem mississippi (i : Fin 4) :
    Nat.card {p // (![M, I, S, S, I, S, S, I, P, P, I] : Fin 11 → Fin 4) p = i} = letters i := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  revert i
  decide

/-- Step 1. The number of all words with these letters. -/
theorem all_words : multinom 11 letters = 34650 := by
  have h := formula_by_names (n := 11) (k := letters) (by decide)
  norm_num [letters, Fin.prod_univ_four, Nat.factorial] at h
  exact_mod_cast h

/-- Step 2. The number of words with the seven letters M, I, I, I, I, P, P. -/
theorem without_S : multinom 7 (![1, 4, 2] : Fin 3 → ℕ) = 105 := by
  have h := formula_by_names (n := 7) (k := (![1, 4, 2] : Fin 3 → ℕ)) (by decide)
  norm_num [Fin.prod_univ_three, Nat.factorial] at h
  exact_mod_cast h

/-- No two letters S stand next to each other. -/
def Good (w : Fin 11 → Fin 4) : Prop := ∀ p q : Fin 11, q.val = p.val + 1 → ¬ (w p = S ∧ w q = S)

/-- The places of the letters S, as numbers below `11`. -/
def placesS (w : Fin 11 → Fin 4) : Finset ℕ := (lastPlaces w).map Fin.valEmbedding

theorem mem_placesS (w : Fin 11 → Fin 4) (p : Fin 11) : p.val ∈ placesS w ↔ w p = S := by
  simp only [placesS, mem_map, Fin.valEmbedding_apply, lastPlaces, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨q, hq, e⟩ => Fin.ext e ▸ hq, fun h => ⟨p, h, rfl⟩⟩

theorem placesS_sub (w : Fin 11 → Fin 4) : placesS w ⊆ range (7 + 4) := fun x hx => by
  obtain ⟨p, _, rfl⟩ := mem_map.1 hx
  exact mem_range.2 p.2

theorem good_iff (w : Fin 11 → Fin 4) : Good w ↔ Separated (placesS w) := by
  constructor
  · intro h x hx hx1
    have h1 := mem_range.1 (placesS_sub w hx)
    have h2 := mem_range.1 (placesS_sub w hx1)
    exact h ⟨x, h1⟩ ⟨x + 1, h2⟩ rfl ⟨(mem_placesS w ⟨x, h1⟩).1 hx, (mem_placesS w ⟨x + 1, h2⟩).1 hx1⟩
  · rintro h p q hpq ⟨hp, hq⟩
    refine h _ ((mem_placesS w p).2 hp) ?_
    rw [← hpq]
    exact (mem_placesS w q).2 hq

/-- Step 2. Delete the letters S. A word without neighbouring letters S is recovered from the word
of the other seven letters and from the set of the four gaps that contained an S. -/
theorem good_words : Nat.card {w : Word 11 letters // Good w.1} = 105 * (8).choose 4 := by
  rw [← card_separated 4 7]
  have : Finite {T : Finset ℕ // (T ⊆ range (7 + 4) ∧ #T = 4) ∧ Separated T} :=
    Nat.finite_of_card_ne_zero (by rw [card_separated 4 7]; decide)
  refine card_of_fibres (fun w : {w : Word 11 letters // Good w.1} =>
    (⟨placesS w.1.1, ⟨placesS_sub _, by
      rw [placesS, card_map, card_lastPlaces w.1]; rfl⟩, (good_iff _).1 w.2⟩ :
      {T : Finset ℕ // (T ⊆ range (7 + 4) ∧ #T = 4) ∧ Separated T})) _ ?_
  rintro ⟨T, ⟨hT, hm⟩, hs⟩
  -- the set `T`, seen among the eleven places
  let s : Finset (Fin 11) := univ.filter fun p => p.val ∈ T
  have hsT : s.map Fin.valEmbedding = T := by
    ext x
    simp only [s, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    exact ⟨fun ⟨p, hp, e⟩ => e ▸ hp, fun hx => ⟨⟨x, mem_range.1 (hT hx)⟩, hx, rfl⟩⟩
  have hcard : #s = letters (Fin.last 3) := by
    rw [← card_map Fin.valEmbedding, hsT, hm]; rfl
  have hiff (w : Word 11 letters) : placesS w.1 = T ↔ lastPlaces w.1 = s := by
    rw [← hsT, placesS, map_inj]
  have hw := card_fibre s hcard
  have h3 : (fun i : Fin 3 => letters i.castSucc) = ![1, 4, 2] := by decide
  rw [h3, show 11 - letters (Fin.last 3) = 7 from rfl, without_S] at hw
  rw [← hw]
  refine Nat.card_eq_of_bijective
    (fun w => ⟨w.1.1, (hiff _).1 (congrArg Subtype.val w.2)⟩) ⟨fun w w' h => ?_, fun w => ?_⟩
  · have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  · have hT' := (hiff w.1).2 w.2
    exact ⟨⟨⟨w.1, (good_iff _).2 (hT' ▸ hs)⟩, Subtype.ext hT'⟩, rfl⟩

/-- `x.comb.tally.letters.solution`. There are `34650` words of length `11` with one M, four I, two
P and four S, and in `7350` of them no two letters S are neighbours. -/
theorem solution :
    Nat.card {w : Fin 11 → Fin 4 // ∀ i, Nat.card {p // w p = i} = letters i} = 34650 ∧
    Nat.card {w : {w : Fin 11 → Fin 4 // ∀ i, Nat.card {p // w p = i} = letters i} //
      ∀ p q : Fin 11, q.val = p.val + 1 → ¬ (w.1 p = S ∧ w.1 q = S)} = 7350 :=
  ⟨all_words, good_words.trans (by decide)⟩

end Arche.Lessons.First.W9Counting.Letters

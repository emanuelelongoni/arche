import Arche.Developments.OpenPlaces.Claim2
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.List.Rotate

set_option autoImplicit false

namespace Arche.Developments.OpenPlaces.Claim5
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Laws.Reading
open Arche.Developments.OpenPlaces.Claim2 (isTerm_iff Passes opens)

/-!
Certificate for the claim `m5` of `dev.alg.laws.unique-reading.open-places`, stated in the problem
"Begin somewhere else".

There is one symbol `+`, with two places, and one variable `x`. To begin a word at another place of
the circle is to rotate the list: `w.rotate i` is `w` read from its place `i`, where the first place
is `0`. The weight `d w` is the height of the page: it rises by one at each `+` and falls by one at
each `x`, and `d u` is the height after the beginning `u`.
-/

/-- The signature with the symbol `+` alone. -/
abbrev sig : Signature := ⟨Unit, fun _ => 2⟩
/-- The letters `+` and `x`. -/
abbrev L := Letter sig Unit
/-- The letter `+`. -/
abbrev plus : L := .inl ()
/-- The letter `x`. -/
abbrev x : L := .inr ()

/-- The word `w` has `n` letters `+` and `n + 1` letters `x`. -/
def OneMore (n : ℕ) (w : List L) : Prop := w.count plus = n ∧ w.count x = n + 1

theorem length_eq (w : List L) : w.length = w.count plus + w.count x := by
  induction w with
  | nil => rfl
  | cons l w ih => rcases l with ⟨⟩ | ⟨⟩ <;> simp [ih] <;> omega

theorem d_eq (w : List L) : d w = w.count plus - w.count x := by
  induction w with
  | nil => rfl
  | cons l w ih => rcases l with ⟨⟩ | ⟨⟩ <;> simp [ih, wt] <;> ring

theorem OneMore.length {n : ℕ} {w : List L} (h : OneMore n w) : w.length = 2 * n + 1 := by
  rw [length_eq, h.1, h.2]; omega

theorem OneMore.d {n : ℕ} {w : List L} (h : OneMore n w) : d w = -1 := by
  rw [d_eq, h.1, h.2]; push_cast; ring

theorem OneMore.rotate {n : ℕ} {w : List L} (h : OneMore n w) (i : ℕ) : OneMore n (w.rotate i) :=
  ⟨((w.rotate_perm i).count_eq _).trans h.1, ((w.rotate_perm i).count_eq _).trans h.2⟩

/-- The word `u ++ v` is cut where its lowest height is reached for the first time: before the cut
the height is larger, and after it never smaller than at the cut. -/
def LowestCut (u v : List L) : Prop :=
  (∀ a, a <+: u → a ≠ u → d u < d a) ∧ ∀ b, b <+: v → d u ≤ d (u ++ b)

/-- There is such a cut. -/
theorem exists_cut (w : List L) : ∃ u v, w = u ++ v ∧ LowestCut u v := by
  induction w with
  | nil => exact ⟨[], [], rfl, fun a h ne => absurd (List.prefix_nil.1 h) ne, fun b h => by
      simp [List.prefix_nil.1 h]⟩
  | cons l w ih =>
    obtain ⟨u, v, rfl, h1, h2⟩ := ih
    by_cases hl : wt l + d u < 0
    · refine ⟨l :: u, v, rfl, fun a ha ne => ?_, fun b hb => ?_⟩
      · rcases List.prefix_cons_iff.1 ha with rfl | ⟨a', rfl, ha'⟩
        · simpa using hl
        · have := h1 a' ha' fun e => ne (by rw [e])
          simp only [d_cons]
          omega
      · have := h2 b hb
        simp only [List.cons_append, d_cons]
        omega
    · refine ⟨[], l :: (u ++ v), rfl, fun a h ne => absurd (List.prefix_nil.1 h) ne, fun b hb => ?_⟩
      rcases List.prefix_cons_iff.1 hb with rfl | ⟨b', rfl, hb'⟩
      · simp
      · have : d u ≤ d b' := by
          rcases List.prefix_or_prefix_of_prefix hb' (List.prefix_append u v) with h | h
          · by_cases e : b' = u
            · rw [e]
            · exact (h1 b' h e).le
          · obtain ⟨c, rfl⟩ := h
            exact h2 c ((List.prefix_append_right_inj u).1 hb')
        simp only [List.nil_append, d_cons, d_nil]
        omega

/-- Read from such a cut the word is a term. -/
theorem cut_isTerm {u v : List L} (h : d (u ++ v) = -1) (c : LowestCut u v) : IsTerm (v ++ u) := by
  rw [d_append] at h
  refine P.isTerm (fun e => ?_) ⟨by rw [d_append]; omega, fun t ht ne => ?_⟩
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e
    simp at h
  · rcases List.prefix_or_prefix_of_prefix ht (List.prefix_append v u) with h' | h'
    · have := c.2 t h'
      rw [d_append] at this
      omega
    · obtain ⟨a, rfl⟩ := h'
      have := c.1 a ((List.prefix_append_right_inj v).1 ht) fun e => ne (by rw [e])
      rw [d_append]
      omega

/-- If `u ++ v` is a term, and `u` and `v` are not empty, then `v ++ u` is not a term. -/
theorem not_both {u v : List L} (hu : u ≠ []) (hv : v ≠ []) (h : IsTerm (u ++ v)) :
    ¬ IsTerm (v ++ u) := by
  intro h'
  have h1 := h.p.2 u (List.prefix_append u v) (by simpa using hv.symm)
  have h2 := h'.p.2 v (List.prefix_append v u) (by simpa using hu.symm)
  have h3 := h.p.1
  rw [d_append] at h3
  omega

theorem not_term_rotate {t : List L} (h : IsTerm t) {m : ℕ} (h0 : 0 < m) (hm : m < t.length) :
    ¬ IsTerm (t.rotate m) := by
  rw [List.rotate_eq_drop_append_take hm.le]
  refine not_both (fun e => ?_) (fun e => ?_) (by rwa [List.take_append_drop])
  · rcases List.take_eq_nil_iff.1 e with e | e
    · omega
    · simp [e] at hm
  · have := List.drop_eq_nil_iff.1 e
    omega

theorem exists_start {n : ℕ} {w : List L} (h : OneMore n w) :
    ∃ i : Fin (2 * n + 1), IsTerm (w.rotate i) := by
  obtain ⟨u, v, rfl, c⟩ := exists_cut w
  refine ⟨⟨u.length % (2 * n + 1), Nat.mod_lt _ (by omega)⟩, ?_⟩
  change IsTerm ((u ++ v).rotate (u.length % (2 * n + 1)))
  rw [← h.length, List.rotate_mod, List.rotate_append_length_eq]
  exact cut_isTerm h.d c

theorem rotate_sub (w : List L) {i j : ℕ} (hij : i ≤ j) : (w.rotate i).rotate (j - i) = w.rotate j := by
  rw [List.rotate_rotate, Nat.add_sub_cancel' hij]

theorem start_unique {n : ℕ} {w : List L} (h : OneMore n w) {i j : ℕ} (hj : j < 2 * n + 1)
    (hij : i < j) (ti : IsTerm (w.rotate i)) : ¬ IsTerm (w.rotate j) := by
  rw [← rotate_sub w hij.le]
  exact not_term_rotate ti (by omega) (by rw [(h.rotate i).length]; omega)

/-- The beginnings of the circle give different words. -/
theorem rotations_ne {n : ℕ} {w : List L} (h : OneMore n w) {i j : ℕ} (hj : j < 2 * n + 1)
    (hij : i < j) : w.rotate i ≠ w.rotate j := by
  intro e
  -- otherwise the term would be read from two of them
  obtain ⟨s, hs⟩ := exists_start (h.rotate i)
  refine not_term_rotate hs (m := j - i) (by omega) (by rw [((h.rotate i).rotate s).length]; omega) ?_
  rwa [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate, rotate_sub w hij.le, ← e]

/-- The words with `a` letters `+` and `b` letters `x`. -/
def words : ℕ → ℕ → Finset (List L)
  | 0, 0 => {[]}
  | a + 1, 0 => (words a 0).image (plus :: ·)
  | 0, b + 1 => (words 0 b).image (x :: ·)
  | a + 1, b + 1 => (words a (b + 1)).image (plus :: ·) ∪ (words (a + 1) b).image (x :: ·)

theorem mem_words (w : List L) : ∀ a b, w ∈ words a b ↔ w.count plus = a ∧ w.count x = b := by
  induction w with
  | nil => rintro (_ | a) (_ | b) <;> simp [words]
  | cons l w ih =>
    rcases l with ⟨⟩ | ⟨⟩ <;> rintro (_ | a) (_ | b) <;> simp [words, ih]

theorem card_words : ∀ a b, (words a b).card = (a + b).choose a
  | 0, 0 => by simp [words]
  | a + 1, 0 => by
    rw [words, Finset.card_image_of_injective _ List.cons_injective, card_words a 0]; simp
  | 0, b + 1 => by
    rw [words, Finset.card_image_of_injective _ List.cons_injective, card_words 0 b]; simp
  | a + 1, b + 1 => by
    rw [words, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ List.cons_injective,
      Finset.card_image_of_injective _ List.cons_injective, card_words a (b + 1),
      card_words (a + 1) b, show a + 1 + (b + 1) = a + (b + 1) + 1 by ring, Nat.choose_succ_succ,
      show a + 1 + b = a + (b + 1) by ring]
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v, -, e⟩ := Finset.mem_image.1 h2
    simp at e

/-- There are `binom(2n + 1, n)` words with `n` letters `+` and `n + 1` letters `x`. -/
theorem card_oneMore (n : ℕ) : Nat.card {w : List L // OneMore n w} = (2 * n + 1).choose n := by
  have e := Nat.card_congr (Equiv.subtypeEquivRight (p := OneMore n) (q := fun w => w ∈ words n (n + 1))
    fun w => (mem_words w n (n + 1)).symm)
  rw [e, Nat.card_eq_fintype_card, Fintype.card_coe, card_words, show n + (n + 1) = 2 * n + 1 by ring]

/-- The number of terms with `n` letters `+` and `n + 1` letters `x`. -/
noncomputable def terms (n : ℕ) : ℕ := Nat.card {w : List L // IsTerm w ∧ OneMore n w}

/-- Each word arises from exactly one term and exactly one of the `2n + 1` places. -/
theorem turning (n : ℕ) : Function.Bijective
    (fun p : {w : List L // IsTerm w ∧ OneMore n w} × Fin (2 * n + 1) =>
      (⟨p.1.1.rotate p.2, p.1.2.2.rotate p.2⟩ : {w : List L // OneMore n w})) := by
  constructor
  · rintro ⟨⟨t, ht, hn⟩, i⟩ ⟨⟨t', ht', hn'⟩, i'⟩ e
    have e : t.rotate i = t'.rotate i' := congrArg Subtype.val e
    have hr : t ~r t' := (List.IsRotated.forall t i).symm.trans (e ▸ List.IsRotated.forall t' i')
    obtain ⟨m, hm⟩ := hr
    have hm' : t.rotate (m % t.length) = t' := by rw [List.rotate_mod, hm]
    have hlt : m % t.length < t.length := Nat.mod_lt _ (by rw [hn.length]; omega)
    have h0 : m % t.length = 0 := by
      by_contra h0
      exact not_term_rotate ht (Nat.pos_of_ne_zero h0) hlt (hm' ▸ ht')
    rw [h0, List.rotate_zero] at hm'
    subst hm'
    have hi : i = i' := by
      rcases lt_trichotomy i i' with h | h | h
      · exact absurd e (rotations_ne hn i'.2 h)
      · exact h
      · exact absurd e.symm (rotations_ne hn i.2 h)
    rw [hi]
  · rintro ⟨w, hw⟩
    obtain ⟨i, hi⟩ := exists_start hw
    refine ⟨⟨⟨w.rotate i, hi, hw.rotate i⟩, ⟨(2 * n + 1 - i) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩⟩,
      Subtype.ext ?_⟩
    change (w.rotate i).rotate ((2 * n + 1 - i) % (2 * n + 1)) = w
    have hl := List.rotate_mod (w.rotate i) (2 * n + 1 - i)
    rw [(hw.rotate i).length] at hl
    rw [hl, rotate_sub w i.2.le, ← hw.length, List.rotate_length]

theorem terms_mul (n : ℕ) : terms n * (2 * n + 1) = (2 * n + 1).choose n := by
  rw [← card_oneMore, ← Nat.card_congr (Equiv.ofBijective _ (turning n)), Nat.card_prod, Nat.card_fin]
  rfl

theorem terms_eq (n : ℕ) : terms n = (2 * n + 1).choose n / (2 * n + 1) :=
  (Nat.div_eq_of_eq_mul_left (by omega) (terms_mul n).symm).symm

/-- These are the Catalan numbers. -/
theorem terms_eq_catalan (n : ℕ) : terms n = catalan n := by
  have h1 := terms_mul n
  have h2 := succ_mul_catalan_eq_centralBinom n
  have h3 := Nat.choose_mul_succ_eq (2 * n) n
  rw [show 2 * n + 1 - n = n + 1 by omega, ← h1, ← Nat.centralBinom_eq_two_mul_choose, ← h2] at h3
  have h4 : (2 * n + 1) * (n + 1) * catalan n = (2 * n + 1) * (n + 1) * terms n := by linarith
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) h4).symm

/-- The claim `m5`. -/
theorem certificate :
    (∀ (n : ℕ) (w : List L), OneMore n w →
      -- exactly one of the `2n + 1` starting places gives a term
      (∃! i : Fin (2 * n + 1), IsTerm (w.rotate i)) ∧
      -- there is a cut where the lowest height is reached for the first time, and it gives a term
      ((∃ u v, w = u ++ v ∧ LowestCut u v) ∧
        ∀ u v, w = u ++ v → LowestCut u v → IsTerm (v ++ u)) ∧
      -- the `2n + 1` rotations are different words
      (∀ i j : Fin (2 * n + 1), w.rotate i = w.rotate j → i = j)) ∧
    -- `x x + + x` gives the term `+ + x x x`, starting with the first `+`, at the place `2`
    (OneMore 2 [x, x, plus, plus, x] ∧
      [x, x, plus, plus, x].idxOf plus = 2 ∧
      [x, x, plus, plus, x].rotate 2 = [plus, plus, x, x, x] ∧
      IsTerm [plus, plus, x, x, x]) ∧
    -- the number of words, and the number of terms among them
    (∀ n : ℕ, Nat.card {w : List L // OneMore n w} = (2 * n + 1).choose n ∧
      (2 * n + 1) ∣ (2 * n + 1).choose n ∧
      Nat.card {w : List L // IsTerm w ∧ OneMore n w} = (2 * n + 1).choose n / (2 * n + 1) ∧
      Nat.card {w : List L // IsTerm w ∧ OneMore n w} = catalan n) ∧
    -- the first five numbers
    [0, 1, 2, 3, 4].map (fun n => Nat.card {w : List L // IsTerm w ∧ OneMore n w}) =
      [1, 1, 2, 5, 14] := by
  refine ⟨fun n w h => ⟨?_, ⟨exists_cut w, ?_⟩, ?_⟩, ⟨⟨by decide, by decide⟩, by decide, rfl, ?_⟩,
    fun n => ⟨card_oneMore n, ⟨terms n, (terms_mul n).symm.trans (Nat.mul_comm _ _)⟩, terms_eq n,
      terms_eq_catalan n⟩, ?_⟩
  · obtain ⟨i, hi⟩ := exists_start h
    refine ⟨i, hi, fun j hj => ?_⟩
    rcases lt_trichotomy i j with l | l | l
    · exact absurd hj (start_unique h j.2 l hi)
    · exact l.symm
    · exact absurd hi (start_unique h i.2 l hj)
  · rintro u v rfl c
    exact cut_isTerm h.d c
  · intro i j e
    rcases lt_trichotomy i j with l | l | l
    · exact absurd e (rotations_ne h j.2 l)
    · exact l
    · exact absurd e.symm (rotations_ne h i.2 l)
  · rw [isTerm_iff]
    simp [Passes, opens]
  · change [terms 0, terms 1, terms 2, terms 3, terms 4] = _
    simp only [terms_eq]
    decide

end Arche.Developments.OpenPlaces.Claim5

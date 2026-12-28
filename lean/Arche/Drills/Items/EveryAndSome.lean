import Mathlib.Data.PNat.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Certificates for the fixed drills of `logic.sentences.quantifiers`.
-/

set_option autoImplicit false

open Filter

universe u v

namespace Arche.Drills.Items.EveryAndSome

/-! ### Who is named first? -/

/-- Drill `logic.sentences.quantifiers/divisible`. With `x` and `y` in `{1, …, 6}` the sentences 0, 2
and 3 are true and sentence 1 is false. The smallest positive number that is a multiple of all six is
`60`; `x = y` serves for the first, `y = 1` for the third and the fourth. -/
theorem divisible :
    let S : Finset ℕ := {1, 2, 3, 4, 5, 6}
    (∀ y ∈ S, ∃ x ∈ S, y ∣ x) ∧ (¬ ∃ x ∈ S, ∀ y ∈ S, y ∣ x) ∧
    (∀ x ∈ S, ∃ y ∈ S, y ∣ x) ∧ (∃ y ∈ S, ∀ x ∈ S, y ∣ x) ∧
    IsLeast {x : ℕ | 0 < x ∧ ∀ y ∈ S, y ∣ x} 60 ∧
    (∀ y : ℕ, y ∣ y) ∧ (∀ x ∈ S, 1 ∣ x) := by
  intro S
  refine ⟨by decide, by decide, by decide, by decide, ⟨⟨by decide, by decide⟩, ?_⟩,
    dvd_refl, fun x _ => one_dvd x⟩
  rintro x ⟨h0, h⟩
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  omega

/-- The set `K` consists of prime numbers, and each number of `A` is divided by one of them. -/
def Enough (K A : Finset ℕ) : Prop := (∀ p ∈ K, p.Prime) ∧ ∀ a ∈ A, ∃ p ∈ K, p ∣ a

/-- Drill `logic.sentences.quantifiers/how-many-primes`. The least number of primes is `4`, `1` and
`2`. Each of `2, 3, 5, 7` is opened only by itself, and these four are enough for the first row; `2`
alone opens the second row; in the last row `2` opens `6` and `10` but not `15`, which is opened by
`3` and by `5` only; no prime divides all three. -/
theorem how_many_primes :
    IsLeast {m | ∃ K, Enough K {2, 3, 4, 5, 6, 7, 8, 9, 10} ∧ K.card = m} 4 ∧
    IsLeast {m | ∃ K, Enough K {2, 4, 6, 8, 10, 12, 14, 16} ∧ K.card = m} 1 ∧
    IsLeast {m | ∃ K, Enough K {6, 10, 15} ∧ K.card = m} 2 ∧
    (∀ q ∈ ({2, 3, 5, 7} : Finset ℕ), ∀ p : ℕ, p.Prime → (p ∣ q ↔ p = q)) ∧
    Enough {2, 3, 5, 7} {2, 3, 4, 5, 6, 7, 8, 9, 10} ∧
    Enough {2} {2, 4, 6, 8, 10, 12, 14, 16} ∧
    (2 ∣ 6 ∧ 2 ∣ 10 ∧ ¬ 2 ∣ 15) ∧ (∀ p : ℕ, p.Prime → (p ∣ 15 ↔ p = 3 ∨ p = 5)) ∧
    (Enough {2, 3} {6, 10, 15} ∧ Enough {2, 5} {6, 10, 15}) ∧
    ¬ ∃ p : ℕ, p.Prime ∧ p ∣ 6 ∧ p ∣ 10 ∧ p ∣ 15 := by
  have self : ∀ q ∈ ({2, 3, 5, 7} : Finset ℕ), ∀ p : ℕ, p.Prime → (p ∣ q ↔ p = q) := by
    intro q hq p hp
    have : q.Prime := by
      revert q
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro q (rfl | rfl | rfl | rfl) <;> norm_num
    exact Nat.prime_dvd_prime_iff_eq hp this
  have e1 : Enough {2, 3, 5, 7} {2, 3, 4, 5, 6, 7, 8, 9, 10} := ⟨by norm_num, by decide⟩
  have e2 : Enough {2} {2, 4, 6, 8, 10, 12, 14, 16} := ⟨by norm_num, by decide⟩
  have e3 : Enough {2, 3} {6, 10, 15} := ⟨by norm_num, by decide⟩
  have e4 : Enough {2, 5} {6, 10, 15} := ⟨by norm_num, by decide⟩
  have none : ¬ ∃ p : ℕ, p.Prime ∧ p ∣ 6 ∧ p ∣ 10 ∧ p ∣ 15 := by
    rintro ⟨p, hp, h6, h10, h15⟩
    have h1 : p ∣ 1 := Nat.dvd_sub (Nat.dvd_add h6 h10) h15
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  refine ⟨⟨⟨_, e1, by decide⟩, ?_⟩, ⟨⟨_, e2, by decide⟩, ?_⟩, ⟨⟨_, e3, by decide⟩, ?_⟩, self, e1, e2,
    by decide, ?_, ⟨e3, e4⟩, none⟩
  · rintro m ⟨K, ⟨hp, h⟩, rfl⟩
    have sub : ({2, 3, 5, 7} : Finset ℕ) ⊆ K := by
      intro q hq
      obtain ⟨p, hpK, hd⟩ := h q (by revert q; decide)
      exact (self q hq p (hp p hpK)).1 hd ▸ hpK
    exact Finset.card_le_card sub
  · rintro m ⟨K, ⟨-, h⟩, rfl⟩
    obtain ⟨p, hpK, -⟩ := h 2 (by decide)
    exact Finset.card_pos.2 ⟨p, hpK⟩
  · rintro m ⟨K, ⟨hp, h⟩, rfl⟩
    by_contra hc
    have hc : K.card ≤ 1 := by omega
    obtain ⟨p, hpK, h6⟩ := h 6 (by decide)
    obtain ⟨q, hqK, h10⟩ := h 10 (by decide)
    obtain ⟨r, hrK, h15⟩ := h 15 (by decide)
    rw [Finset.card_le_one.1 hc q hqK p hpK] at h10
    rw [Finset.card_le_one.1 hc r hrK p hpK] at h15
    exact none ⟨p, hp p hpK, h6, h10, h15⟩
  · intro p hp
    rw [show 15 = 3 * 5 from rfl, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_five]

/-- Drill `logic.sentences.quantifiers/no-children`. For a person without children both sentences are
true. In general the first is false exactly when some child does not speak Latin, and the two
together say that there are no children. -/
theorem no_children {Person : Type u} (ChildOf : Person → Person → Prop) (Latin : Person → Prop)
    (a : Person) :
    ((¬ ∃ c, ChildOf c a) →
      (∀ c, ChildOf c a → Latin c) ∧ ¬ ∃ c, ChildOf c a ∧ Latin c) ∧
    ((¬ ∀ c, ChildOf c a → Latin c) ↔ ∃ c, ChildOf c a ∧ ¬ Latin c) ∧
    (((∀ c, ChildOf c a → Latin c) ∧ ¬ ∃ c, ChildOf c a ∧ Latin c) ↔ ¬ ∃ c, ChildOf c a) :=
  ⟨fun h => ⟨fun c hc => absurd ⟨c, hc⟩ h, fun ⟨c, hc, _⟩ => h ⟨c, hc⟩⟩, by push Not; rfl,
    fun ⟨h, k⟩ ⟨c, hc⟩ => k ⟨c, hc, h c hc⟩,
    fun h => ⟨fun c hc => absurd ⟨c, hc⟩ h, fun ⟨c, hc, _⟩ => h ⟨c, hc⟩⟩⟩

/-! ### May one exchange them? -/

/-- The assumption `A` is enough: for every non-empty `Y` and every `W` such that each `y` has a
number `x ≥ 1` with `W x y`, if `A` holds, then one `x` serves for every `y`. -/
def EnoughToSwap (A : ∀ Y : Type u, (ℕ+ → Y → Prop) → Prop) : Prop :=
  ∀ (Y : Type u) (W : ℕ+ → Y → Prop), Nonempty Y → (∀ y, ∃ x, W x y) → A Y W → ∃ x, ∀ y, W x y

/-- If `x` serves for `y`, so does every larger number. -/
def LargerServes (Y : Type u) (W : ℕ+ → Y → Prop) : Prop :=
  ∀ x x' y, W x y → x < x' → W x' y

/-- Drill `logic.sentences.quantifiers/enough-to-swap`. Options 1 and 2 are enough, for sets of every
universe. Options 0 and 3 are not, with the counterexamples of the notes: `x = y` on `{1, 2}`, and
`x ≥ y` on all numbers. -/
theorem enough_to_swap :
    (¬ EnoughToSwap.{0} fun Y _ => Finite Y) ∧
    (EnoughToSwap.{u} fun Y W => Finite Y ∧ LargerServes Y W) ∧
    (EnoughToSwap.{u} fun Y _ => ∃ y : Y, ∀ z, z = y) ∧
    (¬ EnoughToSwap.{0} LargerServes) ∧
    ((∀ y : ({1, 2} : Finset ℕ+), ∃ x : ℕ+, x = y) ∧
      ¬ ∃ x : ℕ+, ∀ y : ({1, 2} : Finset ℕ+), x = y) ∧
    ((∀ y : ℕ+, ∃ x, y ≤ x) ∧ LargerServes ℕ+ (fun x y => y ≤ x) ∧ ¬ ∃ x : ℕ+, ∀ y, y ≤ x) := by
  have two : (∀ y : ({1, 2} : Finset ℕ+), ∃ x : ℕ+, x = y) ∧
      ¬ ∃ x : ℕ+, ∀ y : ({1, 2} : Finset ℕ+), x = y :=
    ⟨fun y => ⟨y, rfl⟩, fun ⟨x, h⟩ =>
      absurd ((h ⟨1, by decide⟩).symm.trans (h ⟨2, by decide⟩)) (by decide)⟩
  have all : (∀ y : ℕ+, ∃ x, y ≤ x) ∧ LargerServes ℕ+ (fun x y => y ≤ x) ∧
      ¬ ∃ x : ℕ+, ∀ y, y ≤ x :=
    ⟨fun y => ⟨y, le_rfl⟩, fun _ _ _ h k => h.trans k.le,
      fun ⟨x, h⟩ => absurd (h (x + 1)) (not_le.2 (PNat.lt_add_right x 1))⟩
  refine ⟨fun h => two.2 (h ({1, 2} : Finset ℕ+) (fun x y => x = y)
    ⟨⟨1, by decide⟩⟩ two.1 (inferInstanceAs (Finite ({1, 2} : Finset ℕ+)))), ?_, ?_,
    fun h => all.2.2 (h _ (fun x y => y ≤ x) ⟨1⟩ all.1 all.2.1), two, all⟩
  · rintro Y W ⟨y₀⟩ h ⟨fin, up⟩
    have : Fintype Y := Fintype.ofFinite Y
    choose g hg using h
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ g ⟨y₀, Finset.mem_univ _⟩
    refine ⟨g m, fun y => ?_⟩
    rcases (hm y (Finset.mem_univ y)).eq_or_lt with e | l
    · exact e ▸ hg y
    · exact up _ _ _ (hg y) l
  · rintro Y W - h ⟨y, hy⟩
    obtain ⟨x, hx⟩ := h y
    exact ⟨x, fun z => hy z ▸ hx⟩

/-- Drill `logic.sentences.quantifiers/smallest-delta`. Line 0 is right: `a / 2` can be chosen. Line 1
does not follow: whatever numbers `d a` were chosen, there is no smallest among them, and the numbers
`a / 2` take every positive value. Lines 2 and 3 do follow from the lines before. The conclusion is
false. For finitely many `a`, at least one, there is a smallest `d a`, and it serves for all of
them. -/
theorem smallest_delta :
    (∀ a : ℝ, 0 < a → 0 < a / 2 ∧ a / 2 < a) ∧
    (∀ d : ℝ → ℝ, (∀ a, 0 < a → 0 < d a ∧ d a < a) → ¬ ∃ m, IsLeast (d '' {a | 0 < a}) m) ∧
    ((fun a : ℝ => a / 2) '' {a | 0 < a} = {b | 0 < b}) ∧
    (∀ (d : ℝ → ℝ) (m : ℝ), (∀ a, 0 < a → 0 < d a ∧ d a < a) → IsLeast (d '' {a | 0 < a}) m →
      0 < m ∧ ∀ a, 0 < a → m ≤ d a ∧ d a < a) ∧
    (¬ ∃ m : ℝ, 0 < m ∧ ∀ a, 0 < a → m < a) ∧
    (∀ (A : Finset ℝ) (d : ℝ → ℝ), A.Nonempty → (∀ a ∈ A, 0 < d a ∧ d a < a) →
      ∃ m, IsLeast (d '' A) m ∧ 0 < m ∧ ∀ a ∈ A, m < a) := by
  have follow : ∀ (d : ℝ → ℝ) (m : ℝ), (∀ a, 0 < a → 0 < d a ∧ d a < a) →
      IsLeast (d '' {a | 0 < a}) m → 0 < m ∧ ∀ a, 0 < a → m ≤ d a ∧ d a < a := by
    rintro d m hd ⟨⟨b, hb, rfl⟩, least⟩
    exact ⟨(hd b hb).1, fun a ha => ⟨least ⟨a, ha, rfl⟩, (hd a ha).2⟩⟩
  have no : ¬ ∃ m : ℝ, 0 < m ∧ ∀ a, 0 < a → m < a := fun ⟨m, h0, h⟩ => lt_irrefl m (h m h0)
  refine ⟨fun a ha => ⟨by linarith, by linarith⟩, ?_, ?_, follow, no, ?_⟩
  · rintro d hd ⟨m, hm⟩
    obtain ⟨h0, h⟩ := follow d m hd hm
    exact no ⟨m, h0, fun a ha => (h a ha).1.trans_lt (h a ha).2⟩
  · ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha : 0 < a := ha
      exact half_pos ha
    · intro hb
      have hb : 0 < b := hb
      have : 0 < 2 * b := by linarith
      exact ⟨2 * b, this, by simp⟩
  · intro A d ne hd
    obtain ⟨b, hb, least⟩ := Finset.exists_min_image A d ne
    refine ⟨d b, ⟨⟨b, hb, rfl⟩, ?_⟩, (hd b hb).1, fun a ha => (least a ha).trans_lt (hd a ha).2⟩
    rintro _ ⟨a, ha, rfl⟩
    exact least a ha

/-- A table: it notes for each of the two keys `x` and each of the two doors `y` whether `x` opens
`y`. -/
abbrev Table : Type := Fin 2 → Fin 2 → Bool

/-- Drill `logic.sentences.quantifiers/count-the-tables`. Of the `16` tables the first sentence is true
in `9` and the second in `7`. For one door there are `3` ways to be opened by some key; a given key
opens both doors in `4` tables, and both keys do in one. In exactly `2` tables only the first sentence
is true, and there each key opens exactly one door, and not the same one. -/
theorem count_the_tables :
    Fintype.card Table = 16 ∧
    (Finset.univ.filter fun W : Table => ∀ y, ∃ x, W x y).card = 9 ∧
    (Finset.univ.filter fun W : Table => ∃ x, ∀ y, W x y).card = 7 ∧
    (Finset.univ.filter fun c : Fin 2 → Bool => ∃ x, c x).card = 3 ∧
    (∀ x, (Finset.univ.filter fun W : Table => ∀ y, W x y).card = 4) ∧
    (Finset.univ.filter fun W : Table => ∀ x y, W x y).card = 1 ∧
    (Finset.univ.filter fun W : Table => (∀ y, ∃ x, W x y) ∧ ¬ ∃ x, ∀ y, W x y).card = 2 ∧
    (∀ W : Table, ((∀ y, ∃ x, W x y) ∧ ¬ ∃ x, ∀ y, W x y) ↔
      ∃ d : Fin 2 → Fin 2, d 0 ≠ d 1 ∧ ∀ x y, W x y ↔ y = d x) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The term of the long "or" that belongs to the map `g` from the 3 doors to the 2 keys: the set of
its parts, where the part `(x, y)` says "the key `x` opens the door `y`". -/
def term (g : Fin 3 → Fin 2) : Finset (Fin 2 × Fin 3) := Finset.univ.image fun y => (g y, y)

/-- Drill `logic.sentences.quantifiers/terms`. The three brackets multiplied out are the long "or" of
the terms `term g`. There are `8` different terms, each with `3` parts; `2` of them take the same key
each time, and these together say that there is a master key. -/
theorem terms :
    (∀ W : Fin 2 → Fin 3 → Prop,
      ((W 0 0 ∨ W 1 0) ∧ (W 0 1 ∨ W 1 1) ∧ (W 0 2 ∨ W 1 2) ↔ ∀ y, ∃ x, W x y) ∧
      ((∀ y, ∃ x, W x y) ↔ ∃ g, ∀ z ∈ term g, W z.1 z.2) ∧
      ((∃ x, ∀ y, W x y) ↔ ∃ g, (∃ x, ∀ y, g y = x) ∧ ∀ z ∈ term g, W z.1 z.2)) ∧
    (Finset.univ.image term).card = 8 ∧
    (∀ g, (term g).card = 3) ∧
    ((Finset.univ.filter fun g : Fin 3 → Fin 2 => ∃ x, ∀ y, g y = x).image term).card = 2 := by
  refine ⟨fun W => ⟨?_, ?_, ?_⟩, by decide, by decide, by decide⟩
  · simp [Fin.forall_fin_succ, Fin.exists_fin_two]
  · simp only [term, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    exact Classical.skolem
  · simp only [term, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    constructor
    · rintro ⟨x, h⟩
      exact ⟨fun _ => x, ⟨x, fun _ => rfl⟩, h⟩
    · rintro ⟨g, ⟨x, hx⟩, h⟩
      exact ⟨x, fun y => hx y ▸ h y⟩

/-! ### Say the opposite -/

/-- Towns, the houses of each town, the windows of each house, and which windows are lit. A town
without houses and a house without windows are allowed. -/
structure Land where
  /-- the towns -/
  Town : Type u
  /-- the houses of a town -/
  House : Town → Type u
  /-- the windows of a house -/
  Window : ∀ t, House t → Type u
  /-- the window is lit -/
  Lit : ∀ t h, Window t h → Prop

namespace Land

/-- In every town there is a house in which every window is lit. -/
def Sentence (L : Land.{u}) : Prop := ∀ t, ∃ h, ∀ w, L.Lit t h w

/-- Option 0: in every town every house has a dark window. -/
def Option0 (L : Land.{u}) : Prop := ∀ t, ∀ h, ∃ w, ¬ L.Lit t h w

/-- Option 1: there is a town in which no window is lit. -/
def Option1 (L : Land.{u}) : Prop := ∃ t, ¬ ∃ h w, L.Lit t h w

/-- Option 2: there is a town in which every house has a dark window. -/
def Option2 (L : Land.{u}) : Prop := ∃ t, ∀ h, ∃ w, ¬ L.Lit t h w

/-- Option 3: there is a town with a house that has a dark window. -/
def Option3 (L : Land.{u}) : Prop := ∃ t h, ∃ w, ¬ L.Lit t h w

end Land

/-- Drill `logic.sentences.quantifiers/dark-window`. Option 2 is the denial. There is a land, in which
each house has windows, where the sentence is false and options 0 and 1 are false too, and one where
the sentence and option 3 are both true. If there is a town, option 0 implies the denial; if each
house has a window, option 1 does. Without that condition it does not: the last part is a land in
which no window is lit and the sentence is true. -/
theorem dark_window :
    (∀ L : Land.{u}, ¬ L.Sentence ↔ L.Option2) ∧
    (∃ L : Land.{0}, (∀ t h, Nonempty (L.Window t h)) ∧
      ¬ L.Sentence ∧ ¬ L.Option0 ∧ ¬ L.Option1) ∧
    (∃ L : Land.{0}, (∀ t h, Nonempty (L.Window t h)) ∧ L.Sentence ∧ L.Option3) ∧
    (∀ L : Land.{u}, Nonempty L.Town → L.Option0 → ¬ L.Sentence) ∧
    (∀ L : Land.{u}, (∀ t h, Nonempty (L.Window t h)) → L.Option1 → ¬ L.Sentence) ∧
    (∃ L : Land.{0}, L.Option1 ∧ L.Sentence) := by
  refine ⟨fun L => ?_, ⟨⟨Bool, fun _ => Unit, fun _ _ => Bool, fun t _ w => t = true ∨ w = true⟩,
      fun _ _ => ⟨true⟩, ?_, ?_, ?_⟩,
    ⟨⟨Unit, fun _ => Bool, fun _ _ => Unit, fun _ h _ => h = true⟩, fun _ _ => ⟨()⟩,
      fun _ => ⟨true, fun _ => rfl⟩, ⟨(), false, (), Bool.false_ne_true⟩⟩, ?_, ?_,
    ⟨⟨Unit, fun _ => Unit, fun _ _ => Empty, fun _ _ _ => True⟩, ⟨(), fun ⟨_, w, _⟩ => w.elim⟩,
      fun _ => ⟨(), fun w => w.elim⟩⟩⟩
  · simp only [Land.Sentence, Land.Option2]
    push Not
    rfl
  · intro h
    obtain ⟨_, h⟩ := h false
    simpa using h false
  · intro h
    obtain ⟨w, h⟩ := h true ()
    exact h (.inl rfl)
  · rintro ⟨t, h⟩
    exact h ⟨(), true, .inr rfl⟩
  · rintro L ⟨t⟩ h s
    obtain ⟨k, hk⟩ := s t
    obtain ⟨w, hw⟩ := h t k
    exact hw (hk w)
  · rintro L win ⟨t, h⟩ s
    obtain ⟨k, hk⟩ := s t
    obtain ⟨w⟩ := win t k
    exact h ⟨k, w, hk w⟩

/-- Option 0: there are `ε > 0` and `N` such that `|a n| ≥ ε` for every `n ≥ N`. -/
def StaysAway (a : ℕ+ → ℝ) : Prop := ∃ ε > 0, ∃ N, ∀ n ≥ N, ε ≤ |a n|

/-- Option 1: there is `ε > 0` such that for every `N` there is `n ≥ N` with `|a n| ≥ ε`. -/
def AgainAndAgain (a : ℕ+ → ℝ) : Prop := ∃ ε > 0, ∀ N, ∃ n ≥ N, ε ≤ |a n|

/-- Option 2: for every `ε > 0` and every `N` there is `n ≥ N` with `|a n| ≥ ε`. -/
def EveryBound (a : ℕ+ → ℝ) : Prop := ∀ ε > 0, ∀ N, ∃ n ≥ N, ε ≤ |a n|

/-- Option 3: for every `ε > 0` there is `N` such that `|a n| ≥ ε` for every `n ≥ N`. -/
def BeyondEveryBound (a : ℕ+ → ℝ) : Prop := ∀ ε > 0, ∃ N, ∀ n ≥ N, ε ≤ |a n|

/-- The sequence `0, 1, 0, 1, …`, whose first term is `a 1 = 0`. -/
def zeroOne (n : ℕ+) : ℝ := if Even (n : ℕ) then 1 else 0

/-- Drill `logic.sentences.quantifiers/not-to-zero`. Option 1 says that the sequence does not tend to
`0`. The sequence `0, 1, 0, 1, …` does not tend to `0`, returns to `0` again and again, and refutes
option 0; the sequence `1, 1, 1, …` refutes options 2 and 3. Option 2 says that the sequence is
unbounded, and option 3 that `|a n|` tends to infinity. -/
theorem not_to_zero :
    (∀ a : ℕ+ → ℝ, ¬ Tendsto a atTop (nhds 0) ↔ AgainAndAgain a) ∧
    (¬ Tendsto zeroOne atTop (nhds 0) ∧ (∀ N, ∃ n ≥ N, zeroOne n = 0) ∧ ¬ StaysAway zeroOne) ∧
    (¬ Tendsto (fun _ : ℕ+ => (1 : ℝ)) atTop (nhds 0) ∧
      ¬ EveryBound (fun _ => 1) ∧ ¬ BeyondEveryBound (fun _ => 1)) ∧
    (∀ a, EveryBound a ↔ ¬ ∃ C, ∀ n, |a n| ≤ C) ∧
    (∀ a, BeyondEveryBound a ↔ Tendsto (fun n => |a n|) atTop atTop) := by
  have main : ∀ a : ℕ+ → ℝ, ¬ Tendsto a atTop (nhds 0) ↔ AgainAndAgain a := by
    intro a
    simp only [Metric.tendsto_atTop, Real.dist_eq, sub_zero, AgainAndAgain]
    push Not
    rfl
  have zero : ∀ N, ∃ n ≥ N, zeroOne n = 0 := fun N => by
    refine ⟨2 * N + 1, ?_, ?_⟩
    · rw [ge_iff_le, ← PNat.coe_le_coe]
      push_cast
      omega
    · have : ¬ Even ((2 * N + 1 : ℕ+) : ℕ) := by
        push_cast
        simp
      simp only [zeroOne, ite_eq_right this]
  refine ⟨main, ⟨(main _).2 ⟨1, one_pos, fun N => ⟨2 * N, ?_, ?_⟩⟩, zero, ?_⟩,
    ⟨(main _).2 ⟨1, one_pos, fun N => ⟨N, le_rfl, by simp⟩⟩, ?_, ?_⟩, fun a => ⟨?_, ?_⟩,
    fun a => ⟨?_, ?_⟩⟩
  · rw [ge_iff_le, ← PNat.coe_le_coe]
    push_cast
    omega
  · have : Even ((2 * N : ℕ+) : ℕ) := by
      push_cast
      simp
    simp only [zeroOne, ite_eq_left this, abs_one, le_refl]
  · rintro ⟨ε, h0, N, h⟩
    obtain ⟨n, hn, hz⟩ := zero N
    have := h n hn
    rw [hz, abs_zero] at this
    linarith
  · intro h
    obtain ⟨n, -, h⟩ := h 2 two_pos 1
    norm_num at h
  · intro h
    obtain ⟨N, h⟩ := h 2 two_pos
    have := h N le_rfl
    norm_num at this
  · rintro h ⟨C, hC⟩
    obtain ⟨n, -, hn⟩ := h (|C| + 1) (by positivity) 1
    linarith [hC n, le_abs_self C]
  · intro h ε _ N
    by_contra hc
    push Not at hc
    refine h ⟨ε + ∑ i ∈ Finset.Icc 1 N, |a i|, fun n => ?_⟩
    have nonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 N, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rcases le_total N n with hn | hn
    · linarith [hc n hn]
    · have := Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg _)
        (Finset.mem_Icc.2 ⟨(PNat.coe_le_coe 1 n).1 n.2, hn⟩)
      linarith
  · intro h
    refine tendsto_atTop_atTop.2 fun b => ?_
    obtain ⟨N, hN⟩ := h (|b| + 1) (by positivity)
    exact ⟨N, fun n hn => by linarith [hN n hn, le_abs_self b]⟩
  · intro h ε _
    exact tendsto_atTop_atTop.1 h ε

end Arche.Drills.Items.EveryAndSome

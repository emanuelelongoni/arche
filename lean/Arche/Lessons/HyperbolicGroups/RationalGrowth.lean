import Arche.Lessons.HyperbolicGroups.ConeTypes
import Arche.Lessons.Automata.Counting

/-! `grp.hyperbolic.rational-growth`: the first shortest words form a regular language. -/

namespace Arche.Lessons.HyperbolicGroups.RationalGrowth

open Arche.Lessons.HyperbolicGroups Words ConeTypes

variable {G I : Type} [Group G] (S : Group.Generators G I)

/-- `Σ`, the set of the elements of length `1`. -/
abbrev Letter : Type := {a : G // S.wordLength a = 1}

lemma letters_finite [Finite I] : Finite (Letter S) :=
  Set.Finite.subset (s := ball S 1) (t := {a | S.wordLength a = 1}) (ball_finite S 1)
    fun a (h : S.wordLength a = 1) => by
      change (S.wordLength a : ℝ) ≤ 1
      simp [h]

variable {S} in
/-- The value of a word with letters in `Σ`. -/
def value (w : List (Letter S)) : G := (w.map Subtype.val).prod

variable {S}

lemma value_append (u w : List (Letter S)) : value (u ++ w) = value u * value w := by
  simp [value]

lemma value_single (a : Letter S) : value [a] = a.1 := by simp [value]

lemma value_nil : value ([] : List (Letter S)) = 1 := rfl

lemma value_le (w : List (Letter S)) : S.wordLength (value w) ≤ w.length := by
  induction w with
  | nil => simp [value]
  | cons a w ih =>
    have := S.wordLength_mul_le a.1 (value w)
    rw [a.2] at this
    change S.wordLength (a.1 * value w) ≤ _
    simp only [List.length_cons]
    omega

lemma exists_word (n : ℕ) : ∀ g : G, S.wordLength g = n →
    ∃ w : List (Letter S), value w = g ∧ w.length = n := by
  induction n with
  | zero => exact fun g hg => ⟨[], (S.wordLength_eq_zero_iff.mp hg).symm, rfl⟩
  | succ n ih =>
    intro g hg
    obtain ⟨x, a, rfl, hx, ha⟩ := split S g (i := n) (by omega)
    obtain ⟨w, rfl, hw⟩ := ih x hx
    exact ⟨w ++ [⟨a, by omega⟩], by rw [value_append, value_single], by simp [hw]⟩

/-- `w` is a shortest word for its value. -/
def Short (w : List (Letter S)) : Prop := ∀ u : List (Letter S), value u = value w →
  w.length ≤ u.length

lemma short_iff {w : List (Letter S)} : Short w ↔ S.wordLength (value w) = w.length := by
  constructor
  · intro h
    obtain ⟨u, hu, hl⟩ := exists_word _ (value w) rfl
    exact le_antisymm (value_le w) (hl ▸ h u hu)
  · intro h u hu
    rw [← h, ← hu]
    exact value_le u

lemma short_snoc {w : List (Letter S)} {a : Letter S} :
    Short (w ++ [a]) ↔ Short w ∧ a.1 ∈ cone S (value w) := by
  rw [short_iff, short_iff, value_append, value_single]
  change _ ↔ _ ∧ S.wordLength (value w * a.1) = _
  have b := S.wordLength_mul_le (value w) a.1
  have c := value_le w
  have d := a.2
  simp only [List.length_append, List.length_singleton]
  constructor
  · intro h
    constructor <;> omega
  · rintro ⟨h, k⟩
    omega

/-- Step 1: two shortest words with the same value run side by side. -/
theorem parallel {δ : ℝ} (hyp : Hyp (WordSpace S) δ) {w u : List (Letter S)} (hw : Short w)
    (e : value u = value w) (l : u.length = w.length) (i : ℕ) (hi : i ≤ w.length) :
    (S.wordLength ((value (w.take i))⁻¹ * value (u.take i)) : ℝ) ≤ 2 * δ := by
  have cut (v : List (Letter S)) (hv : value v = value w) (lv : v.length = w.length) :
      S.wordLength (value (v.take i)) ≤ i ∧
      S.wordLength ((value (v.take i))⁻¹ * value w) ≤ w.length - i := by
    refine ⟨(value_le _).trans (List.length_take_le _ _), ?_⟩
    have : (value (v.take i))⁻¹ * value w = value (v.drop i) := by
      rw [← hv, inv_mul_eq_iff_eq_mul, ← value_append, List.take_append_drop]
    rw [this]
    exact (value_le _).trans (by simp [lv])
  obtain ⟨a, b⟩ := cut w rfl rfl
  obtain ⟨c, d⟩ := cut u e l
  have f := four S hyp (value (w.take i)) (value (u.take i)) 1 (value w)
  simp only [mul_one, inv_one, one_mul, S.wordLength_inv] at f
  rw [short_iff.mp hw] at f
  have m : max ((S.wordLength (value (w.take i)) : ℝ) +
        S.wordLength ((value (u.take i))⁻¹ * value w))
      ((S.wordLength (value (u.take i)) : ℝ) +
        S.wordLength ((value (w.take i))⁻¹ * value w)) ≤ w.length := by
    apply max_le <;> norm_cast <;> omega
  linarith

variable [LinearOrder (Letter S)]

/-- `ub` comes before `wa` iff `u` comes before `w`, or `u = w` and `b < a`. -/
lemma before_snoc {u w : List (Letter S)} (l : u.length = w.length) (a b : Letter S) :
    u ++ [b] < w ++ [a] ↔ u < w ∨ u = w ∧ b < a := by
  induction u generalizing w with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp l.symm
    simp [List.cons_lt_cons_iff]
  | cons x u ih =>
    cases w with
    | nil => simp at l
    | cons y w =>
      simp only [List.cons_append, List.cons_lt_cons_iff, List.cons.injEq,
        ih (Nat.succ_injective l)]
      tauto

/-- `w` is the word `w(g)` of its value `g`: the first one of the shortest words. -/
def First (w : List (Letter S)) : Prop :=
  Short w ∧ ∀ u : List (Letter S), Short u → value u = value w → w ≤ u

/-- `A(w)`: the positions, relative to `w`, of the smaller words that have stayed near. -/
def rivals (δ : ℝ) (w : List (Letter S)) : Set G :=
  {v | v ∈ ball S (2 * δ) ∧ ∃ u : List (Letter S), u.length = w.length ∧ u < w ∧
    (∀ i ≤ w.length, (value (w.take i))⁻¹ * value (u.take i) ∈ ball S (2 * δ)) ∧
    value u = value w * v}

/-- `A'` in terms of `A` and the letter `a`. -/
def move (δ : ℝ) (A : Set G) (a : Letter S) : Set G :=
  {x | x ∈ ball S (2 * δ) ∧ ∃ v ∈ A, ∃ b : Letter S, x = a.1⁻¹ * v * b.1} ∪
  {x | x ∈ ball S (2 * δ) ∧ ∃ b < a, x = a.1⁻¹ * b.1}

/-- Step 2: the list after one more letter. -/
lemma rivals_snoc (δ : ℝ) (hδ : 0 ≤ δ) (w : List (Letter S)) (a : Letter S) :
    rivals δ (w ++ [a]) = move δ (rivals δ w) a := by
  have take (u : List (Letter S)) (c : Letter S) {i : ℕ} (hi : i ≤ u.length) :
      (u ++ [c]).take i = u.take i := List.take_append_of_le_length hi
  have near (u : List (Letter S)) (b : Letter S) (l : u.length = w.length) (x : G)
      (hx : x ∈ ball S (2 * δ)) (e : value (u ++ [b]) = value (w ++ [a]) * x)
      (h : ∀ i ≤ w.length, (value (w.take i))⁻¹ * value (u.take i) ∈ ball S (2 * δ)) :
      ∀ i ≤ (w ++ [a]).length,
        (value ((w ++ [a]).take i))⁻¹ * value ((u ++ [b]).take i) ∈ ball S (2 * δ) := by
    intro i hi
    rcases Nat.lt_or_ge w.length i with lt | ge
    · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega), e,
        inv_mul_cancel_left]
      exact hx
    · rw [take w a ge, take u b (l ▸ ge)]
      exact h i ge
  ext x
  constructor
  · rintro ⟨hx, u', l, lt, h, e⟩
    obtain ⟨u, b, rfl⟩ : ∃ u b, u' = u ++ [b] := by
      rcases List.eq_nil_or_concat u' with rfl | ⟨u, b, rfl⟩
      · simp at l
      · exact ⟨u, b, by simp⟩
    have l : u.length = w.length := by simpa using l
    rw [value_append, value_append, value_single, value_single] at e
    rcases (before_snoc l a b).mp lt with lt | ⟨rfl, ba⟩
    · refine Or.inl ⟨hx, (value w)⁻¹ * value u, ⟨?_, u, l, lt, fun i hi => ?_, by group⟩, b, ?_⟩
      · have := h w.length (by simp)
        rwa [take w a le_rfl, take u b l.ge, List.take_length, ← l, List.take_length] at this
      · have := h i (by simp; omega)
        rwa [take w a hi, take u b (l ▸ hi)] at this
      · rw [mul_assoc, mul_assoc, e]
        group
    · refine Or.inr ⟨hx, b, ba, ?_⟩
      rw [mul_assoc] at e
      rw [mul_left_cancel e]
      group
  · rintro (⟨hx, v, ⟨_, u, l, lt, h, e⟩, b, ex⟩ | ⟨hx, b, lt, ex⟩)
    · have e' : value (u ++ [b]) = value (w ++ [a]) * x := by
        rw [value_append, value_append, value_single, value_single, e, ex]
        group
      exact ⟨hx, u ++ [b], by simp [l], (before_snoc l a b).mpr (.inl lt),
        near u b l x hx e' h, e'⟩
    · have e' : value (w ++ [b]) = value (w ++ [a]) * x := by
        rw [value_append, value_append, value_single, value_single, ex]
        group
      exact ⟨hx, w ++ [b], by simp, (before_snoc rfl a b).mpr (.inr ⟨rfl, lt⟩),
        near w b rfl x hx e' fun i _ => by
          rw [inv_mul_cancel]
          change (S.wordLength 1 : ℝ) ≤ _
          rw [S.wordLength_one]
          push_cast
          linarith, e'⟩

variable (S) in
/-- The pairs of a cone type and a subset of `B`. -/
abbrev Pair (δ : ℝ) : Type := Set.range (cone S) × 𝒫 (ball S (2 * δ))

open Classical in
/-- The automaton; the state `none` is `†`. -/
noncomputable def machine (δ : ℝ) : DFA (Letter S) (Option (Pair S δ)) where
  start := some (⟨cone S 1, 1, rfl⟩, ⟨∅, Set.empty_subset _⟩)
  step q a := q.bind fun p =>
    if h : a.1 ∈ p.1.1 then
      some (⟨{k | S.wordLength (a.1 * k) = 1 + S.wordLength k ∧ a.1 * k ∈ p.1.1}, by
          obtain ⟨⟨_, g, rfl⟩, _⟩ := p
          exact ⟨g * a.1, step S h a.2⟩⟩,
        ⟨move δ p.2.1 a, by rintro x (hx | hx) <;> exact hx.1⟩)
    else none
  accept := {q | ∃ p, q = some p ∧ (1 : G) ∉ p.2.1}

/-- Step 2: the state after a word. -/
lemma state (δ : ℝ) (hδ : 0 ≤ δ) (w : List (Letter S)) :
    (Short w → ∃ p, (machine δ).eval w = some p ∧ p.1.1 = cone S (value w) ∧
      p.2.1 = rivals δ w) ∧ (¬ Short w → (machine δ).eval w = none) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => ⟨_, rfl, rfl, ?_⟩, fun h => (h fun u _ => by simp).elim⟩
    symm
    apply Set.eq_empty_of_forall_notMem
    rintro v ⟨_, u, l, lt, _⟩
    obtain rfl := List.length_eq_zero_iff.mp l
    exact lt_irrefl _ lt
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, short_snoc]
    by_cases hw : Short w
    · obtain ⟨p, e, c, r⟩ := ih.1 hw
      rw [e]
      constructor
      · rintro ⟨_, ha⟩
        have h : a.1 ∈ p.1.1 := c ▸ ha
        refine ⟨_, dite_eq_left h, ?_, ?_⟩
        · rw [value_append, value_single, step S ha a.2, ← c]
        · rw [rivals_snoc δ hδ, ← r]
      · intro h
        exact dite_eq_right fun ha => h ⟨hw, c ▸ ha⟩
    · rw [ih.2 hw]
      exact ⟨fun h => (hw h.1).elim, fun _ => rfl⟩

/-- Step 2: the automaton accepts exactly the words `w(g)`. -/
theorem accepts {δ : ℝ} (hyp : Hyp (WordSpace S) δ) (w : List (Letter S)) :
    w ∈ (machine δ).accepts ↔ First w := by
  rw [DFA.mem_accepts]
  obtain ⟨yes, no⟩ := state δ hyp.1 w
  constructor
  · rintro ⟨p, e, one⟩
    have hw : Short w := by
      by_contra h
      simp [no h] at e
    obtain ⟨q, e', _, r⟩ := yes hw
    obtain rfl : p = q := Option.some_injective _ (e.symm.trans e')
    refine ⟨hw, fun u hu eu => not_lt.mp fun lt => one ?_⟩
    have l : u.length = w.length := le_antisymm (hu w eu.symm) (hw u eu)
    rw [r]
    refine ⟨?_, u, l, lt, fun i hi => parallel hyp hw eu l i hi, by rw [eu, mul_one]⟩
    change (S.wordLength 1 : ℝ) ≤ _
    rw [S.wordLength_one]
    push_cast
    linarith [hyp.1]
  · rintro ⟨hw, first⟩
    obtain ⟨p, e, _, r⟩ := yes hw
    refine ⟨p, e, ?_⟩
    rw [r]
    rintro ⟨_, u, l, lt, _, eu⟩
    rw [mul_one] at eu
    exact not_le.mpr lt (first u (fun v hv => l ▸ hw v (hv.trans eu)) eu)

/-- Step 2: the language is regular. -/
theorem regular [Finite I] {δ : ℝ} (hyp : Hyp (WordSpace S) δ) :
    Language.IsRegular ({w | First w} : Language (Letter S)) := by
  have a : Finite (Set.range (cone S)) := (finitely_many S hyp).1
  have b : Finite (𝒫 (ball S (2 * δ))) := (ball_finite S _).powerset
  exact ⟨Option (Pair S δ), Fintype.ofFinite _, machine δ, Set.ext (accepts hyp)⟩

/-- Each element has exactly one first shortest word, and its length is `|g|`. -/
theorem unique [Finite I] (g : G) : ∃! w : List (Letter S), First w ∧ value w = g := by
  have : Finite (Letter S) := letters_finite S
  obtain ⟨v, hv, lv⟩ := exists_word (S := S) _ g rfl
  have fin : {w : List (Letter S) | Short w ∧ value w = g}.Finite := by
    refine (List.finite_length_le (Letter S) (S.wordLength g)).subset ?_
    rintro w ⟨hw, e⟩
    exact (short_iff.mp hw).symm.trans (congrArg _ e) |>.le
  obtain ⟨w, ⟨hw, e⟩, least⟩ := Set.exists_min_image _ id fin
    ⟨v, short_iff.mpr (by rw [hv, lv]), hv⟩
  refine ⟨w, ⟨⟨hw, fun u hu eu => least u ⟨hu, eu.trans e⟩⟩, e⟩, ?_⟩
  rintro u ⟨⟨hu, fu⟩, eu⟩
  exact le_antisymm (fu w hw (e.trans eu.symm)) (least u ⟨hu, eu⟩)

variable (S) in
/-- `s(n)`, the number of the elements of length `n`. -/
noncomputable def sphere (n : ℕ) : ℕ := {g : G | S.wordLength g = n}.ncard

/-- Step 3: `s(n)` is the number of the words of length `n` in the language. -/
lemma counts [Finite I] [Fintype (Letter S)] (n : ℕ) :
    Automata.Counting.count ({w | First w} : Language (Letter S)) n = sphere S n := by
  classical
  have im : {g : G | S.wordLength g = n} =
      (fun w : Fin n → Letter S => value (List.ofFn w)) '' {w | First (List.ofFn w)} := by
    ext g
    constructor
    · rintro rfl
      obtain ⟨w, ⟨fw, rfl⟩, _⟩ := unique (S := S) g
      rw [short_iff.mp fw.1]
      exact ⟨w.get, by simpa using fw, by simp⟩
    · rintro ⟨w, hw, rfl⟩
      simpa using short_iff.mp hw.1
  have inj : Set.InjOn (fun w : Fin n → Letter S => value (List.ofFn w))
      {w | First (List.ofFn w)} := fun u hu w hw e =>
    List.ofFn_injective ((unique (S := S) _).unique ⟨hu, e⟩ ⟨hw, rfl⟩)
  rw [sphere, im, inj.ncard_image, Set.ncard_eq_toFinset_card']
  unfold Automata.Counting.count
  rw [Finset.sum_boole]
  congr 2
  ext w
  simp
  rfl

omit [LinearOrder (Letter S)] in
/-- grp.hyperbolic.rational-growth.proof -/
theorem rationalGrowth [Finite I] {δ : ℝ} (hyp : Hyp (WordSpace S) δ) :
    (∀ _ : LinearOrder (Letter S),
      (∀ g : G, ∃! w : List (Letter S), First w ∧ value w = g) ∧
      Language.IsRegular ({w | First w} : Language (Letter S))) ∧
    ∃ P Q : Polynomial ℤ, Q.eval 0 = 1 ∧
      (Q : PowerSeries ℤ) * PowerSeries.mk (fun n => (sphere S n : ℤ)) = P := by
  refine ⟨fun _ => ⟨unique, regular hyp⟩, ?_⟩
  classical
  have : Finite (Letter S) := letters_finite S
  let _ : Fintype (Letter S) := Fintype.ofFinite _
  let _ : LinearOrder (Letter S) := linearOrderOfSTO WellOrderingRel
  obtain ⟨⟨P, Q, one, e⟩, _⟩ := Automata.Counting.counting (regular hyp)
  refine ⟨P, Q, one, ?_⟩
  rw [← show Automata.Counting.count ({w | First w} : Language (Letter S)) =
    fun n => (sphere S n : ℤ) from funext counts]
  exact e

end Arche.Lessons.HyperbolicGroups.RationalGrowth


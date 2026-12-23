import Arche.Lessons.Complexity.MachineGuess

/-!
# Local rules on words

A system of local rules rewrites a word; whether a word may be replaced by another one is checked
by looking at pairs of neighbouring places only. A machine with one work tape carries this out:
it guesses the new word from left to right and checks the rule.
-/

namespace Arche.Lessons.Complexity.Machine

set_option linter.unusedSimpArgs false

open Relation

/-- `D` is the set of the letters, `G` the set of the global states, `Θ` the set of the rules with
their old and new global state. `T θ a b` says that the rule `θ` allows the neighbours `a` and `b`,
where `a` and `b` are pairs of an old and a new letter, or `none` outside of the word. -/
structure Tiles where
  D : Type
  Θ : Type
  G : Type
  finD : Finite D
  finΘ : Finite Θ
  finG : Finite G
  src : Θ → G
  tgt : Θ → G
  start : G
  acc : Set G
  T : Θ → Option (D × D) → Option (D × D) → Prop
  inp : Option Sign → D

namespace Tiles
variable (W : Tiles)

/-- The old and the new letter at the place `z`, if `lo ≤ z < lo + m`. -/
def pair {D : Type} (lo : ℤ) (m : ℕ) (c c' : ℤ → D) (z : ℤ) : Option (D × D) :=
  if lo ≤ z ∧ z < lo + m then some (c z, c' z) else none

/-- One step on the words in the places `lo, …, lo + m - 1`. -/
def Step (lo : ℤ) (m : ℕ) (s s' : W.G × (ℤ → W.D)) : Prop :=
  ∃ θ, W.src θ = s.1 ∧ W.tgt θ = s'.1 ∧
    ∀ z, lo ≤ z → z ≤ lo + m → W.T θ (pair lo m s.2 s'.2 (z - 1)) (pair lo m s.2 s'.2 z)

/-- The input with its end marks in the places `0, …, |x| + 1`; all other places are empty. -/
def word (x : List Bool) (z : ℤ) : W.D :=
  W.inp (if 0 ≤ z ∧ z ≤ x.length + 1 then some (sign x z.toNat) else none)

/-- The system accepts with `u` empty places on the left and `v` on the right. -/
def Accepts (x : List Bool) (u v : ℕ) : Prop :=
  ∃ s, ReflTransGen (W.Step (-u) (u + (x.length + 2) + v)) (W.start, W.word x) s ∧ s.1 ∈ W.acc

end Tiles

/-! ### Machines with one tape -/

section one
variable {Γ Q : Type} {x : List Bool}

/-- A table for one work tape. -/
abbrev Table1 (Γ Q : Type) := Q → Sign → Γ → Q → Dir → Γ → Dir → Prop

def Table1.table (t : Table1 Γ Q) : Table Unit Γ Q Q :=
  fun q a g q' d g' μ => t q a (g ()) q' d (g' ()) (μ ())

def mk1 (q : Q) (p : ℕ) (T : ℤ → Γ) (h : ℤ) : Cfg Unit Γ Q := ⟨q, p, fun _ => T, fun _ => h⟩

lemma step_iff {t : Table1 Γ Q} {q p T h} {c : Cfg Unit Γ Q} :
    t.table.Step x (mk1 q p T h) c ↔ ∃ q' d a μ, t q (sign x p) (T h) q' d a μ ∧
      c = mk1 q' (shift x p d) (Function.update T h a) (h + μ.int) := by
  constructor
  · rintro ⟨d, g, μ, k, e₁, e₂, e₃⟩
    exact ⟨c.q, d, g (), μ (), k, Cfg.ext rfl e₁ e₂ e₃⟩
  · rintro ⟨q', d, a, μ, k, rfl⟩
    exact ⟨d, fun _ => a, fun _ => μ, k, rfl, rfl, rfl⟩

end one

namespace Tiles
variable (W : Tiles)

inductive State
  | init
  | pad
  | copy
  | fill
  | ret (g : W.G)
  | sweep (θ : W.Θ) (p : Option (W.D × W.D))
  | fin

instance : Finite W.State := by
  have := W.finD; have := W.finΘ; have := W.finG
  let f : W.State → W.G ⊕ (W.Θ × Option (W.D × W.D)) ⊕ Fin 5 := fun
    | .init => .inr (.inr 0)
    | .pad => .inr (.inr 1)
    | .copy => .inr (.inr 2)
    | .fill => .inr (.inr 3)
    | .ret g => .inl g
    | .sweep θ p => .inr (.inl (θ, p))
    | .fin => .inr (.inr 4)
  refine Finite.of_injective f ?_
  rintro (_ | _ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _ | _) h <;> simp_all [f]

/-- The symbols: a blank, the two end marks, and the letters. -/
abbrev Cell := Option (Bool ⊕ W.D)

/-- First the word is written between two end marks, with some empty places on both sides. Then
the machine goes to the left mark, chooses a rule, and goes to the right with it. -/
inductive Tr : Table1 W.Cell W.State
  | init a g : Tr .init a g .pad .S (some (.inl true)) .R
  | pad a g : Tr .pad a g .pad .S (some (.inr (W.inp none))) .R
  | begin a g : Tr .pad a g .copy .S g .S
  | copy a g (h : a ≠ .right) : Tr .copy a g .copy .R (some (.inr (W.inp (some a)))) .R
  | last g : Tr .copy .right g .fill .S (some (.inr (W.inp (some .right)))) .R
  | fill a g : Tr .fill a g .fill .S (some (.inr (W.inp none))) .R
  | close a g : Tr .fill a g (.ret W.start) .S (some (.inl false)) .L
  | ret a g d : Tr (.ret g) a (some (.inr d)) (.ret g) .S (some (.inr d)) .L
  | choose a θ : Tr (.ret (W.src θ)) a (some (.inl true)) (.sweep θ none) .S (some (.inl true)) .R
  | accept a g s (h : g ∈ W.acc) : Tr (.ret g) a s .fin .S s .S
  | sweep a θ p d d' (h : W.T θ p (some (d, d'))) :
      Tr (.sweep θ p) a (some (.inr d)) (.sweep θ (some (d, d'))) .S (some (.inr d')) .R
  | done a θ p (h : W.T θ p none) :
      Tr (.sweep θ p) a (some (.inl false)) (.ret (W.tgt θ)) .S (some (.inl false)) .L

/-- The machine with one work tape. -/
def machine : TM :=
  have := W.finD
  guess (none : W.Cell) .init .fin (Tr W).table

instance : Unique W.machine.ι := inferInstanceAs (Unique Unit)

/-- The left mark in the cell `0` and then the letters at the places `lo, …, lo + m - 1`. -/
def part (lo : ℤ) (m : ℕ) (c : ℤ → W.D) (h : ℤ) : W.Cell :=
  if h = 0 then some (.inl true) else if 0 < h ∧ h ≤ m then some (.inr (c (h - 1 + lo))) else none

/-- The same with the right mark. -/
def lay (lo : ℤ) (m : ℕ) (c : ℤ → W.D) : ℤ → W.Cell :=
  Function.update (W.part lo m c) (m + 1) (some (.inl false))

variable {W}

lemma part_snoc (lo : ℤ) (m : ℕ) (c : ℤ → W.D) :
    Function.update (W.part lo m c) (m + 1) (some (.inr (c (m + lo)))) = W.part lo (m + 1) c := by
  funext h
  rw [Function.update_apply]
  unfold part
  by_cases e : h = m + 1
  · subst e
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by push_cast; omega)]
    congr 3; ring
  · rw [ite_eq_right e]
    by_cases h₀ : h = 0
    · rw [ite_eq_left h₀, ite_eq_left h₀]
    · rw [ite_eq_right h₀, ite_eq_right h₀]
      by_cases h₁ : 0 < h ∧ h ≤ m
      · rw [ite_eq_left h₁, ite_eq_left (by push_cast; omega)]
      · rw [ite_eq_right h₁, ite_eq_right (by push_cast; omega)]

lemma part_shift (u m : ℕ) (x : List Bool) (hm : m ≤ u) :
    W.part (-u) m (W.word x) = W.part (-(u + 1 : ℕ)) m (W.word x) := by
  funext h
  unfold part
  by_cases h₁ : 0 < h ∧ h ≤ m
  · rw [ite_eq_right (show ¬ h = 0 by omega), ite_eq_right (show ¬ h = 0 by omega), ite_eq_left h₁,
      ite_eq_left h₁, word, word,
      ite_eq_right (by omega), ite_eq_right (by push_cast; omega)]
  · rw [ite_eq_right h₁, ite_eq_right h₁]

lemma lay_zero (lo : ℤ) (m : ℕ) (c : ℤ → W.D) : W.lay lo m c 0 = some (.inl true) := by
  rw [lay, Function.update_of_ne (by omega), part, ite_eq_left rfl]

lemma lay_end (lo : ℤ) (m : ℕ) (c : ℤ → W.D) : W.lay lo m c (m + 1) = some (.inl false) := by
  simp [lay]

lemma lay_letter (lo : ℤ) (m : ℕ) (c : ℤ → W.D) (i : ℕ) (hi : i < m) :
    W.lay lo m c (i + 1) = some (.inr (c (lo + i))) := by
  rw [lay, Function.update_of_ne (by omega), part, ite_eq_right (by omega),
    ite_eq_left (by omega)]
  congr 3; ring

lemma lay_update (lo : ℤ) (m : ℕ) (c : ℤ → W.D) (i : ℕ) (hi : i < m) (d : W.D) :
    Function.update (W.lay lo m c) (i + 1) (some (.inr d)) =
      W.lay lo m (Function.update c (lo + i) d) := by
  funext h
  rw [Function.update_apply]
  by_cases e : h = i + 1
  · subst e; rw [ite_eq_left rfl, lay_letter _ _ _ _ hi]; simp
  · rw [ite_eq_right e]
    unfold lay
    simp only [Function.update_apply]
    by_cases e' : h = m + 1
    · rw [ite_eq_left e', ite_eq_left e']
    · rw [ite_eq_right e', ite_eq_right e']
      unfold part
      by_cases h₀ : h = 0
      · rw [ite_eq_left h₀, ite_eq_left h₀]
      · rw [ite_eq_right h₀, ite_eq_right h₀]
        by_cases h₁ : 0 < h ∧ h ≤ m
        · rw [ite_eq_left h₁, ite_eq_left h₁, Function.update_of_ne (by omega)]
        · rw [ite_eq_right h₁, ite_eq_right h₁]

variable {x : List Bool}

/-- The word that is partly new: `c'` before the place `z₀` and `c` from there on. -/
def mix {D : Type} (z₀ : ℤ) (c c' : ℤ → D) (z : ℤ) : D := if z < z₀ then c' z else c z

/-- What is true in each configuration. -/
def Inv (W : Tiles) (x : List Bool) (c : Cfg Unit W.Cell W.State) : Prop :=
  match c.q with
  | .init => c = mk1 .init 0 (fun _ => none) 0
  | .pad => ∃ u : ℕ, c = mk1 .pad 0 (W.part (-u) u (W.word x)) (u + 1)
  | .copy => ∃ u p : ℕ, p ≤ x.length + 1 ∧
      c = mk1 .copy p (W.part (-u) (u + p) (W.word x)) ((u + p : ℕ) + 1)
  | .fill => ∃ u v p : ℕ,
      c = mk1 .fill p (W.part (-u) (u + (x.length + 2) + v) (W.word x))
        ((u + (x.length + 2) + v : ℕ) + 1)
  | .ret g => ∃ u v p : ℕ, ∃ w, ∃ h : ℤ, h ≤ (u + (x.length + 2) + v : ℕ) ∧
      ReflTransGen (W.Step (-u) (u + (x.length + 2) + v)) (W.start, W.word x) (g, w) ∧
      c = mk1 (.ret g) p (W.lay (-u) (u + (x.length + 2) + v) w) h
  | .sweep θ p => ∃ u v r i : ℕ, ∃ w w', i ≤ u + (x.length + 2) + v ∧
      ReflTransGen (W.Step (-u) (u + (x.length + 2) + v)) (W.start, W.word x) (W.src θ, w) ∧
      (∀ z, -(u : ℤ) ≤ z → z < -(u : ℤ) + i → W.T θ (pair (-u) (u + (x.length + 2) + v) w w' (z - 1))
        (pair (-u) (u + (x.length + 2) + v) w w' z)) ∧
      p = pair (-u) (u + (x.length + 2) + v) w w' (-u + i - 1) ∧
      c = mk1 (.sweep θ p) r (W.lay (-u) (u + (x.length + 2) + v) (mix (-u + i) w w')) (i + 1)
  | .fin => ∃ u v, W.Accepts x u v

lemma word_none (x : List Bool) {z : ℤ} (h : z < 0 ∨ x.length + 1 < z) :
    W.word x z = W.inp none := by
  rw [word, ite_eq_right (by omega)]

lemma word_sign (x : List Bool) {p : ℕ} (h : p ≤ x.length + 1) :
    W.word x p = W.inp (some (sign x p)) := by
  rw [word, ite_eq_left (by omega)]; simp

lemma sign_right_iff {p : ℕ} (h : p ≤ x.length + 1) : sign x p = .right ↔ p = x.length + 1 := by
  cases p with
  | zero => simp [sign]
  | succ p =>
    by_cases l : p < x.length
    · simp [sign, l]; omega
    · obtain rfl : p = x.length := by omega
      simp [sign]

lemma pair_mem {D : Type} {lo : ℤ} {m : ℕ} (c c' : ℤ → D) {i : ℕ} (hi : i < m) :
    pair lo m c c' (lo + i) = some (c (lo + i), c' (lo + i)) := ite_eq_left (by omega)

lemma pair_out {D : Type} {lo : ℤ} {m : ℕ} (c c' : ℤ → D) {z : ℤ} (h : z < lo ∨ lo + m ≤ z) :
    pair lo m c c' z = none := ite_eq_right (by omega)

/-- Letters at other places do not matter. -/
lemma pair_congr {D : Type} {lo : ℤ} {m : ℕ} {c c' c'' : ℤ → D} {z : ℤ} (h : c' z = c'' z) :
    pair lo m c c' z = pair lo m c c'' z := by unfold pair; rw [h]

lemma lay_congr {lo : ℤ} {m : ℕ} {c c' : ℤ → W.D} (h : ∀ i : ℕ, i < m → c (lo + i) = c' (lo + i)) :
    W.lay lo m c = W.lay lo m c' := by
  unfold lay
  congr 1
  funext z
  unfold part
  by_cases h₁ : 0 < z ∧ z ≤ m
  · rw [ite_eq_left h₁, ite_eq_left h₁]
    have := h (z - 1).toNat (by omega)
    rw [show lo + ((z - 1).toNat : ℤ) = z - 1 + lo by omega] at this
    rw [this]
  · rw [ite_eq_right h₁, ite_eq_right h₁]

/-- The new letter at the place `lo + i`. -/
lemma lay_mix (lo : ℤ) (m : ℕ) (w w' : ℤ → W.D) (i : ℕ) (hi : i < m) :
    Function.update (W.lay lo m (mix (lo + i) w w')) (i + 1) (some (.inr (w' (lo + i)))) =
      W.lay lo m (mix (lo + (i + 1 : ℕ)) w w') := by
  rw [lay_update _ _ _ _ hi]
  congr 1
  funext z
  rw [Function.update_apply]
  unfold mix
  by_cases e : z = lo + i
  · subst e; rw [ite_eq_left rfl, ite_eq_left (by push_cast; omega)]
  · rw [ite_eq_right e]
    by_cases l : z < lo + i
    · rw [ite_eq_left l, ite_eq_left (by push_cast; omega)]
    · rw [ite_eq_right l, ite_eq_right (by push_cast; omega)]

lemma inv_step {c c' : Cfg Unit W.Cell W.State} (h : Inv W x c) (s : (Tr W).table.Step x c c') :
    Inv W x c' := by
  obtain ⟨q, p, T, H⟩ := c
  cases q with
  | init =>
    rw [show (⟨.init, p, T, H⟩ : Cfg Unit W.Cell W.State) = _ from h] at s
    obtain ⟨q', d, a, μ, t, rfl⟩ := step_iff.mp s
    cases t
    refine ⟨0, ?_⟩
    simp only [shift, Dir.int, Nat.cast_zero, neg_zero]
    congr 1
    funext z
    rw [Function.update_apply]
    unfold part
    by_cases h : z = 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by push_cast; omega)]
  | pad =>
    obtain ⟨u, h⟩ := h
    rw [h] at s
    obtain ⟨q', d, a, μ, t, rfl⟩ := step_iff.mp s
    cases t with
    | pad =>
      refine ⟨u + 1, ?_⟩
      rw [part_shift u u x le_rfl, ← part_snoc, word_none x (.inl (by push_cast; omega))]
      simp only [shift, Dir.int]; push_cast; rfl
    | begin => exact ⟨u, 0, by omega, by simp [shift, Dir.int]⟩
  | copy =>
    obtain ⟨u, p, hp, h⟩ := h
    rw [h] at s
    have new : Function.update (W.part (-u) (u + p) (W.word x)) ((u + p : ℕ) + 1)
        (some (.inr (W.inp (some (sign x p))))) = W.part (-u) (u + p + 1) (W.word x) := by
      rw [← part_snoc, show ((u + p : ℕ) : ℤ) + -(u : ℤ) = p by push_cast; ring, word_sign x hp]
    obtain ⟨q', d, a, μ, t, rfl⟩ := step_iff.mp s
    generalize ha : sign x p = a at t new
    cases t with
    | copy _ _ no =>
      have : p ≠ x.length + 1 := fun e => no (ha ▸ (sign_right_iff hp).mpr e)
      refine ⟨u, p + 1, by omega, ?_⟩
      rw [new]
      simp only [shift, Dir.int]
      rw [min_eq_left (by omega)]; push_cast; rfl
    | last =>
      have e := (sign_right_iff hp).mp ha
      refine ⟨u, 0, p, ?_⟩
      rw [new]
      subst e
      simp only [shift, Dir.int]; push_cast; rfl
  | fill =>
    obtain ⟨u, v, p, h⟩ := h
    rw [h] at s
    obtain ⟨q', d, a, μ, t, rfl⟩ := step_iff.mp s
    cases t with
    | fill =>
      refine ⟨u, v + 1, p, ?_⟩
      rw [show u + (x.length + 2) + (v + 1) = u + (x.length + 2) + v + 1 from rfl, ← part_snoc,
        word_none x (.inr (by push_cast; omega))]
      simp only [shift, Dir.int]; push_cast; rfl
    | close =>
      refine ⟨u, v, p, W.word x, _, ?_, .refl, rfl⟩
      simp only [Dir.int]; omega
  | ret g =>
    obtain ⟨u, v, p, w, z, hz, r, h⟩ := h
    rw [h] at s
    obtain ⟨q', d, a, μ, t, rfl⟩ := step_iff.mp s
    generalize hs : W.lay (-u) (u + (x.length + 2) + v) w z = b at t
    cases t with
    | ret _ _ d =>
      refine ⟨u, v, p, w, z + Dir.L.int, ?_, r, ?_⟩
      · simp only [Dir.int]; omega
      · rw [← hs, Function.update_eq_self]; rfl
    | choose _ θ =>
      have : z = 0 := by
        by_contra ne
        rw [lay, Function.update_of_ne (by omega), part, ite_eq_right ne] at hs
        split at hs <;> simp at hs
      subst this
      refine ⟨u, v, p, 0, w, w, by omega, r, fun z h₁ h₂ => by push_cast at h₂; omega, ?_, ?_⟩
      · rw [pair_out _ _ (.inl (by push_cast; omega))]
      · rw [← hs, Function.update_eq_self]
        have : mix (-(u : ℤ) + (0 : ℕ)) w w = w := by funext z; unfold mix; split <;> rfl
        rw [this]; rfl
    | accept _ _ _ k => exact ⟨u, v, _, r, k⟩
  | sweep θ q =>
    obtain ⟨u, v, p, i, w, w', hi, r, ok, hq, h⟩ := h
    rw [h] at s
    generalize hm : u + (x.length + 2) + v = m at *
    obtain ⟨q', d, a, μ, t, rfl⟩ := step_iff.mp s
    generalize hs : W.lay (-u) m (mix (-u + i) w w') (i + 1) = b at t
    cases t with
    | sweep _ _ _ d d' k =>
      have hi' : i < m := by
        by_contra! l
        obtain rfl : i = m := by omega
        rw [lay_end] at hs; simp at hs
      rw [lay_letter _ _ _ _ hi'] at hs
      have hd : w (-u + i) = d := by simpa [mix] using hs
      let w₂ := Function.update w' (-u + i) d'
      have same : ∀ z ≠ -(u : ℤ) + i, w' z = w₂ z := fun z hz =>
        (Function.update_of_ne hz _ _).symm
      have old : ∀ z < -(u : ℤ) + i, pair (-u) m w w' z = pair (-u) m w w₂ z := fun z hz =>
        pair_congr (same z (by omega))
      have here : pair (-u) m w w₂ (-u + i) = some (d, d') := by
        rw [pair_mem _ _ hi', hd]; simp [w₂]
      refine ⟨u, v, p, i + 1, w, w₂, ?_⟩
      rw [hm]
      refine ⟨by omega, r, fun z h₁ h₂ => ?_, ?_, ?_⟩
      · by_cases e : z = -(u : ℤ) + i
        · subst e
          rw [here, ← old _ (by omega), ← hq]
          exact k
        · rw [← old z (by push_cast at h₂; omega), ← old _ (by push_cast at h₂; omega)]
          exact ok z h₁ (by push_cast at h₂; omega)
      · rw [← here]; congr 1; push_cast; ring
      · have : W.lay (-u) m (mix (-u + i) w w') = W.lay (-u) m (mix (-u + i) w w₂) := by
          congr 1; funext z; unfold mix
          by_cases l : z < -(u : ℤ) + i
          · rw [ite_eq_left l, ite_eq_left l, same z (by omega)]
          · rw [ite_eq_right l, ite_eq_right l]
        have e : d' = w₂ (-u + i) := by simp [w₂]
        rw [this, e, lay_mix _ _ _ _ _ hi']
        simp only [shift, Dir.int]; push_cast; rfl
    | done _ _ _ k =>
      have hi' : i = m := by
        by_contra l
        rw [lay_letter _ _ _ _ (by omega)] at hs; simp at hs
      subst hi'
      have all : W.lay (-u) i (mix (-u + i) w w') = W.lay (-u) i w' :=
        lay_congr fun j hj => by unfold mix; rw [ite_eq_left (by omega)]
      refine ⟨u, v, p, w', i, ?_⟩
      rw [hm]
      refine ⟨le_rfl, r.tail ⟨θ, rfl, rfl, fun z h₁ h₂ => ?_⟩, ?_⟩
      · by_cases e : z = -(u : ℤ) + i
        · subst e
          rw [pair_out (z := -(u : ℤ) + i) _ _ (.inr le_rfl), ← hq]
          exact k
        · exact ok z h₁ (by omega)
      · rw [← hs, Function.update_eq_self, all]
        simp only [shift, Dir.int]; congr 1; ring
  | fin =>
    obtain ⟨d, g, μ, t, -⟩ := s
    generalize ha : sign x (Cfg.mk State.fin p T H).p = a at t
    cases t

/-- If the machine accepts, then the system accepts for some numbers of empty places. -/
theorem machine_sound (h : W.machine.Accepts x) : ∃ u v, W.Accepts x u v := by
  have := W.finD
  obtain ⟨⟨q, p, T, H⟩, hc, rfl⟩ := guess_inv (I := Inv W x) (fun _ _ h _ s => inv_step h s)
    (c := mk1 .init 0 (fun _ => none) 0) rfl h
  exact hc

/-! ### Completeness -/

/-- A way of the machine on which the head stays in the cells `0, …, B - 1`. -/
def Go (W : Tiles) (x : List Bool) (B : ℕ) : Cfg Unit W.Cell W.State → Cfg Unit W.Cell W.State → Prop :=
  ReflTransGen fun c c' => c.q ≠ .fin ∧ (Tr W).table.Step x c c' ∧ 0 ≤ c'.head () ∧ c'.head () < B

variable {B : ℕ}

lemma go_one {q p T h q' d a μ p' T' h'} (t : Tr W q (sign x p) (T h) q' d a μ) (hq : q ≠ .fin)
    (h₁ : p' = shift x p d) (h₂ : T' = Function.update T h a) (h₃ : h' = h + μ.int)
    (h₄ : 0 ≤ h') (h₅ : h' < B) : Go W x B (mk1 q p T h) (mk1 q' p' T' h') := by
  subst h₁ h₂ h₃
  exact .single ⟨hq, step_iff.mpr ⟨_, _, _, _, t, rfl⟩, h₄, h₅⟩

variable {u v : ℕ}

lemma go_word (hB : u + (x.length + 2) + v + 2 ≤ B) :
    ∃ p, Go W x B (mk1 .init 0 (fun _ => none) 0) (mk1 (.ret W.start) p
      (W.lay (-u) (u + (x.length + 2) + v) (W.word x)) (u + (x.length + 2) + v : ℕ)) := by
  have a₀ : Go W x B (mk1 .init 0 (fun _ => none) 0) (mk1 .pad 0 (W.part 0 0 (W.word x)) 1) := by
    refine go_one (.init _ _) (by simp) rfl ?_ rfl (by omega) (by omega)
    funext z
    rw [Function.update_apply]
    unfold part
    by_cases h : z = 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by push_cast; omega)]
  have a₁ : ∀ k ≤ u, Go W x B (mk1 .init 0 (fun _ => none) 0)
      (mk1 .pad 0 (W.part (-k) k (W.word x)) (k + 1)) := by
    intro k
    induction k with
    | zero => intro _; simpa using a₀
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (go_one (.pad _ _) (by simp) rfl ?_
        (by simp only [Dir.int]; push_cast; ring) (by omega) (by omega))
      rw [part_shift k k x le_rfl, ← part_snoc, word_none x (.inl (by push_cast; omega))]
  have a₂ : ∀ p ≤ x.length + 1, Go W x B (mk1 .init 0 (fun _ => none) 0)
      (mk1 .copy p (W.part (-u) (u + p) (W.word x)) ((u + p : ℕ) + 1)) := by
    intro p
    induction p with
    | zero =>
      intro _
      exact (a₁ u le_rfl).trans (go_one (.begin _ _) (by simp) rfl (by simp) (by simp [Dir.int])
        (by omega) (by omega))
    | succ p ih =>
      intro hp
      refine (ih (by omega)).trans (go_one (.copy _ _ fun e => ?_) (by simp) ?_ ?_
        (by simp only [Dir.int]; push_cast; ring) (by omega) (by push_cast; omega))
      · have := (sign_right_iff (by omega)).mp e; omega
      · simp only [shift]; omega
      · rw [← word_sign x (by omega), ← add_assoc, ← part_snoc]
        congr 4; push_cast; ring
  have a₃ : ∀ k ≤ v, Go W x B (mk1 .init 0 (fun _ => none) 0)
      (mk1 .fill (x.length + 1) (W.part (-u) (u + (x.length + 2) + k) (W.word x))
        ((u + (x.length + 2) + k : ℕ) + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : sign x (x.length + 1) = .right := (sign_right_iff le_rfl).mpr rfl
      refine (a₂ _ le_rfl).trans (go_one (d := .S) (μ := .R)
        (a := some (.inr (W.inp (some .right)))) ?_ (by simp) rfl ?_
        (by simp only [Dir.int]; push_cast; ring) (by omega) (by push_cast; omega))
      · rw [e]; exact .last _
      · rw [← e, ← word_sign x le_rfl]
        change W.part (-u) (u + (x.length + 1) + 1) (W.word x) = _
        rw [← part_snoc]
        congr 4; push_cast; ring
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (go_one (.fill _ _) (by simp) rfl ?_
        (by simp only [Dir.int]; push_cast; ring) (by omega) (by push_cast; omega))
      change W.part (-u) (u + (x.length + 2) + k + 1) (W.word x) = _
      rw [← part_snoc, word_none x (.inr (by push_cast; omega))]
  exact ⟨_, (a₃ v le_rfl).trans (go_one (.close _ _) (by simp) rfl rfl
    (by simp only [Dir.int]; ring) (by omega) (by omega))⟩

lemma go_back {g : W.G} {p : ℕ} {lo : ℤ} {m : ℕ} (hB : m + 2 ≤ B) (w : ℤ → W.D) (i : ℕ)
    (hi : i ≤ m) : Go W x B (mk1 (.ret g) p (W.lay lo m w) i) (mk1 (.ret g) p (W.lay lo m w) 0) := by
  induction i with
  | zero => exact .refl
  | succ i ih =>
    have e : W.lay lo m w ((i + 1 : ℕ) : ℤ) = some (.inr (w (lo + i))) := by
      push_cast; exact lay_letter _ _ _ _ (by omega)
    refine ReflTransGen.trans (go_one (q' := .ret g) (h' := i) (d := .S) (μ := .L)
      (a := some (.inr (w (lo + i)))) ?_ (by simp) rfl ?_ (by simp [Dir.int]) (by omega)
      (by omega)) (ih (by omega))
    · rw [e]; exact .ret _ _ _
    · rw [← e, Function.update_eq_self]

lemma go_step {p : ℕ} {lo : ℤ} {m : ℕ} (hB : m + 2 ≤ B) {s s' : W.G × (ℤ → W.D)}
    (h : W.Step lo m s s') : Go W x B (mk1 (.ret s.1) p (W.lay lo m s.2) 0)
      (mk1 (.ret s'.1) p (W.lay lo m s'.2) m) := by
  obtain ⟨g, w⟩ := s
  obtain ⟨g', w'⟩ := s'
  obtain ⟨θ, rfl, rfl, ok⟩ := h
  simp only at ok ⊢
  have a₀ : Go W x B (mk1 (.ret (W.src θ)) p (W.lay lo m w) 0) (mk1 (.sweep θ
      (pair lo m w w' (lo + (0 : ℕ) - 1))) p (W.lay lo m (mix (lo + (0 : ℕ)) w w'))
      ((0 : ℕ) + 1)) := by
    rw [pair_out _ _ (.inl (by push_cast; omega))]
    refine go_one (d := .S) (μ := .R) (a := some (.inl true)) ?_ (by simp) rfl ?_
      (by simp [Dir.int]) (by omega) (by omega)
    · rw [lay_zero]; exact .choose _ _
    · rw [← lay_zero lo m w, Function.update_eq_self]
      refine lay_congr fun i _ => ?_
      unfold mix; rw [ite_eq_right (by omega)]
  have a₁ : ∀ i ≤ m, Go W x B (mk1 (.ret (W.src θ)) p (W.lay lo m w) 0) (mk1 (.sweep θ
      (pair lo m w w' (lo + i - 1))) p (W.lay lo m (mix (lo + i) w w')) (i + 1)) := by
    intro i
    induction i with
    | zero => intro _; exact a₀
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans ?_
      have e : lo + (i + 1 : ℕ) - 1 = lo + i := by push_cast; ring
      rw [e, pair_mem _ _ (by omega)]
      refine go_one (d := .S) (μ := .R) (a := some (.inr (w' (lo + i)))) ?_ (by simp) rfl
        (lay_mix _ _ _ _ _ (by omega)).symm (by simp only [Dir.int]; push_cast; ring) (by omega)
        (by push_cast; omega)
      rw [lay_letter _ _ _ _ (by omega)]
      have : mix (lo + i) w w' (lo + i) = w (lo + i) := ite_eq_right (by omega)
      rw [this]
      refine .sweep _ _ _ _ _ ?_
      have := ok (lo + i) (by omega) (by omega)
      rwa [pair_mem _ _ (by omega)] at this
  refine (a₁ m le_rfl).trans (go_one (d := .S) (μ := .L) (a := some (.inl false)) ?_ (by simp)
    rfl ?_ (by simp only [Dir.int]; ring) (by omega) (by omega))
  · rw [lay_end]
    refine .done _ _ _ ?_
    have := ok (lo + m) (by omega) (by omega)
    rwa [pair_out (z := lo + m) _ _ (.inr le_rfl)] at this
  · rw [← lay_end lo m (mix (lo + m) w w'), Function.update_eq_self]
    exact lay_congr fun i hi => by unfold mix; rw [ite_eq_left (by omega)]

lemma go_comp {c : Cfg Unit W.Cell W.State} (hB : 0 < B)
    (h : Go W x B (mk1 .init 0 (fun _ => none) 0) c) :
    ∃ f N, W.machine.Comp x f N ∧ (f N).q = some c.q ∧
      ∀ j ≤ N, 0 ≤ (f j).head default ∧ (f j).head default < B := by
  have := W.finD
  have : ∃ f N, W.machine.Comp x f N ∧ f N = wrap c ∧
      ∀ j ≤ N, 0 ≤ (f j).head default ∧ (f j).head default < B := by
    induction h with
    | refl =>
      refine ⟨fun _ => W.machine.init, 0, ⟨rfl, by simp⟩, rfl, fun j _ => ?_⟩
      change (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < B
      omega
    | @tail b c _ s ih =>
      obtain ⟨f, N, ⟨h₀, h⟩, e, hb⟩ := ih
      refine ⟨fun i => if i ≤ N then f i else wrap c, N + 1, ⟨by simp [h₀], fun i hi => ?_⟩,
        ite_eq_right (by omega), fun j _ => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
        · simpa [l.le, Nat.succ_le_of_lt l] using h i l
        · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, e]
          exact guess_step s.1 s.2.1
      · by_cases l : j ≤ N
        · simp only [l, ite_true]; exact hb j l
        · simp only [l, ite_false]; exact s.2.2
  obtain ⟨f, N, h, e, hb⟩ := this
  exact ⟨f, N, h, by rw [e]; rfl, hb⟩

/-- If the system accepts, then the machine accepts, and it needs only the cells of the word and
of the two marks. -/
theorem machine_complete (h : W.Accepts x u v) :
    ∃ f N, W.machine.Comp x f N ∧ (f N).q ∈ W.machine.acc ∧ ∀ j ≤ N, 0 ≤ (f j).head default ∧
      (f j).head default < (u + (x.length + 2) + v + 2 : ℕ) := by
  obtain ⟨s, r, hs⟩ := h
  obtain ⟨p, a₀⟩ := go_word (W := W) (x := x) (u := u) (v := v) le_rfl
  have a₁ : Go W x (u + (x.length + 2) + v + 2) (mk1 .init 0 (fun _ => none) 0) (mk1 (.ret s.1) p
      (W.lay (-u) (u + (x.length + 2) + v) s.2) 0) := by
    clear hs
    induction r with
    | refl => exact a₀.trans (go_back le_rfl _ _ le_rfl)
    | tail _ s ih => exact (ih.trans (go_step le_rfl s)).trans (go_back le_rfl _ _ le_rfl)
  have a₂ := a₁.trans (go_one (B := u + (x.length + 2) + v + 2) (.accept _ _ _ hs) (by simp) rfl
    rfl rfl (by simp [Dir.int]) (by simp only [Dir.int]; omega))
  obtain ⟨f, N, h, e, hb⟩ := go_comp (by omega) a₂
  exact ⟨f, N, h, e, hb⟩

end Tiles
end Arche.Lessons.Complexity.Machine

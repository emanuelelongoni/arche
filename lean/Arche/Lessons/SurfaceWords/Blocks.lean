import Arche.Lessons.SurfaceWords.Crossing
import Arche.Lessons.SurfaceWords.MovesTheorem

/-! top.surfaces.normal-form.proof, Steps 2 and 3. A word is written as a list of single letters and of
blocks `cc` and `aba⁻¹b⁻¹`. The number of the single letters becomes smaller with each move. -/

open Arche.Lessons.SurfaceWords.Calculus Arche.Lessons.SurfaceWords.Moves
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
open FreeGroup (invRev)
namespace Arche.Lessons.SurfaceWords.Blocks

/-- A single letter, a block `cc` or a block `aba⁻¹b⁻¹`. -/
inductive Block (α : Type*)
  | raw (x : α × Bool)
  | cap (c : α × Bool)
  | handle (a b : α × Bool)
  deriving DecidableEq

open Block

variable {α : Type*}

def Block.word : Block α → Word α
  | raw x => [x]
  | cap c => [c, c]
  | handle a b => [a, b, bar a, bar b]

/-- The word of a list of blocks. -/
def flat (L : List (Block α)) : Word α := L.flatMap Block.word

lemma flat_append (L M : List (Block α)) : flat (L ++ M) = flat L ++ flat M := List.flatMap_append
lemma flat_cons (t : Block α) (L : List (Block α)) : flat (t :: L) = t.word ++ flat L := rfl
lemma flat_nil : flat ([] : List (Block α)) = [] := rfl

/-- The block of the inverse word: the kind stays the same. -/
def Block.inv : Block α → Block α
  | raw x => raw (bar x)
  | cap c => cap (bar c)
  | handle a b => handle b a

/-- The inverse word consists of the inverse blocks. -/
def inv (L : List (Block α)) : List (Block α) := (L.map Block.inv).reverse

lemma inv_word (t : Block α) : t.inv.word = invRev t.word := by
  cases t <;> simp only [Block.inv, Block.word, invRev_cons, invRev_nil, bar_bar, List.nil_append,
    List.cons_append]

lemma flat_inv (L : List (Block α)) : flat (inv L) = invRev (flat L) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rw [flat_cons, FreeGroup.invRev_append, ← ih, ← inv_word]
    simp [inv, flat]

lemma flat_rot (L M : List (Block α)) : Sim (flat (L ++ M)) (flat (M ++ L)) := by
  rw [flat_append, flat_append]; exact Sim.rot _ _

/-- The number of single letters. -/
def raws : List (Block α) → ℕ
  | [] => 0
  | raw _ :: L => raws L + 1
  | cap _ :: L => raws L
  | handle _ _ :: L => raws L

lemma raws_append (L M : List (Block α)) : raws (L ++ M) = raws L + raws M := by
  induction L with
  | nil => simp [raws]
  | cons t L ih =>
    cases t with
    | raw x => simp only [List.cons_append, raws, ih]; omega
    | cap c => exact ih
    | handle a b => exact ih

lemma raws_inv (L : List (Block α)) : raws (inv L) = raws L := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    have : inv (t :: L) = inv L ++ [t.inv] := by simp [inv]
    rw [this, raws_append, ih]
    cases t <;> simp [raws, Block.inv]

lemma mem_of_raws {L : List (Block α)} (h : raws L ≠ 0) : ∃ x, raw x ∈ L := by
  induction L with
  | nil => exact absurd rfl h
  | cons t L ih =>
    cases t with
    | raw x => exact ⟨x, List.mem_cons_self⟩
    | cap c => exact (ih h).imp fun _ => List.mem_cons_of_mem _
    | handle a b => exact (ih h).imp fun _ => List.mem_cons_of_mem _

variable [DecidableEq α]

/-- A letter that occurs only once in the word is a single letter. -/
lemma exists_raw {L : List (Block α)} {b : α} (hb : b ∈ names (flat L))
    (h : (names (flat L)).count b ≤ 1) : ∃ x : α × Bool, x.1 = b ∧ raw x ∈ L := by
  induction L with
  | nil => simp [flat, names] at hb
  | cons t L ih =>
    rw [flat_cons, names_append, List.mem_append] at hb
    rw [flat_cons, names_append, List.count_append] at h
    rcases hb with hb | hb
    · have pos := List.count_pos_iff.mpr hb
      cases t with
      | raw x =>
        simp only [Block.word, names_cons, names_nil, List.mem_singleton] at hb
        exact ⟨x, hb.symm, List.mem_cons_self⟩
      | cap c =>
        simp only [Block.word, names_cons, names_nil, List.mem_cons, List.not_mem_nil, or_false, or_self]
          at hb
        subst hb
        simp only [Block.word, names_cons, names_nil, List.count_cons_self] at h
        omega
      | handle a c =>
        exfalso
        simp only [Block.word, names_cons, names_nil, bar] at hb h
        grind
    · obtain ⟨x, hx, m⟩ := ih hb (by omega)
      exact ⟨x, hx, List.mem_cons_of_mem _ m⟩

/-- In a word the other occurrence of a single letter is a single letter too. -/
lemma other {L M : List (Block α)} {a : α × Bool} (h : IsWord (flat (L ++ raw a :: M))) :
    ∃ x : α × Bool, x.1 = a.1 ∧ raw x ∈ M ++ L := by
  have c := h.2 a.1 (by simp [flat_append, flat_cons, names, Block.word])
  have e : (names (flat (M ++ L))).count a.1 = 1 := by
    simp only [flat_append, flat_cons, Block.word, names_append, names_cons, names_nil,
      List.count_append, List.count_cons, List.count_nil, BEq.rfl, ite_true] at c ⊢
    omega
  exact exists_raw (List.count_pos_iff.mp (by omega)) e.le

/-- Each of the letters that stand alone occurs with both exponents. -/
def Opposite (L : List (Block α)) : Prop := ∀ a : α × Bool, L.count (raw a) ≤ 1

/-- The result of a move with words, as a list of blocks. -/
def Good (L M : List (Block α)) : Prop := Sim (flat L) (flat M) ∧ IsWord (flat M)

lemma Good.trans {L M N : List (Block α)} (h : Good L M) (k : Good M N) : Good L N :=
  ⟨h.1.trans k.1, k.2⟩

lemma isWord_of_count {V W : Word α} (h : IsWord W) (p : ∀ a, (names V).count a = (names W).count a) :
    IsWord V := isWord_perm h (List.perm_iff_count.mpr p)

/-- One move of Step 2: `aXaY ∼ aaX⁻¹Y`. -/
lemma move_cap {a : α × Bool} {L M : List (Block α)} (h : IsWord (flat (raw a :: L ++ raw a :: M))) :
    Good (raw a :: L ++ raw a :: M) (cap a :: inv L ++ M) := by
  have c := h.2 a.1 (by simp [flat_append, flat_cons, names, Block.word])
  simp only [flat_append, flat_cons, Block.word, names_append, names_cons, names_nil,
    List.count_append, List.count_cons, List.count_nil, BEq.rfl, ite_true] at c
  constructor
  · have := stepB a (flat L) (flat M) (List.count_eq_zero.mp (by omega)) (List.count_eq_zero.mp (by omega))
    refine (Sim.of_eq ?_).trans (this.trans (Sim.of_eq ?_))
    · simp [flat_append, flat_cons, Block.word]
    · simp [flat_append, flat_cons, Block.word, flat_inv]
  · refine isWord_of_count h fun x => ?_
    simp only [flat_append, flat_cons, flat_inv, Block.word, names_append, names_cons, names_nil,
      names_invRev, List.count_append, List.count_cons, List.count_nil, List.count_reverse]
    omega

lemma good_rot {L M : List (Block α)} (h : IsWord (flat (L ++ M))) : Good (L ++ M) (M ++ L) :=
  ⟨flat_rot L M, isWord_of_count h fun x => by
    simp only [flat_append, names_append, List.count_append]; omega⟩

/-- Step 2: the letters that occur twice with the same exponent form blocks `cc`. -/
theorem crosscaps (n : ℕ) : ∀ L : List (Block α), raws L ≤ n → IsWord (flat L) →
    ∃ M, Good L M ∧ Opposite M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hn hL
    by_cases o : Opposite L
    · exact ⟨L, ⟨Sim.refl _, hL⟩, o⟩
    unfold Opposite at o
    push Not at o
    obtain ⟨a, ha⟩ := o
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (by omega : 0 < L.count (raw a)))
    have : raw a ∈ L₂ ++ L₁ := by
      rw [List.count_append, List.count_cons_self] at ha
      exact List.count_pos_iff.mp (by rw [List.count_append]; omega)
    obtain ⟨M₁, M₂, e⟩ := List.append_of_mem this
    have g : Good (L₁ ++ raw a :: L₂) (raw a :: M₁ ++ raw a :: M₂) := by
      have := good_rot hL
      rwa [List.cons_append, e, ← List.cons_append] at this
    have r : raws L₂ + raws L₁ = raws M₁ + (raws M₂ + 1) := by
      rw [← raws_append, e, raws_append, raws]
    have g' := g.trans (move_cap g.2)
    rw [raws_append, raws] at hn
    obtain ⟨M, hM, o⟩ := ih (raws (cap a :: inv M₁ ++ M₂))
      (by rw [raws_append, raws, raws_inv]; omega) _ le_rfl g'.2
    exact ⟨M, g'.trans hM, o⟩

/-- One move of Step 3: `aXbYa⁻¹Zb⁻¹T ∼ aba⁻¹b⁻¹TZYX`. -/
lemma move_handle {a b : α × Bool} {X Y Z T : List (Block α)} (ab : a.1 ≠ b.1)
    (h : IsWord (flat (raw a :: X ++ raw b :: Y ++ raw (bar a) :: Z ++ raw (bar b) :: T))) :
    Good (raw a :: X ++ raw b :: Y ++ raw (bar a) :: Z ++ raw (bar b) :: T)
      (handle a b :: T ++ Z ++ Y ++ X) := by
  have c := h.2 a.1 (by simp [flat_append, flat_cons, names, Block.word])
  have d := h.2 b.1 (by simp [flat_append, flat_cons, names, Block.word])
  simp only [flat_append, flat_cons, Block.word, names_append, names_cons, names_nil, bar,
    List.count_append, List.count_cons, List.count_nil, BEq.rfl, ite_true] at c d
  have z {X : List (Block α)} {x : α} (h : (names (flat X)).count x = 0) : x ∉ names (flat X) :=
    List.count_eq_zero.mp h
  constructor
  · have := stepD a b (flat X) (flat Y) (flat Z) (flat T) ab (z (by omega)) (z (by omega)) (z (by omega))
      (z (by omega)) (z (by omega)) (z (by omega)) (z (by omega)) (z (by omega))
    refine (Sim.of_eq ?_).trans (this.trans (Sim.of_eq ?_))
    · simp [flat_append, flat_cons, Block.word]
    · simp [flat_append, flat_cons, Block.word]
  · refine isWord_of_count h fun x => ?_
    simp only [flat_append, flat_cons, Block.word, names_append, names_cons, names_nil, bar,
      List.count_append, List.count_cons, List.count_nil]
    omega

/-- Step 3: the other letters form blocks `aba⁻¹b⁻¹`. -/
theorem handles (n : ℕ) : ∀ L : List (Block α), raws L ≤ n → IsWord (flat L) → Opposite L →
    (poly (flat L)).OneCorner → ∃ M, Good L M ∧ raws M = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hn hL o one
    by_cases r0 : raws L = 0
    · exact ⟨L, ⟨Sim.refl _, hL⟩, r0⟩
    obtain ⟨a, ha⟩ := mem_of_raws r0
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem ha
    -- `a` occurs in the form `aXa⁻¹Y`
    obtain ⟨x, hx, mx⟩ := other hL
    obtain ⟨X, Y, e⟩ := List.append_of_mem mx
    have cnt (t : Block α) : (raw a :: X ++ raw x :: Y).count t = (L₁ ++ raw a :: L₂).count t := by
      have := congrArg (List.count t) e
      simp only [List.count_append, List.count_cons, List.cons_append] at this ⊢
      omega
    have g : Good (L₁ ++ raw a :: L₂) (raw a :: X ++ raw x :: Y) := by
      have := good_rot hL
      rwa [List.cons_append, e, ← List.cons_append] at this
    have r : raws (L₁ ++ raw a :: L₂) = raws (raw a :: X ++ raw x :: Y) := by
      have : raws L₂ + raws L₁ = raws X + (raws Y + 1) := by rw [← raws_append, e, raws_append, raws]
      simp only [raws_append, raws]; omega
    have o' : Opposite (raw a :: X ++ raw x :: Y) := fun b => (cnt _).trans_le (o b)
    obtain rfl : x = bar a := eq_bar hx (by
      rintro rfl
      have := o' x
      simp only [List.count_append, List.count_cons_self, List.cons_append] at this
      omega)
    have one' := g.1.2.mp one
    rw [r] at hn
    have hW := g.2
    -- some letter `b` occurs once in `X` and once in `Y`
    have c := hW.2 a.1 (by simp [flat_append, flat_cons, names, Block.word])
    simp only [flat_append, flat_cons, Block.word, names_append, names_cons, names_nil, bar,
      List.count_append, List.count_cons, List.count_nil, BEq.rfl, ite_true] at c
    have aX : a.1 ∉ names (flat X) := List.count_eq_zero.mp (by omega)
    have aY : a.1 ∉ names (flat Y) := List.count_eq_zero.mp (by omega)
    obtain ⟨b, bX, bY⟩ := Crossing.crossing a (flat X) (flat Y) aX aY
      ((Sim.of_eq (by simp [flat_append, flat_cons, Block.word])).2.mp one')
    have ab : a.1 ≠ b := fun e => aX (e ▸ bX)
    have d := hW.2 b (by
      simp only [flat_append, names_append, List.mem_append]; exact Or.inr (by
        simp only [flat_cons, names_append, List.mem_append]; exact Or.inr bY))
    simp only [flat_append, flat_cons, Block.word, names_append, names_cons, names_nil, bar,
      List.count_append, List.count_cons, List.count_nil] at d
    have pX := List.count_pos_iff.mpr bX
    have pY := List.count_pos_iff.mpr bY
    obtain ⟨y, rfl, my⟩ := exists_raw bX (by omega)
    obtain ⟨z, hz, mz⟩ := exists_raw bY (by omega)
    obtain ⟨X₁, X₂, rfl⟩ := List.append_of_mem my
    obtain ⟨Y₁, Y₂, rfl⟩ := List.append_of_mem mz
    -- with different exponents
    obtain rfl : z = bar y := eq_bar hz (by
      rintro rfl
      have := o' z
      simp only [List.cons_append] at this
      have h1 := List.count_le_count_cons (a := raw z) (b := raw a) 
        (l := X₁ ++ raw z :: (X₂ ++ raw (bar a) :: (Y₁ ++ raw z :: Y₂)))
      simp only [List.count_append, List.count_cons, BEq.rfl, ite_true] at this h1
      omega)
    have e' : raw a :: (X₁ ++ raw y :: X₂) ++ raw (bar a) :: (Y₁ ++ raw (bar y) :: Y₂) =
        raw a :: X₁ ++ raw y :: X₂ ++ raw (bar a) :: Y₁ ++ raw (bar y) :: Y₂ := by simp
    rw [e'] at g hW o' hn
    have m := move_handle ab hW
    have g' := g.trans m
    have o'' : Opposite (handle a y :: Y₂ ++ Y₁ ++ X₂ ++ X₁) := fun t => by
      have := o' t
      simp only [List.count_append, List.count_cons, reduceCtorEq, beq_iff_eq, ite_false] at this ⊢
      omega
    obtain ⟨M, hM, r⟩ := ih (raws (handle a y :: Y₂ ++ Y₁ ++ X₂ ++ X₁))
      (by simp only [raws_append, raws] at hn ⊢; omega) _ le_rfl g'.2 o'' (g'.1.2.mp one)
    exact ⟨M, g'.trans hM, r⟩

end Arche.Lessons.SurfaceWords.Blocks

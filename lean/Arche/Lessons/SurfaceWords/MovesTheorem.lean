import Arche.Lessons.SurfaceWords.Moves

/-! top.surfaces.moves.proof: the statement with arbitrary new names of the letters. -/

open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.CutGlue
open Arche.Lessons.SurfaceWords.Rotations Arche.Lessons.SurfaceWords.Calculus
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
open Arche.Lessons.SurfaceWords.Moves
open FreeGroup (invRev)
namespace Arche.Lessons.SurfaceWords.MovesTheorem

variable {α β : Type*}

/-- `V ∼ W`: the spaces `|V|` and `|W|` are homeomorphic. -/
def Homeo (V : Word α) (W : Word β) : Prop := Nonempty (Surface V ≃ₜ Surface W)

@[inherit_doc] scoped infix:50 " ∼ " => Homeo

lemma Homeo.trans {γ : Type*} {V : Word α} {W : Word β} {U : Word γ} (h : V ∼ W) (k : W ∼ U) : V ∼ U :=
  h.elim fun e => k.map e.trans

lemma homeo {V : Word α} {W : Word β} (h : Sim V W) : V ∼ W := h.1

/-- Step 1: `Xaa⁻¹ ∼ X` if `X` is not empty. -/
lemma cancel (a : α × Bool) {X : Word α} (hX : X ≠ []) (aX : a.1 ∉ names X) : [a, bar a] ++ X ∼ X :=
  (homeo (Sim.rot [a, bar a] X)).trans (fold hX a aX)

variable [DecidableEq α]

/-- Three letters get new names and new directions. -/
def sub (a b c a' b' c' : α × Bool) : α × Bool → α × Bool :=
  ren (fun x => if x = a.1 then a'.1 else if x = b.1 then b'.1 else if x = c.1 then c'.1 else x)
    fun x => if x = a.1 then xor a.2 a'.2 else if x = b.1 then xor b.2 b'.2
      else if x = c.1 then xor c.2 c'.2 else false

lemma sub_one (a b c a' b' c' : α × Bool) : sub a b c a' b' c' a = a' := by
  simp [sub, ren]
lemma sub_two (a b c a' b' c' : α × Bool) (h : b.1 ≠ a.1) : sub a b c a' b' c' b = b' := by
  simp [sub, ren, h]
lemma sub_three (a b c a' b' c' : α × Bool) (h : c.1 ≠ a.1) (h' : c.1 ≠ b.1) :
    sub a b c a' b' c' c = c' := by
  simp [sub, ren, h, h']
lemma sub_bar (a b c a' b' c' x : α × Bool) :
    sub a b c a' b' c' (bar x) = bar (sub a b c a' b' c' x) := by
  simp [sub, ren]
lemma sub_word (a b c a' b' c' : α × Bool) (X : Word α) (ha : a.1 ∉ names X) (hb : b.1 ∉ names X)
    (hc : c.1 ∉ names X) : X.map (sub a b c a' b' c') = X := by
  conv_rhs => rw [← List.map_id X]
  refine List.map_congr_left fun x hx => ?_
  have hx : x.1 ∈ names X := List.mem_map_of_mem hx
  have h1 : x.1 ≠ a.1 := fun e => ha (e ▸ hx)
  have h2 : x.1 ≠ b.1 := fun e => hb (e ▸ hx)
  have h3 : x.1 ≠ c.1 := fun e => hc (e ▸ hx)
  simp [sub, ren, h1, h2, h3]

lemma sim_sub (a b c a' b' c' : α × Bool) (W X : Word α)
    (hW : ∀ x ∈ names W, x = a.1 ∨ x = b.1 ∨ x = c.1 ∨ x ∈ names X)
    (ha : a'.1 ∉ names X) (hb : b'.1 ∉ names X) (hc : c'.1 ∉ names X)
    (ab : a'.1 = b'.1 → a.1 = b.1) (ac : a'.1 = c'.1 → a.1 = c.1) (bc : b'.1 = c'.1 → b.1 = c.1) :
    Sim W (W.map (sub a b c a' b' c')) := by
  refine Sim.rename _ _ W fun x hx y hy e => ?_
  have hx := hW x hx
  have hy := hW y hy
  split_ifs at e <;> grind

/-- Count the letters of a word. -/
macro "counts" : tactic => `(tactic| (
  simp only [IsWord, names_append, names_cons, names_nil, names_invRev, List.count_append,
    List.count_reverse, List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil] at *
  grind [List.count_pos_iff]))

/-- top.surfaces.moves.proof. Capital letters are words, also empty ones, and small letters are letters
with or without the exponent -1. -/
theorem moves :
    -- (a)
    ((∀ X Y : Word α, IsWord (X ++ Y) → X ++ Y ∼ Y ++ X) ∧
      (∀ W : Word α, IsWord W → W ∼ invRev W) ∧
      ∀ (a : α × Bool) (X : Word α), IsWord ([a, bar a] ++ X) → X ≠ [] → [a, bar a] ++ X ∼ X) ∧
    -- (b)
    (∀ (a c : α × Bool) (X Y : Word α), IsWord ([a] ++ X ++ [a] ++ Y) →
      IsWord ([c, c] ++ invRev X ++ Y) → [a] ++ X ++ [a] ++ Y ∼ [c, c] ++ invRev X ++ Y) ∧
    -- (c)
    (∀ (a c : α × Bool) (X X' Y Y' : Word α), IsWord ([a] ++ X ++ [bar a] ++ Y) →
      IsWord ([c] ++ X' ++ [bar c] ++ Y') → X.IsRotated X' → Y.IsRotated Y' →
      [a] ++ X ++ [bar a] ++ Y ∼ [c] ++ X' ++ [bar c] ++ Y') ∧
    -- (d)
    (∀ (a b c d : α × Bool) (X Y Z T : Word α),
      IsWord ([a] ++ X ++ [b] ++ Y ++ [bar a] ++ Z ++ [bar b] ++ T) →
      IsWord ([c, d, bar c, bar d] ++ T ++ Z ++ Y ++ X) →
      [a] ++ X ++ [b] ++ Y ++ [bar a] ++ Z ++ [bar b] ++ T
        ∼ [c, d, bar c, bar d] ++ T ++ Z ++ Y ++ X) ∧
    -- (e)
    ∀ (a b c d e f : α × Bool) (X : Word α), IsWord ([c, c, a, b, bar a, bar b] ++ X) →
      IsWord ([d, d, e, e, f, f] ++ invRev X) →
      [c, c, a, b, bar a, bar b] ++ X ∼ [d, d, e, e, f, f] ++ invRev X := by
  refine ⟨⟨fun X Y _ => homeo (Sim.rot X Y), fun W _ => homeo (Sim.inv W), fun a X h hX => ?_⟩,
    fun a c X Y h h' => ?_, fun a c X X' Y Y' h h' rX rY => ?_, fun a b c d X Y Z T h h' => ?_,
    fun a b c d e f X h h' => ?_⟩
  · have := h.2 a.1 (by letters)
    exact cancel a hX (by counts)
  · have k := h.2 a.1 (by letters)
    have k' := h'.2 c.1 (by letters)
    have aX : a.1 ∉ names X := by counts
    have aY : a.1 ∉ names Y := by counts
    have cX : c.1 ∉ names X := by counts
    have cY : c.1 ∉ names Y := by counts
    refine homeo ((Sim.of_eq (by words)).trans ((stepB a X Y aX aY).trans
      ((sim_sub a a a c c c _ (X ++ Y) ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (Sim.of_eq ?_))))
    iterate 7 letters
    simp only [List.map_append, List.map_cons, List.map_nil, sub_one]
    rw [sub_word _ _ _ _ _ _ (invRev X) (by letters) (by letters) (by letters),
      sub_word _ _ _ _ _ _ Y aY aY aY]
  · have k := h.2 a.1 (by letters)
    have k' := h'.2 c.1 (by letters)
    have aX : a.1 ∉ names X := by counts
    have aY : a.1 ∉ names Y := by counts
    have cX' : c.1 ∉ names X' := by counts
    have cY' : c.1 ∉ names Y' := by counts
    have aX' : a.1 ∉ names X' := fun m => aX ((rX.map Prod.fst).mem_iff.mpr m)
    have aY' : a.1 ∉ names Y' := fun m => aY ((rY.map Prod.fst).mem_iff.mpr m)
    refine homeo ((Sim.of_eq (by words)).trans ((stepC_rotated a rX rY aX aY).trans
      ((sim_sub a a a c c c _ (X' ++ Y') ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (Sim.of_eq ?_))))
    iterate 7 letters
    simp only [List.map_append, List.map_cons, sub_bar, sub_one]
    rw [sub_word _ _ _ _ _ _ X' aX' aX' aX', sub_word _ _ _ _ _ _ Y' aY' aY' aY']
    words
  · have ka := h.2 a.1 (by letters)
    have kb := h.2 b.1 (by letters)
    have kc := h'.2 c.1 (by letters)
    have kd := h'.2 d.1 (by letters)
    have ab : a.1 ≠ b.1 := by counts
    have cd : c.1 ≠ d.1 := by counts
    have aR : a.1 ∉ names (T ++ Z ++ Y ++ X) := by counts
    have bR : b.1 ∉ names (T ++ Z ++ Y ++ X) := by counts
    have cR : c.1 ∉ names (T ++ Z ++ Y ++ X) := by counts
    have dR : d.1 ∉ names (T ++ Z ++ Y ++ X) := by counts
    clear ka kb kc kd h h'
    refine homeo ((Sim.of_eq (by words)).trans ((stepD a b X Y Z T ab (by letters) (by letters)
      (by letters) (by letters) (by letters) (by letters) (by letters) (by letters)).trans
      ((sim_sub a b b c d d _ (T ++ Z ++ Y ++ X) ?_ cR dR dR ?_ ?_ ?_).trans (Sim.of_eq ?_))))
    iterate 4 letters
    have e := sub_word a b b c d d _ aR bR bR
    simp only [List.map_append, List.append_assoc] at e
    simp only [List.map_append, List.map_cons, List.map_nil, sub_bar, sub_one, sub_two _ _ _ _ _ _ ab.symm,
      List.append_assoc, e]
  · have ka := h.2 a.1 (by letters)
    have kb := h.2 b.1 (by letters)
    have kc := h.2 c.1 (by letters)
    have kd := h'.2 d.1 (by letters)
    have ke := h'.2 e.1 (by letters)
    have kf := h'.2 f.1 (by letters)
    have ab : a.1 ≠ b.1 := by counts
    have ac : a.1 ≠ c.1 := by counts
    have bc : b.1 ≠ c.1 := by counts
    have de : d.1 ≠ e.1 := by counts
    have df : d.1 ≠ f.1 := by counts
    have ef : e.1 ≠ f.1 := by counts
    have aX : a.1 ∉ names X := by counts
    have bX : b.1 ∉ names X := by counts
    have cX : c.1 ∉ names X := by counts
    have dX : d.1 ∉ names X := by counts
    have eX : e.1 ∉ names X := by counts
    have fX : f.1 ∉ names X := by counts
    clear ka kb kc kd ke kf h h'
    refine homeo ((stepE a b c X ab ac bc aX bX cX).trans
      ((sim_sub (bar b) a c d e f _ X ?_ dX eX fX ?_ ?_ ?_).trans (Sim.of_eq ?_)))
    iterate 4 letters
    simp only [List.map_append, List.map_cons, List.map_nil, sub_one,
      sub_two (bar b) a c d e f ab, sub_three (bar b) a c d e f bc.symm ac.symm]
    rw [sub_word _ _ _ _ _ _ (invRev X) (by letters) (by letters) (by letters)]

end Arche.Lessons.SurfaceWords.MovesTheorem

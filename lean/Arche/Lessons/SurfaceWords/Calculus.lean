import Arche.Lessons.SurfaceWords.CutGlue

/-! The rules for words that top.surfaces.moves.proof combines. `Sim V W` says that `|V|` and `|W|` are
homeomorphic and that all corners of `V` are glued to one point exactly if this holds for `W`.

* `Sim.rot`, `Sim.inv`: rotation and inversion.
* `Sim.rename`: other names for the letters, and the exponents of all occurrences of a letter changed.
* `cut_glue`: cut `PQ` along `c`, turn or reflect the two parts, and glue them along another letter. -/

open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.CutGlue
open Arche.Lessons.SurfaceWords.Rotations
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
open FreeGroup (invRev)
namespace Arche.Lessons.SurfaceWords.Calculus
noncomputable section

variable {α β γ : Type*}

/-- `|V|` and `|W|` are homeomorphic, and in both or in none of them all corners are one point. -/
def Sim (V : Word α) (W : Word β) : Prop := (poly V).Equi (poly W)

lemma Sim.refl (V : Word α) : Sim V V := Equi.refl _
lemma Sim.symm {V : Word α} {W : Word β} (h : Sim V W) : Sim W V := Equi.symm h
lemma Sim.trans {V : Word α} {W : Word β} {U : Word γ} (h : Sim V W) (k : Sim W U) : Sim V U :=
  Equi.trans h k
lemma Sim.rot (X Y : Word α) : Sim (X ++ Y) (Y ++ X) := (rotate X Y).equi
lemma Sim.inv (W : Word α) : Sim W (invRev W) := (invert W).equi
lemma Sim.rotated {V W : Word α} (h : V.IsRotated W) : Sim V W := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hn]
  conv_lhs => rw [← List.take_append_drop n V]
  exact Sim.rot _ _
lemma Sim.of_eq {V W : Word α} (h : V = W) : Sim V W := h ▸ Sim.refl V

/-- Equal words give the same polygon. -/
def isoOfEq {V W : Word α} (h : V = W) : Iso (poly V) (poly W) := h ▸ Iso.refl _

/-- Give each letter `a` the name `φ a`, and change its exponents if `flip a`. -/
def ren (φ : α → β) (flip : α → Bool) (x : α × Bool) : β × Bool := (φ x.1, xor x.2 (flip x.1))

lemma Sim.rename (φ : α → β) (flip : α → Bool) (W : Word α)
    (inj : ∀ a ∈ names W, ∀ b ∈ names W, φ a = φ b → a = b) : Sim W (W.map (ren φ flip)) := by
  -- the polygon of `W` with the new names and directions
  let G : Gluing Disc (Fin W.length) β :=
    ⟨fun i => φ W[(i : ℕ)].1, fun i t => circ W.length (i + dir (xor W[(i : ℕ)].2 (flip W[(i : ℕ)].1)) t)⟩
  have h1 : (poly W).Equi G := by
    refine equi_rename flip (fun i j => ?_) fun i t => ?_
    · exact ⟨congrArg φ, inj _ (List.mem_map_of_mem (List.getElem_mem i.2)) _
        (List.mem_map_of_mem (List.getElem_mem j.2))⟩
    · change circ _ _ = circ _ (i + dir W[(i : ℕ)].2 _)
      congr 2
      change _ = dir W[(i : ℕ)].2 ((if flip W[(i : ℕ)].1 then unitInterval.symm t else t : unitInterval) : ℝ)
      cases W[(i : ℕ)].2 <;> cases flip W[(i : ℕ)].1 <;> simp [dir]
  refine h1.trans (Iso.equi (H := poly (W.map (ren φ flip)))
    ⟨Homeomorph.refl _, finCongr (List.length_map _).symm, fun i => ?_, fun i t => ?_⟩)
  · change ((W.map (ren φ flip))[(i : ℕ)]'(by simp)).1 = φ W[(i : ℕ)].1
    rw [List.getElem_map]; rfl
  · exact path_val (y := ren φ flip W[(i : ℕ)]) (List.length_map _) (List.getElem_map _) rfl

/-- Cut the polygon `PQ` into `Pc` and `Qc⁻¹`. If the first part is `P'a` after a rotation or reflection
and the second one `Q'a⁻¹`, then gluing along `a` gives `P'Q'`. -/
lemma cut_glue {P Q P' Q' : Word α} (c a : α × Bool) (hP : P ≠ []) (hQ : Q ≠ []) (hP' : P' ≠ [])
    (hQ' : Q' ≠ []) (cP : c.1 ∉ names P) (cQ : c.1 ∉ names Q) (aP : a.1 ∉ names P') (aQ : a.1 ∉ names Q')
    (i : Iso (poly (P ++ [c])) (poly (P' ++ [a])))
    (j : Iso (poly (Q ++ [bar c])) (poly (Q' ++ [bar a]))) : Sim (P ++ Q) (P' ++ Q') :=
  (cut hP hQ c cP cQ).symm.trans ((i.sum j).equi.trans (cut hP' hQ' a aP aQ))

/-! ### A letter that does not occur -/

/-- The word with names in the larger alphabet that has one more letter. -/
def lift (W : Word α) : Word (Option α) := W.map (ren some fun _ => false)

lemma lift_append (X Y : Word α) : lift (X ++ Y) = lift X ++ lift Y := List.map_append
lemma lift_cons (x : α × Bool) (X : Word α) : lift (x :: X) = (some x.1, x.2) :: lift X := by
  simp [lift, ren]
lemma lift_nil : lift ([] : Word α) = [] := rfl

lemma lift_invRev (X : Word α) : lift (invRev X) = invRev (lift X) := by
  simp only [lift, invRev, List.map_reverse, List.map_map]
  congr 1

lemma sim_lift (W : Word α) : Sim W (lift W) :=
  Sim.rename _ _ W fun _ _ _ _ h => Option.some_injective _ h

lemma mem_names_lift {a : α} {X : Word α} : some a ∈ names (lift X) ↔ a ∈ names X := by
  simp [names, lift, ren]

lemma none_names_lift {X : Word α} : none ∉ names (lift X) := by
  simp [names, lift, ren]

/-- Return to the old alphabet: the new letter gets the name `a`. -/
def down (a : α) : Option α × Bool → α × Bool := ren (fun o => o.getD a) fun _ => false

lemma down_lift (X : Word α) (a : α) : (lift X).map (down a) = X := by
  unfold lift
  rw [List.map_map]
  conv_rhs => rw [← List.map_id X]
  exact List.map_congr_left fun x _ => by simp [ren, down]

lemma down_some (a x : α) (b : Bool) : down a (some x, b) = (x, b) := by simp [down, ren]
lemma down_none (a : α) (b : Bool) : down a (none, b) = (a, b) := by simp [down, ren]

/-- The new letter may get any name that is not used. -/
lemma sim_down (W : Word (Option α)) (a : α) (h : some a ∉ names W) : Sim W (W.map (down a)) := by
  refine Sim.rename _ _ W ?_
  rintro (_ | x) hx (_ | y) hy e
  · rfl
  · exact absurd (by rw [show a = y from e]; exact hy) h
  · exact absurd (by rw [show a = x from Eq.symm e]; exact hx) h
  · exact congrArg some e

lemma names_invRev (X : Word α) : names (invRev X) = (names X).reverse := by
  simp [names, invRev, List.map_reverse, Function.comp_def]

lemma names_append (X Y : Word α) : names (X ++ Y) = names X ++ names Y := List.map_append
lemma names_cons (x : α × Bool) (X : Word α) : names (x :: X) = x.1 :: names X := rfl
lemma names_nil : names ([] : Word α) = [] := rfl
lemma invRev_cons (x : α × Bool) (X : Word α) : invRev (x :: X) = invRev X ++ [bar x] := by
  simp [invRev]
lemma invRev_nil : invRev ([] : Word α) = [] := rfl
lemma bar_bar (x : α × Bool) : bar (bar x) = x := by simp [bar]

/-- The other occurrence of a letter has the opposite exponent, if it does not have the same one. -/
lemma eq_bar {a x : α × Bool} (h : x.1 = a.1) (ne : x ≠ a) : x = bar a := by
  refine Prod.ext h ?_
  have : x.2 ≠ a.2 := fun e => ne (Prod.ext h e)
  change x.2 = !a.2
  revert this; cases x.2 <;> cases a.2 <;> simp

lemma isWord_perm [DecidableEq α] {V W : Word α} (h : IsWord W) (p : (names V).Perm (names W)) :
    IsWord V := by
  refine ⟨fun e => ?_, fun a ha => (p.count_eq a).trans (h.2 a (p.mem_iff.mp ha))⟩
  subst e
  exact h.1 (List.map_eq_nil_iff.mp p.nil_eq.symm)

/-- Decide which letters occur. -/
macro "letters" : tactic => `(tactic| (
  try simp only [names_append, names_cons, names_nil, names_invRev, List.mem_append, List.mem_cons,
    List.mem_reverse, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true,
    mem_names_lift, none_names_lift, reduceCtorEq, Option.some.injEq] at *
  try grind))

/-- Two words are equal by the rules for inverse words. -/
macro "words" : tactic => `(tactic| (
  simp only [FreeGroup.invRev_append, FreeGroup.invRev_invRev, invRev_cons, invRev_nil, bar_bar,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil]))

end
end Arche.Lessons.SurfaceWords.Calculus

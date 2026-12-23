import Arche.Lessons.Modal.FixedPoints

/-! Four sentences that speak about their own provability. -/

namespace Arche.Lessons.Modal.Sentences
open Basic Fm Substitution Provability Modal.FixedPoints

universe u
variable {α : Type u} [DecidableEq α] {p q : α} {A B C F G : Fm α}

/-- `F` does not contain `p` and solves the equation `p ↔ A(p)` in `GL`. -/
def Solution (p : α) (A F : Fm α) : Prop :=
  ¬ Occurs p F ∧ iff F (sub p F A) ∈ (GLogic : Set (Fm α))

/-- `D(X)` for a formula `X` in place of `q₁`. -/
def at1 (D : Fm (α ⊕ Fin 1)) (X : Fm α) : Fm α := inst (Sum.elim var fun _ => X) D

/-- Step 1. For `n = 1` the formula of the fixed point theorem is `D(□B(D(⊤)))`. -/
lemma fix_one (D : Fm (α ⊕ Fin 1)) (B : Fm α) :
    fix p 1 D (fun _ => B) = at1 D (box (sub p (at1 D top) B)) := by
  have h : fix p 0 (drop 0 D) (fun j => (fun _ : Fin 1 => B) (Fin.succAbove 0 j)) =
      at1 D top := by
    refine (build_drop 0 D fun _ => B).trans ?_
    rw [at1]
    refine inst_congr ?_
    rintro (r | j) -
    · rfl
    · obtain rfl : j = 0 := Fin.ext (by omega)
      simp
  rw [fix, build, at1]
  refine inst_congr ?_
  rintro (r | j) -
  · rfl
  · obtain rfl : j = 0 := Fin.ext (by omega)
    exact congrArg (fun X => box (sub p X B)) h

/-- Step 1: `D(□B(D(⊤)))` is the solution for `A(p) = D(□B(p))`, up to equivalence. -/
lemma one_box {D : Fm (α ⊕ Fin 1)} (h : ¬ Occurs (.inl p) D) (B : Fm α) :
    Solution p (at1 D (box B)) (at1 D (box (sub p (at1 D top) B))) ∧
    ∀ G, iff G (sub p G (at1 D (box B))) ∈ (GLogic : Set (Fm α)) →
      iff (at1 D (box (sub p (at1 D top) B))) G ∈ (GLogic : Set (Fm α)) := by
  obtain ⟨-, -, -, all⟩ := fixed_points p (at1 D (box B)) (guarded_build (B := fun _ => B) h)
  obtain ⟨o, s⟩ := all 1 D (fun _ => B) h rfl
  rw [fix_one] at o s
  exact ⟨⟨fun k => (o p k).2 rfl, s⟩,
    fun G => solution_unique (guarded_build (B := fun _ => B) h) s⟩

omit [DecidableEq α] in
/-- `B ↔ C ∈ GL` implies `□B ↔ □C ∈ GL`. -/
lemma box_congr (h : iff B C ∈ (GLogic : Set (Fm α))) :
    iff (box B) (box C) ∈ (GLogic : Set (Fm α)) := by
  have n : IsNormal (GLogic : Set (Fm α)) := GL_normal
  have h1 : imp B C ∈ (GLogic : Set (Fm α)) := n.cons1 h fun e b x => by
    simp only [eval_iff, eval_imp] at *; tauto
  have h2 : imp C B ∈ (GLogic : Set (Fm α)) := n.cons1 h fun e b x => by
    simp only [eval_iff, eval_imp] at *; tauto
  exact n.cons2 (n.box_mono h1) (n.box_mono h2) fun e b x y => by
    simp only [eval_iff, eval_imp] at *; tauto

/-- A formula that is equivalent to a solution solves the equation. -/
lemma transfer (e : iff F G ∈ (GLogic : Set (Fm α)))
    (s : iff F (sub p F A) ∈ (GLogic : Set (Fm α))) :
    iff G (sub p G A) ∈ (GLogic : Set (Fm α)) := by
  rw [mem_GL_iff]
  intro W _ _ R h V w
  have eq : {v | Truth R V v F} = {v | Truth R V v G} :=
    Set.ext fun v => (truth_iff R V v F G).mp (GL_valid h e V v)
  have k := (truth_iff R V w _ _).mp (GL_valid h s V w)
  rw [truth_sub, eq] at k
  rw [truth_iff, truth_sub, ← k]
  exact ((truth_iff R V w F G).mp (GL_valid h e V w)).symm

/-- `F` is a solution without `p`, and the solutions are the formulas equivalent to `F`. -/
def Answer (p : α) (A F : Fm α) : Prop :=
  Solution p A F ∧ ∀ G : Fm α,
    iff G (sub p G A) ∈ (GLogic : Set (Fm α)) ↔ iff F G ∈ (GLogic : Set (Fm α))

/-- A formula without `p` that is equivalent to `D(□B(D(⊤)))` is the answer. -/
lemma answer {D : Fm (α ⊕ Fin 1)} (h : ¬ Occurs (.inl p) D) (B : Fm α) (o : ¬ Occurs p F)
    (e : iff (at1 D (box (sub p (at1 D top) B))) F ∈ (GLogic : Set (Fm α))) :
    Answer p (at1 D (box B)) F := by
  have s := transfer e (one_box h B).1.2
  exact ⟨⟨o, s⟩, fun G =>
    ⟨solution_unique (guarded_build (B := fun _ => B) h) s, fun k => transfer k s⟩⟩

/-- Step 2 (a): `p ↔ ¬□p` has the solution `¬□⊥`. -/
lemma sentence_a (p : α) : Answer p (neg (box (var p))) (neg (box bot)) := by
  have n : IsNormal (GLogic : Set (Fm α)) := GL_normal
  refine answer (D := neg (var (.inr 0))) (by simp [Occurs, neg]) (var p)
    (by simp [Occurs, neg]) ?_
  have h1 : iff (neg top) bot ∈ (GLogic : Set (Fm α)) := n.taut fun e b => by simp
  have h2 : iff (neg (box (neg top))) (neg (box bot)) ∈ (GLogic : Set (Fm α)) :=
    n.cons1 (box_congr h1) fun e b x => by simp only [eval_iff, eval_neg] at *; tauto
  simpa [at1, sub, inst, neg] using h2

/-- Step 2 (b): `p ↔ □p` has the solution `⊤`. -/
lemma sentence_b (p : α) : Answer p (box (var p)) top := by
  have n : IsNormal (GLogic : Set (Fm α)) := GL_normal
  refine answer (D := var (.inr 0)) (by simp [Occurs]) (var p) (by simp [Occurs, neg, top]) ?_
  have h2 : iff (box top) top ∈ (GLogic : Set (Fm α)) :=
    n.cons1 n.box_top fun e b x => by simpa using x
  simpa [at1, sub, inst] using h2

/-- Step 2 (c): `p ↔ □¬p` has the solution `□⊥`. -/
lemma sentence_c (p : α) : Answer p (box (neg (var p))) (box bot) := by
  have n : IsNormal (GLogic : Set (Fm α)) := GL_normal
  refine answer (D := var (.inr 0)) (by simp [Occurs]) (neg (var p)) (by simp [Occurs]) ?_
  have h1 : iff (neg top) bot ∈ (GLogic : Set (Fm α)) := n.taut fun e b => by simp
  simpa [at1, sub, inst, neg] using box_congr h1

/-- Step 2 (d): `p ↔ (□p → q)` has the solution `□q → q`. -/
lemma sentence_d (ne : q ≠ p) :
    Answer p (imp (box (var p)) (var q)) (imp (box (var q)) (var q)) := by
  have n : IsNormal (GLogic : Set (Fm α)) := GL_normal
  refine answer (D := imp (var (.inr 0)) (var (.inl q))) (by simp [Occurs, ne]) (var p)
    (by simp [Occurs, ne]) ?_
  have h1 : iff (imp top (var q)) (var q) ∈ (GLogic : Set (Fm α)) := n.taut fun e b => by simp
  have h2 : iff (imp (box (imp top (var q))) (var q)) (imp (box (var q)) (var q)) ∈
      (GLogic : Set (Fm α)) :=
    n.cons1 (box_congr h1) fun e b x => by simp only [eval_iff, eval_imp] at *; tauto
  simpa [at1, sub, inst] using h2

omit [DecidableEq α] in
/-- `□q → q` is not a theorem of `GL`, while every instance of Löb's formula is one: it is false
at a state that sees nothing and at which `q` is false. -/
lemma reflection_not_theorem (q : α) : imp (box (var q)) (var q) ∉ (GLogic : Set (Fm α)) := by
  intro h
  have s : Strict fun _ _ : Unit => False := ⟨fun _ _ _ r _ => r, fun _ r => r⟩
  exact GL_valid s h (fun _ => ∅) () fun _ r => r.elim

/-- `x.logic.modal.sentences.solution`: the four solutions, which do not contain `p`; the solutions
of each equation are exactly the formulas that are equivalent in `GL` to the given one. -/
theorem sentences {p q : α} (ne : q ≠ p) :
    Answer p (neg (box (var p))) (neg (box bot)) ∧
    Answer p (box (var p)) top ∧
    Answer p (box (neg (var p))) (box bot) ∧
    Answer p (imp (box (var p)) (var q)) (imp (box (var q)) (var q)) :=
  ⟨sentence_a p, sentence_b p, sentence_c p, sentence_d ne⟩

end Arche.Lessons.Modal.Sentences

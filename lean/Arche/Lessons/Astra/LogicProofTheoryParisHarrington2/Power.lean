import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared

namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Power
noncomputable section
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
open Arche.Lessons.Next.N7Ramsey.Infinite
open Filter

variable {ι : Type} (U : Ultrafilter ι) {n : ℕ}

abbrev X := Germ (U : Filter ι) ℕ

def cls (f : ι → ℕ) : X U := Germ.ofFun f

lemma same (f g : ι → ℕ) : cls U f = cls U g ↔ ∀ᶠ i in (U : Filter ι), f i = g i :=
  Germ.coe_eq

lemma exists_rep (x : X U) : ∃ f, cls U f = x := by
  induction x using Germ.inductionOn with
  | _ f => exact ⟨f,rfl⟩

def rep (x : X U) := (exists_rep U x).choose
lemma rep_cls (f : ι → ℕ) : ∀ᶠ i in (U : Filter ι), rep U (cls U f) i = f i :=
  (same U _ _).mp (exists_rep U (cls U f)).choose_spec

def model : Str (X U) where
  fn g a := cls U (fun i => g.ev (fun j => rep U (a j) i))

def pack (v : ι → Vec ℕ n) : Vec (X U) n := fun j => cls U (fun i => v i j)

lemma fn (g : Sym n) (v : ι → Vec ℕ n) :
    (model U).fn g (pack U v) = cls U (fun i => g.ev (v i)) := by
  apply (same U _ _).mpr
  have e : ∀ᶠ i in (U : Filter ι), ∀ j, rep U (pack U v j) i = v i j :=
    eventually_all.mpr fun j => rep_cls U (fun i => v i j)
  exact e.mono fun i h => congrArg g.ev (funext h)

lemma zero : (model U).zero = cls U (fun _ => 0) := by
  rw [Str.zero,Subsingleton.elim (Fin.elim0 : Vec (X U) 0) (pack U (fun _ => Fin.elim0)),fn]
  rfl

lemma succ (f : ι → ℕ) : (model U).succ (cls U f) = cls U (fun i => f i + 1) :=
  fn U .succ (fun i _ => f i)

lemma lt (f g : ι → ℕ) :
    (model U).lt (cls U f) (cls U g) ↔ ∀ᶠ i in (U : Filter ι), f i < g i := by
  have e : ![cls U f,cls U g] = pack U (fun i => ![f i,g i]) := by
    funext j
    fin_cases j <;> rfl
  rw [Str.lt,e,fn,zero,same]
  simp only [less_ev]

lemma snoc (v : ι → Vec ℕ n) (f : ι → ℕ) :
    Fin.snoc (pack U v) (cls U f) = pack U (fun i => Fin.snoc (v i) (f i)) := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [pack]
  simp [pack]

lemma val (v : ι → Vec ℕ n) (t : Term n) :
    (model U).val (pack U v) t = cls U (fun i => standard.val (v i) t) := by
  induction t with
  | var z =>
    rcases z with p|j
    · exact p.elim
    rfl
  | app g a ih =>
    rw [Str.val]
    simp only [ih]
    exact fn U g (fun i j => standard.val (v i) (a j))

lemma witness (P : ι → ℕ → Prop) :
    (∃ f : ι → ℕ, ∀ᶠ i in (U : Filter ι), P i (f i)) ↔
      ∀ᶠ i in (U : Filter ι), ∃ x, P i x := by
  classical
  constructor
  · rintro ⟨f,h⟩
    exact h.mono (fun i hi => ⟨f i,hi⟩)
  intro h
  let f (i : ι) := if e : ∃ x, P i x then e.choose else 0
  refine ⟨f,h.mono ?_⟩
  intro i hi
  rw [show f i = hi.choose from dite_eq_left hi]
  exact hi.choose_spec

lemma each (P : ι → ℕ → Prop) :
    (∀ f : ι → ℕ, ∀ᶠ i in (U : Filter ι), P i (f i)) ↔
      ∀ᶠ i in (U : Filter ι), ∀ x, P i x := by
  have e := witness U (fun i x => ¬ P i x)
  simp only [Ultrafilter.eventually_not,← not_forall] at e
  exact not_iff_not.mp e

/-- Łoś's theorem for exactly the syntax of PA used in the initial
segment certificate. -/
theorem los (A : Form n) (v : ι → Vec ℕ n) :
    (model U).sat (pack U v) A ↔ ∀ᶠ i in (U : Filter ι), standard.sat (v i) A := by
  induction A with
  | eq a b => simp only [Str.sat,val,same]
  | ne a b => simp only [Str.sat,val,ne_eq,same,Ultrafilter.eventually_not]
  | and A B ih jh => simp only [Str.sat,ih,jh,eventually_and]
  | or A B ih jh => simp only [Str.sat,ih,jh,Ultrafilter.eventually_or]
  | all A ih =>
    simp only [Str.sat]
    rw [← each U (fun i x => standard.sat (Fin.snoc (v i) x) A)]
    constructor
    · intro h f
      have e := h (cls U f)
      rwa [snoc,ih] at e
    intro h x
    obtain ⟨f,rfl⟩ := exists_rep U x
    rw [snoc,ih]
    exact h f
  | ex A ih =>
    simp only [Str.sat]
    rw [← witness U (fun i x => standard.sat (Fin.snoc (v i) x) A)]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨f,rfl⟩ := exists_rep U x
      exact ⟨f,by rwa [snoc,ih] at h⟩
    rintro ⟨f,h⟩
    exact ⟨cls U f,by rw [snoc,ih]; exact h⟩

theorem truth (A : Form 0) : (model U).trueIn A ↔ standard.trueIn A := by
  rw [Str.trueIn,Subsingleton.elim (Fin.elim0 : Vec (X U) 0) (pack U (fun _ => Fin.elim0)),los]
  exact eventually_const

end
end Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Power

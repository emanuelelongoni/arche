import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Facts
import Arche.Lessons.TypesAndTruth.FixedPoint

namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Sound
noncomputable section
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
open Arche.Lessons.Next.N7Ramsey.Infinite
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Facts
open Arche.Lessons.TypesAndTruth.Provability Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Completeness

variable {n : ℕ} {X : Type}

/-- The initial-segment construction and the PA calculus use the
same syntax. Compare their two presentations of satisfaction. -/
def view (I : Interp) : Str I.M := ⟨I.fn⟩
def interp (M : Str X) : Interp := ⟨X,M.fn⟩

lemma tm (I : Interp) (t : Term n) (v : Vec I.M n) :
    (view I).val v t = I.tm (I.env v) t := by
  induction t with
  | var z =>
    rcases z with p|j
    · exact p.elim
    rfl
  | app f a ih =>
    rw [Str.val,Interp.tm]
    exact congrArg (I.fn f) (funext ih)

lemma same (I : Interp) (A : Form n) (v : Vec I.M n) :
    (view I).sat v A ↔ I.Sat (I.env v) A := by
  induction A with
  | eq a b | ne a b => simp only [Str.sat,Interp.Sat,tm]
  | and A B ih jh | or A B ih jh => simp only [Str.sat,Interp.Sat,ih,jh]
  | all A ih | ex A ih => simp only [Str.sat,Interp.Sat,Interp.snoc_env,ih]

lemma truth (I : Interp) (A : Form 0) : (view I).trueIn A ↔ I.Holds A := by
  rw [Str.trueIn,same]
  rfl

theorem sound {M : Str X} (pa : M.ModelPA) {A : Form 0} (proof : PA A) : M.trueIn A := by
  apply (truth (interp M) A).mpr
  exact Proves.sound (T := IsAxiom) proof _ (fun B h => (truth _ _).mp (pa B h))

theorem complete {A : Form 0} (h : ∀ I : Mod, (view I.toInterp).trueIn A) : PA A :=
  (pa_iff _).mpr fun I => (truth _ _).mp (h I)

variable {M : Str X} {I : Set X} (c : M.Closed I)

lemma zero : (M.restrict c).zero.val = M.zero := by
  change M.fn .zero _ = M.fn .zero _
  congr 1; exact Subsingleton.elim _ _

lemma succ (x : I) : ((M.restrict c).succ x).val = M.succ x.val := rfl

lemma two (g : Sym 2) (x y : I) :
    ((M.restrict c).fn g ![x,y]).val = M.fn g ![x.val,y.val] := by
  apply congrArg (M.fn g)
  funext j
  fin_cases j <;> rfl

lemma four (g : Sym 4) (x y z w : I) :
    ((M.restrict c).fn g ![x,y,z,w]).val = M.fn g ![x.val,y.val,z.val,w.val] := by
  apply congrArg (M.fn g)
  funext j
  fin_cases j <;> rfl

lemma lt (x y : I) : (M.restrict c).lt x y ↔ M.lt x.val y.val := by
  rw [Str.lt,Str.lt,← Subtype.val_inj,two,zero]

lemma valid (x y z : I) : Vld (M.restrict c) x y z ↔ Vld M x.val y.val z.val := by
  simp only [Vld,lt,succ,zero]

lemma smaller {y b : X} (t : M.Arithmetic)
    (down : ∀ ⦃x y⦄, x ∈ I → M.lt y x → y ∈ I)
    (hy : y ∈ I) (hb : b ∉ I) : M.lt y b := by
  by_contra no
  have e := (ordered t).trichotomous y b no (fun g => hb (down hy g))
  exact hb (e ▸ hy)

end
end Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Sound

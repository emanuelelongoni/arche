import Mathlib
import Arche.Lessons.SurfaceWords.AttachedGroup

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Edge

noncomputable section

open Quiver (HasInvolutiveReverse reverse)
open Arche.Lessons.SurfaceWords.VanKampen

/-- Arrows are oriented traversals, with the opposite traversal given by
the quiver involution. This allows loops and parallel edges. -/
abbrev Walk {V : Type} [Quiver.{1} V] := @Quiver.Path V _
abbrev Face (V : Type) [Quiver.{1} V] := Σ a : V, Walk a a

variable {V : Type} [Quiver.{1} V] [HasInvolutiveReverse V]
variable {a b c d : V} {F : List (Face V)}

/-- Finite derivations with a step allowed in any context. In B, cut a
listed word at an arbitrary vertex, then split the rotated word into
u followed by the reverse of v. Symmetry permits either direction. -/
inductive Steps (F : List (Face V)) : ∀ {a b : V}, Walk a b → Walk a b → Prop
  | refl {a b : V} (p : Walk a b) : Steps F p p
  | symm {a b : V} {p q : Walk a b} : Steps F p q → Steps F q p
  | trans {a b : V} {p q r : Walk a b} : Steps F p q → Steps F q r → Steps F p r
  | comp {a b c : V} {p q : Walk a b} {r s : Walk b c} :
      Steps F p q → Steps F r s → Steps F (p.comp r) (q.comp s)
  | A {a b : V} (e : a ⟶ b) : Steps F (e.toPath.comp (reverse e).toPath) .nil
  | B {a b c : V} (l : Walk a b) (r : Walk b a) (u v : Walk b c) :
      (⟨a, l.comp r⟩ : Face V) ∈ F → r.comp l = u.comp v.reverse → Steps F u v

namespace Steps

theorem erase (p : Walk a a) (h : (⟨a,p⟩ : Face V) ∈ F) : Steps F p .nil :=
  .B .nil p p .nil (by simpa using h) (by simp)

theorem cancel (p : Walk a b) : Steps F (p.comp p.reverse) .nil := by
  induction p with
  | nil => exact .refl _
  | cons p e ih =>
    change Steps F ((p.comp e.toPath).comp ((reverse e).toPath.comp p.reverse)) _
    rw [← Quiver.Path.comp_assoc, Quiver.Path.comp_assoc p]
    exact (((Steps.refl p).comp (.A e)).comp (.refl _)).trans ih

theorem cancel' (p : Walk a b) : Steps F (p.reverse.comp p) .nil := by
  simpa only [Quiver.Path.reverse_reverse] using (cancel (F := F) p.reverse)

theorem rev {p q : Walk a b} (h : Steps F p q) : Steps F p.reverse q.reverse := by
  have H := (Steps.refl p.reverse).comp (cancel (F := F) q).symm
  rw [← Quiver.Path.comp_assoc] at H
  have K := (H.trans (((Steps.refl _).comp h.symm).comp (.refl _))).trans
    ((cancel' _).comp (.refl _))
  simpa using K

theorem more {p q : Walk a b} (h : Steps F p q) {F' : List (Face V)} (inc : F ⊆ F') :
    Steps F' p q := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => exact ih.comp ih'
  | A => exact .A _
  | B l r u v mem eq => exact .B l r u v (inc mem) eq

end Steps

def related (F : List (Face V)) (a b : V) : Setoid (Walk a b) where
  r := Steps F
  iseqv := ⟨Steps.refl, Steps.symm, Steps.trans⟩

/-- Based edge paths modulo the steps, in the multiplication convention
of FundamentalGroup (right factor travelled first). -/
def Loops (F : List (Face V)) (a : V) := Quotient (related F a a)

def word (F : List (Face V)) (p : Walk a a) : Loops F a := Quotient.mk _ p

theorem word_eq {p q : Walk a a} : word F p = word F q ↔ Steps F p q :=
  Quotient.eq

instance : Group (Loops F a) where
  one := word F .nil
  mul := Quotient.lift₂ (fun p q : Walk a a => word F (q.comp p)) fun _ _ _ _ h k =>
    word_eq.mpr (Steps.comp k h)
  inv := Quotient.lift (fun p : Walk a a => word F p.reverse) fun _ _ h =>
    word_eq.mpr (Steps.rev h)
  mul_assoc := by
    rintro ⟨p⟩ ⟨q⟩ ⟨r⟩
    exact congrArg (word F) (Quiver.Path.comp_assoc r q p).symm
  mul_one := by rintro ⟨p⟩; exact congrArg (word F) (Quiver.Path.nil_comp p)
  one_mul := by rintro ⟨p⟩; rfl
  inv_mul_cancel := by rintro ⟨p⟩; exact word_eq.mpr (Steps.cancel p)

lemma word_mul (p q : Walk a a) : word F (p.comp q) = word F q * word F p := rfl
lemma word_nil : word F (.nil : Walk a a) = 1 := rfl
lemma word_inv (p : Walk a a) : word F p.reverse = (word F p)⁻¹ := rfl

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Edge

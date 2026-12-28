import Arche.Lessons.UniversalAlgebra.Malcev
import Mathlib.Algebra.Group.MinimalAxioms

/-! # Products of two algebras, and groups with further symbols

The product `A × B` of two algebras of one signature, and the signature of groups with additional
symbols of one place, used by the certificates of the lesson `alg.corners`. -/

namespace Arche.Lessons.Next.N9Corners.SharedA
open Arche.Lessons.UniversalAlgebra.Free
universe s v w x

/-! ## The product of two algebras -/
section
variable {σ : Signature.{s}}

/-- `A × B`, with the operations in each component. -/
def pair (A : Alg.{s,v} σ) (B : Alg.{s,w} σ) : Alg.{s, max v w} σ where
  carrier := A × B
  op c a := (A.op c fun i => (a i).1, B.op c fun i => (a i).2)

def fstHom (A : Alg.{s,v} σ) (B : Alg.{s,w} σ) : Hom (pair A B) A := ⟨Prod.fst, fun _ _ => rfl⟩
def sndHom (A : Alg.{s,v} σ) (B : Alg.{s,w} σ) : Hom (pair A B) B := ⟨Prod.snd, fun _ _ => rfl⟩

/-- Terms are computed in each component. -/
lemma value_pair {X : Type x} (A : Alg.{s,v} σ) (B : Alg.{s,w} σ) (a : X → pair A B) (t : Term σ X) :
    value a t = (value (fun i => (a i).1) t, value (fun i => (a i).2) t) :=
  Prod.ext ((fstHom A B).map_value a t) ((sndHom A B).map_value a t)

/-- An identity of both factors holds in the product. -/
lemma holds_pair {X : Type x} {A : Alg.{s,v} σ} {B : Alg.{s,w} σ} {t t' : Term σ X}
    (h : Holds A t t') (k : Holds B t t') : Holds (pair A B) t t' := fun a => by
  rw [value_pair, value_pair, h, k]
end

/-! ## Groups with further symbols -/

inductive GSym | mul | inv | one

/-- The symbols of groups, and a symbol with one place for each element of `I`. For `I = Empty`
this is the signature of groups. -/
def gSig (I : Type) : Signature.{0} where
  Sym := GSym ⊕ I
  places | .inl .mul => 2 | .inl .inv => 1 | .inl .one => 0 | .inr _ => 1

/-- A group with a map `r i` for each further symbol. -/
def gAlg {I : Type} (G : Type v) [Group G] (r : I → G → G) : Alg.{0,v} (gSig I) where
  carrier := G
  op
  | .inl .mul, a => (a (0 : Fin 2) * a (1 : Fin 2) : G)
  | .inl .inv, a => ((a (0 : Fin 1))⁻¹ : G)
  | .inl .one, _ => (1 : G)
  | .inr i, a => r i (a (0 : Fin 1))

instance {I : Type} (G : Type v) [g : Group G] (r : I → G → G) : Group (gAlg G r) := g

/-- A group, with the symbols of groups only. -/
def grp (G : Type v) [Group G] : Alg.{0,v} (gSig Empty) := gAlg G fun i => i.elim

instance (G : Type v) [g : Group G] : Group (grp G) := g

section
variable {I : Type} {X : Type x}

def mulT (t u : Term (gSig I) X) : Term (gSig I) X := .app (.inl .mul) ![t, u]
def invT (t : Term (gSig I) X) : Term (gSig I) X := .app (.inl .inv) ![t]
def oneT : Term (gSig I) X := .app (.inl .one) Fin.elim0
def symT (i : I) (t : Term (gSig I) X) : Term (gSig I) X := .app (.inr i) ![t]

/-- `tⁿ`. -/
def powT (t : Term (gSig I) X) : ℕ → Term (gSig I) X
  | 0 => oneT
  | n + 1 => mulT (powT t n) t

lemma value_powT (G : Type v) [Group G] (r : I → G → G) (a : X → gAlg G r)
    (t : Term (gSig I) X) (n : ℕ) :
    value a (powT t n) = value a t ^ n := by
  induction n with
  | zero => exact (pow_zero (value a t)).symm
  | succ n ih =>
    refine Eq.trans ?_ (pow_succ (value a t) n).symm
    exact congrArg (fun z : gAlg G r => z * value a t) ih

/-- The laws of groups: `(xy)z ≈ x(yz)`, `ex ≈ x`, `x⁻¹x ≈ e`. -/
def law (I : Type) : Fin 3 → Term (gSig I) ℕ × Term (gSig I) ℕ
  | 0 => (mulT (mulT (.var 0) (.var 1)) (.var 2), mulT (.var 0) (mulT (.var 1) (.var 2)))
  | 1 => (mulT oneT (.var 0), .var 0)
  | 2 => (mulT (invT (.var 0)) (.var 0), oneT)

/-- The product of two elements in an algebra with the symbols of groups. -/
def mulA (A : Alg.{0,v} (gSig I)) (x y : A) : A := A.op (.inl .mul) ![x, y]

/-- The laws of groups hold exactly in the groups with a map for each further symbol. -/
lemma laws_iff (A : Alg.{0,v} (gSig I)) :
    (∀ i, Holds A (law I i).1 (law I i).2) ↔
      ∃ (G : Type v) (_ : Group G) (r : I → G → G), A = gAlg G r := by
  constructor
  · intro h
    let m := mulA A
    let j : A → A := fun x => A.op (.inl .inv) ![x]
    let e : A := A.op (.inl .one) Fin.elim0
    have vm (a : ℕ → A) (t u : Term (gSig I) ℕ) : value a (mulT t u) = m (value a t) (value a u) :=
      congrArg (A.op (.inl .mul)) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
    have vj (a : ℕ → A) (t : Term (gSig I) ℕ) : value a (invT t) = j (value a t) :=
      congrArg (A.op (.inl .inv)) (funext (Fin.forall_fin_one.mpr rfl))
    have ve (a : ℕ → A) : value a (oneT : Term (gSig I) ℕ) = e :=
      congrArg (A.op (.inl .one)) (funext fun i => Fin.elim0 i)
    let val (x y z : A) : ℕ → A := fun | 0 => x | 1 => y | _ => z
    have h0 (x y z : A) : m (m x y) z = m x (m y z) := by
      have := h 0 (val x y z)
      simp only [law, vm] at this
      exact this
    have h1 (x : A) : m e x = x := by
      have := h 1 (val x x x)
      simp only [law, vm, ve] at this
      exact this
    have h2 (x : A) : m (j x) x = e := by
      have := h 2 (val x x x)
      simp only [law, vm, vj, ve] at this
      exact this
    let _ : Mul A.carrier := ⟨m⟩
    let _ : Inv A.carrier := ⟨j⟩
    let _ : One A.carrier := ⟨e⟩
    let g : Group A.carrier := Group.ofLeftAxioms h0 h1 h2
    refine ⟨A.carrier, g, fun i x => A.op (.inr i) ![x], ?_⟩
    have ops : A.op = (gAlg A.carrier fun i x => A.op (.inr i) ![x]).op := by
      funext c a
      match c, a with
      | .inl .mul, a => exact congrArg (A.op (.inl .mul)) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
      | .inl .inv, a => exact congrArg (A.op (.inl .inv)) (funext (Fin.forall_fin_one.mpr rfl))
      | .inl .one, a => exact congrArg (A.op (.inl .one)) (funext fun i => Fin.elim0 i)
      | .inr i, a => exact congrArg (A.op (.inr i)) (funext (Fin.forall_fin_one.mpr rfl))
    exact congrArg (Alg.mk A.carrier) ops
  · rintro ⟨G, _, r, rfl⟩ i a
    match i with
    | 0 => exact mul_assoc (G := G) _ _ _
    | 1 => exact one_mul (M := G) _
    | 2 => exact inv_mul_cancel (G := G) _

lemma laws_iff_grp (A : Alg.{0,v} (gSig Empty)) :
    (∀ i, Holds A (law Empty i).1 (law Empty i).2) ↔ ∃ (G : Type v) (_ : Group G), A = grp G := by
  rw [laws_iff]
  constructor
  · rintro ⟨G, g, r, rfl⟩
    exact ⟨G, g, congrArg (gAlg G) (funext fun i => i.elim)⟩
  · rintro ⟨G, g, rfl⟩
    exact ⟨G, g, _, rfl⟩
end
end Arche.Lessons.Next.N9Corners.SharedA

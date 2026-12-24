import Arche.Lessons.VectorBundles.Shared
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The module of the sections of a vector bundle over the ring of the continuous functions. -/

noncomputable section
open Set Topology
namespace Arche.Lessons.VectorBundles.Sections
open Shared Shared.VBundle

universe u v w
variable {K : Type*} [RCLike K] {X : Type u} [TopologicalSpace X]
variable {E : VBundle.{u, v} K X} {F : VBundle.{u, w} K X}

@[ext] lemma Sec.ext {s t : Sec E} (h : ∀ x, s.val x = t.val x) : s = t := by
  cases s; cases t; congr; exact funext h

/-- A family that is given in every frame by a continuous map of the coordinates of sections is a
section. -/
lemma cont_frames {s : ∀ x, E.Fib x}
    (h : ∀ (U : Set X) (k : ℕ) (φ : E.FrameOn U k), Continuous fun x : U => (φ.equiv x).symm (s x)) :
    Continuous fun x => (⟨x, s x⟩ : E.Total) :=
  continuous_section_of_frames fun x => by
    obtain ⟨U, hU, hx, k, ⟨φ⟩⟩ := E.exists_frame x
    exact ⟨U, hU, hx, k, φ, h U k φ⟩

lemma coord (s : Sec E) {U : Set X} {k : ℕ} (φ : E.FrameOn U k) :
    Continuous fun x : U => (φ.equiv x).symm (s.val x) :=
  (continuousOn_section_iff φ).1 s.cont.continuousOn

instance : Zero (Sec E) := ⟨⟨fun _ => 0, cont_frames fun _ _ _ => by simpa using continuous_const⟩⟩
instance : Add (Sec E) := ⟨fun s t => ⟨fun x => s.val x + t.val x, cont_frames fun _ _ φ => by
  simp only [map_add]; exact (coord s φ).add (coord t φ)⟩⟩
instance : Neg (Sec E) := ⟨fun s => ⟨fun x => -s.val x, cont_frames fun _ _ φ => by
  simp only [map_neg]; exact (coord s φ).neg⟩⟩
instance : SMul C(X, K) (Sec E) := ⟨fun a s => ⟨fun x => a x • s.val x, cont_frames fun _ _ φ => by
  simp only [map_smul]; exact (a.continuous.comp continuous_subtypeVal).smul (coord s φ)⟩⟩

@[simp] lemma zero_val (x : X) : (0 : Sec E).val x = 0 := rfl
@[simp] lemma add_val (s t : Sec E) (x : X) : (s + t).val x = s.val x + t.val x := rfl
@[simp] lemma neg_val (s : Sec E) (x : X) : (-s).val x = -s.val x := rfl
@[simp] lemma smul_val (a : C(X, K)) (s : Sec E) (x : X) : (a • s).val x = a x • s.val x := rfl

instance : AddCommGroup (Sec E) where
  add_assoc _ _ _ := Sec.ext fun _ => add_assoc _ _ _
  zero_add _ := Sec.ext fun _ => zero_add _
  add_zero _ := Sec.ext fun _ => add_zero _
  add_comm _ _ := Sec.ext fun _ => add_comm _ _
  neg_add_cancel _ := Sec.ext fun _ => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `Γ(E)` is a module over `C(X)`. -/
instance : Module C(X, K) (Sec E) where
  one_smul _ := Sec.ext fun _ => one_smul _ _
  mul_smul _ _ _ := Sec.ext fun _ => mul_smul _ _ _
  smul_zero _ := Sec.ext fun _ => smul_zero _
  smul_add _ _ _ := Sec.ext fun _ => smul_add _ _ _
  add_smul _ _ _ := Sec.ext fun _ => add_smul _ _ _
  zero_smul _ := Sec.ext fun _ => zero_smul _ _

/-- The composition of a section with a bundle map. -/
def push (f : Hom E F) : Sec E →ₗ[C(X, K)] Sec F where
  toFun s := ⟨fun x => f.lin x (s.val x), f.cont.comp s.cont⟩
  map_add' _ _ := Sec.ext fun _ => map_add _ _ _
  map_smul' _ _ := Sec.ext fun _ => map_smul _ _ _

@[simp] lemma push_val (f : Hom E F) (s : Sec E) (x : X) :
    (push f s).val x = f.lin x (s.val x) := rfl

/-- Isomorphic bundles have isomorphic modules of sections. -/
def pushIso (f : Iso E F) : Sec E ≃ₗ[C(X, K)] Sec F :=
  LinearEquiv.ofLinearMap (push f.toHom) (push f.symm.toHom)
    (LinearMap.ext fun _ => Sec.ext fun x => (f.lin x).apply_symm_apply _)
    (LinearMap.ext fun _ => Sec.ext fun x => (f.lin x).symm_apply_apply _)

@[ext] lemma Hom.ext {f g : Hom E F} (h : ∀ x e, f.lin x e = g.lin x e) : f = g := by
  cases f; cases g; congr; exact funext fun x => LinearMap.ext (h x)

end Arche.Lessons.VectorBundles.Sections

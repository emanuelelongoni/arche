import Arche.Lessons.Astra.GrpCrystalPatterns2.Shared
import Arche.Lessons.Crystals.Bieberbach

/-! Images of motion groups in arbitrary coordinates. Equality of images gives an actual isomorphism. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Frames

open Arche.Lessons.Crystals.Bieberbach
open scoped Classical
noncomputable section

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Γ Δ : Subgroup (V ≃ᵃⁱ[ℝ] V)}
variable {X : Type*}

def view (e : V ≃ X) (g : V ≃ᵃⁱ[ℝ] V) (x : X) : X := e (g (e.symm x))

def image (e : V ≃ X) (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) : Set (X → X) :=
  view e '' (Γ : Set (V ≃ᵃⁱ[ℝ] V))

lemma view_inj (e : V ≃ X) : Function.Injective (view e) := by
  intro g h he
  ext1 x
  apply e.injective
  simpa only [view, e.symm_apply_apply] using congrFun he (e x)

lemma view_mul (e : V ≃ X) (g h : V ≃ᵃⁱ[ℝ] V) :
    view e (g * h) = view e g ∘ view e h := by
  funext x
  simp only [view, Function.comp_apply, Equiv.symm_apply_apply, AffineIsometryEquiv.coe_mul]

lemma iso_of_image {e f : V ≃ X} (h : image e Γ = image f Δ) :
    Nonempty (Γ ≃* Δ) := by
  have every (g : Γ) : ∃ a : Δ, view f a = view e g := by
    have m : view e g ∈ image f Δ := h ▸ Set.mem_image_of_mem (view e) g.property
    obtain ⟨a,ma,w⟩ := m
    exact ⟨⟨a,ma⟩,w⟩
  choose i hi using every
  have bij : Function.Bijective i := by
    constructor
    · intro a b eq
      apply Subtype.ext
      apply view_inj e
      rw [← hi, ← hi, eq]
    · intro a
      have m : view f a ∈ image e Γ := h.symm ▸ Set.mem_image_of_mem (view f) a.property
      obtain ⟨g,mg,w⟩ := m
      exact ⟨⟨g,mg⟩, Subtype.ext (view_inj f ((hi ⟨g,mg⟩).trans w))⟩
  refine ⟨{ Equiv.ofBijective i bij with map_mul' := ?_ }⟩
  intro a b
  apply Subtype.ext
  apply view_inj f
  change view f (i (a*b)) = view f ((i a : V ≃ᵃⁱ[ℝ] V) * (i b : V ≃ᵃⁱ[ℝ] V))
  rw [hi, Subgroup.coe_mul, view_mul, view_mul, hi, hi]

lemma image_of_iso (e f : V ≃ X) (φ : Γ ≃* Δ)
    (w : ∀ g : Γ, view f (φ g) = view e g) : image e Γ = image f Δ := by
  ext a
  constructor
  · rintro ⟨g,m,rfl⟩
    exact ⟨φ ⟨g,m⟩,(φ ⟨g,m⟩).property,w ⟨g,m⟩⟩
  · rintro ⟨b,m,rfl⟩
    obtain ⟨g,hg⟩ := φ.surjective ⟨b,m⟩
    exact ⟨g,g.property,(w g).symm.trans (congrArg (fun a : Δ => view f a) hg)⟩

def frame (F : V ≃ₗ[ℝ] V) (c : V) : V ≃ V := F.toEquiv.trans (Equiv.addRight c)

/-- Equality of groups of functions after x ↦ F x + c. -/
def AffineConjugate (Γ Δ : Subgroup (V ≃ᵃⁱ[ℝ] V)) : Prop :=
  ∃ (F : V ≃ₗ[ℝ] V) (c : V), image (frame F c) Γ = image (Equiv.refl V) Δ

def Exact (φ : Γ ≃* Δ) (F : V ≃ₗ[ℝ] V) (s : V) : Prop :=
  ∀ (g : Γ) (y : V), (φ g : V ≃ᵃⁱ[ℝ] V) y =
    F ((g : V ≃ᵃⁱ[ℝ] V) (F.symm y - s) + s)

lemma exact_image (φ : Γ ≃* Δ) (F : V ≃ₗ[ℝ] V) (s : V)
    (h : Exact φ F s) : image (frame F (F s)) Γ = image (Equiv.refl V) Δ := by
  apply image_of_iso _ _ φ
  intro g
  funext y
  change (φ g : V ≃ᵃⁱ[ℝ] V) y = F ((g : V ≃ᵃⁱ[ℝ] V) (F.symm (y + -F s))) + F s
  rw [h, ← sub_eq_add_neg, map_sub F.symm, F.symm_apply_apply, map_add F]

lemma tr_injective {x y : V} (h : tr x = tr y) : x = y := by
  simpa using congrArg (fun g : V ≃ᵃⁱ[ℝ] V => g 0) h

lemma tr_add (v w : V) : tr v * tr w = tr (v+w) := by ext; simp [add_assoc]

lemma eq_offset {g h : V ≃ᵃⁱ[ℝ] V} (e : lin g = lin h) :
    g * h⁻¹ = tr (g 0 - h 0) := by
  apply motion_ext
  · rw [map_mul, map_inv, e, mul_inv_cancel, lin_tr]
  · rw [mul_zero', inv_zero', e, map_neg, apply_inv_self', tr_apply, add_zero, sub_eq_add_neg]

lemma same_lin {g h : V ≃ᵃⁱ[ℝ] V} (mg : g ∈ Γ) (mh : h ∈ Γ)
    (e : lin g = lin h) : g 0 - h 0 ∈ lattice Γ := by
  rw [mem_lattice, ← eq_offset e]
  exact mul_mem mg (inv_mem mh)

def pick (A : pointGroup Γ) : Γ :=
  ⟨A.property.choose, A.property.choose_spec.1⟩

@[simp] lemma pick_lin (A : pointGroup Γ) : lin (pick A : V ≃ᵃⁱ[ℝ] V) = A :=
  A.property.choose_spec.2

def part (g : Γ) : pointGroup Γ := ⟨lin (g : V ≃ᵃⁱ[ℝ] V), _, g.property, rfl⟩

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Frames

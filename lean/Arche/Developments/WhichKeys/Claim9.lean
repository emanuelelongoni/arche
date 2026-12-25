import Arche.Developments.WhichKeys.Claim2
import Mathlib.Analysis.Convex.Basic
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Arche.Developments.WhichKeys.Claim9
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Signatures Claim2

/-!
Certificate for the claim `m9` of `dev.alg.structures.homomorphisms.which-keys`, the problem "Keys
for geometry". `Convex ℝ S` is Mathlib's notion, and the certificate also says it with segments.
-/

/-- One symbol with two places for each real number `t` with `0 ≤ t ≤ 1`. -/
def segmentSig : Signature := ⟨Set.Icc (0 : ℝ) 1, fun _ => 2⟩

/-- The plane, where the key `t` sends `P` and `Q` to `(1 - t) P + t Q`. -/
noncomputable def plane : Alg segmentSig :=
  ⟨ℝ × ℝ, fun t a => ((1 - t.1) • a (0 : Fin 2) + t.1 • a (1 : Fin 2) : ℝ × ℝ)⟩

/-- The map `(x, y) ↦ (a x + b y + c, a' x + b' y + c')`. -/
def affine (a b c a' b' c' : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (a * v.1 + b * v.2 + c, a' * v.1 + b' * v.2 + c')

/-- The subalgebras of the plane are the convex sets. -/
theorem isSub_plane (S : Set (ℝ × ℝ)) : IsSub plane S ↔ Convex ℝ S := by
  refine (isSub_iff plane S).trans ?_
  constructor
  · intro h P hP Q hQ r t hr ht hrt
    have := h ⟨t, ht, by linarith⟩ ![P, Q] (Fin.forall_fin_two.mpr ⟨hP, hQ⟩)
    rwa [show r = 1 - t by linarith]
  · rintro h ⟨t, h0, h1⟩ a ha
    exact h (ha (0 : Fin 2)) (ha (1 : Fin 2)) (sub_nonneg.2 h1) h0 (sub_add_cancel 1 t)

/-- Such a map is a homomorphism. -/
theorem affine_hom (a b c a' b' c' : ℝ) :
    ∃ f : Hom plane plane, f.toFun = affine a b c a' b' c' := by
  refine ⟨⟨affine a b c a' b' c', fun t v => ?_⟩, rfl⟩
  refine Prod.ext ?_ ?_
  · change a * ((1 - t.1) * (v (0 : Fin 2)).1 + t.1 * (v (1 : Fin 2)).1) +
      b * ((1 - t.1) * (v (0 : Fin 2)).2 + t.1 * (v (1 : Fin 2)).2) + c =
      (1 - t.1) * (a * (v (0 : Fin 2)).1 + b * (v (0 : Fin 2)).2 + c) +
      t.1 * (a * (v (1 : Fin 2)).1 + b * (v (1 : Fin 2)).2 + c)
    ring
  · change a' * ((1 - t.1) * (v (0 : Fin 2)).1 + t.1 * (v (1 : Fin 2)).1) +
      b' * ((1 - t.1) * (v (0 : Fin 2)).2 + t.1 * (v (1 : Fin 2)).2) + c' =
      (1 - t.1) * (a' * (v (0 : Fin 2)).1 + b' * (v (0 : Fin 2)).2 + c') +
      t.1 * (a' * (v (1 : Fin 2)).1 + b' * (v (1 : Fin 2)).2 + c')
    ring

/-- The claim `m9`. The statements on convex sets follow from those on subalgebras and
homomorphisms. -/
theorem certificate :
    -- a subset is closed under all keys if and only if it is convex, that is, if it contains with any
    -- two points the whole segment between them
    (∀ S : Set (ℝ × ℝ), (IsSub plane S ↔ Convex ℝ S) ∧
      (IsSub plane S ↔ ∀ P ∈ S, ∀ Q ∈ S, segment ℝ P Q ⊆ S)) ∧
    -- the empty set is one of them
    IsSub plane (∅ : Set (ℝ × ℝ)) ∧
    -- every map of the form `(a x + b y + c, a' x + b' y + c')` respects all keys
    (∀ a b c a' b' c' : ℝ, ∃ f : Hom plane plane, f.toFun = affine a b c a' b' c') ∧
    -- images and inverse images of convex sets under such maps are convex
    (∀ (a b c a' b' c' : ℝ) (S : Set (ℝ × ℝ)), Convex ℝ S →
      Convex ℝ (affine a b c a' b' c' '' S) ∧ Convex ℝ (affine a b c a' b' c' ⁻¹' S)) ∧
    -- the common part of any family of convex sets is convex
    (∀ F : Set (Set (ℝ × ℝ)), (∀ S ∈ F, Convex ℝ S) → Convex ℝ (⋂₀ F)) ∧
    -- around every set there is a smallest convex set
    ∀ S : Set (ℝ × ℝ), ∃ C, IsLeast {C : Set (ℝ × ℝ) | Convex ℝ C ∧ S ⊆ C} C := by
  have inter : ∀ F : Set (Set (ℝ × ℝ)), (∀ S ∈ F, Convex ℝ S) → Convex ℝ (⋂₀ F) := by
    intro F hF
    refine (isSub_plane _).1 ((isSub_iff _ _).2 fun t a ha S hS => ?_)
    exact (isSub_iff _ _).1 ((isSub_plane S).2 (hF S hS)) t a fun i => ha i S hS
  refine ⟨fun S => ⟨isSub_plane S, (isSub_plane S).trans convex_iff_segment_subset⟩,
    (isSub_plane _).2 convex_empty, affine_hom, fun a b c a' b' c' S hS => ?_, inter, fun S => ?_⟩
  · obtain ⟨f, hf⟩ := affine_hom a b c a' b' c'
    have hS' := (isSub_iff _ _).1 ((isSub_plane S).2 hS)
    rw [← hf]
    refine ⟨(isSub_plane _).1 ((isSub_iff _ _).2 fun t v hv => ?_),
      (isSub_plane _).1 ((isSub_iff _ _).2 fun t v hv => ?_)⟩
    · choose u hu huv using hv
      refine ⟨plane.op t u, hS' t u hu, (f.map_op t u).trans ?_⟩
      exact congrArg (plane.op t) (funext huv)
    · have h := hS' t (fun i => f.toFun (v i)) hv
      rw [← f.map_op t v] at h
      exact h
  · exact ⟨⋂₀ {C | Convex ℝ C ∧ S ⊆ C}, ⟨inter _ fun C hC => hC.1, fun x hx C hC => hC.2 hx⟩,
      fun C hC x hx => hx C hC⟩

end Arche.Developments.WhichKeys.Claim9

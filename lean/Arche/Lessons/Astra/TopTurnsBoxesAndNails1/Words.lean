import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Shared

noncomputable section
namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Words
open Arche.Lessons.Loops Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.Next.N4Turns.FreeHomotopy
open Arche.Lessons.Topology.Cylinder
open scoped unitInterval
set_option autoImplicit false

/-- Keep the signs on the surviving letters. -/
def drop {N : Finset ℝ} (M : Finset ℝ) : List (N × Bool) → List (M × Bool)
  | [] => []
  | (p,b) :: w =>
    if h : p.val ∈ M then (⟨p.val,h⟩,b) :: drop M w else drop M w

lemma mk_cons {X : Type} (p : X) (b : Bool) (w : List (X × Bool)) :
    FreeGroup.mk ((p,b) :: w) =
    (if b then FreeGroup.of p else (FreeGroup.of p)⁻¹) * FreeGroup.mk w := by
  cases b <;> rfl

theorem trivial_iff {N M : Finset ℝ} {A B : Type} [Group A] [Group B]
    (e : FreeGroup N ≃* A) (d : FreeGroup M ≃* B) (inc : A →* B) (_sub : M ⊆ N)
    (keep : ∀ p : N, ∀ h : p.val ∈ M, inc (e (FreeGroup.of p)) = d (FreeGroup.of ⟨p.val,h⟩))
    (kill : ∀ p : N, p.val ∉ M → inc (e (FreeGroup.of p)) = 1)
    (w : List (N × Bool)) :
    inc (e (FreeGroup.mk w)) = 1 ↔ FreeGroup.reduce (drop M w) = [] := by
  have eq : inc (e (FreeGroup.mk w)) = d (FreeGroup.mk (drop M w)) := by
    induction w with
    | nil => simp [drop, ← FreeGroup.one_eq_mk]
    | cons l w ih =>
      obtain ⟨p,b⟩ := l
      rw [mk_cons,map_mul,map_mul,ih,drop]
      by_cases h : p.val ∈ M
      · rw [dite_eq_left h,mk_cons,map_mul]
        cases b <;> simp [keep p h]
      · rw [dite_eq_right h]
        cases b <;> simp [kill p h]
  rw [eq,← FreeGroup.toWord_mk,FreeGroup.toWord_eq_nil_iff]
  exact ⟨fun h => d.injective (h.trans (map_one d).symm),fun h => by rw [h,map_one]⟩

theorem contract {X : Type*} [TopologicalSpace X] {b : X} (α : Path b b)
    (f : C(Circle,X)) (hf : ∀ s : I, f (Lifting.e s) = α s) :
    cls α = 1 ↔ ∃ x : X, Homotopic f (ContinuousMap.const Circle x) := by
  constructor
  · intro h
    refine ⟨b, fixedEnds (β := Path.refl b) (cls_eq.mp (h.trans cls_refl.symm)) hf (fun _ => rfl)⟩
  · rintro ⟨x,h⟩
    obtain ⟨γ,hγ⟩ := ((freeHomotopy X).2.1 b x α (Path.refl x) f
      (ContinuousMap.const Circle x) hf (fun _ => rfl)).mp h
    obtain ⟨T,hT,_⟩ := BasePoint.basePoint γ γ
    apply T.injective
    rw [map_one]
    exact (hT α).trans (congrArg FundamentalGroup.fromPath hγ.symm)

end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Words

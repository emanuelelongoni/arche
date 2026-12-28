import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Clear
import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Cut
import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Lap
import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Cross

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Spell
noncomputable section

open Set Metric
open scoped unitInterval
open Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.Loops.BasePoint
open Shared
variable {E F : Set ℂ} {N M : Finset ℝ} {r : ℝ}

open MulOpposite
open Arche.Lessons.SurfaceWords.PathValues

/-- A signed letter records the sides just before and just after the crossing.
We use the opposite group because Mathlib composes the last path on the left. -/
def letter (D : Setup E N r) (b : space E N) (hb : b.val.im < 0) (γ : Path b b)
    (t : I) (g : (FundamentalGroup (space E N) b)ᵐᵒᵖ) : Prop :=
  ∃ p : N, (γ t).val.re = p.val ∧ 0 < (γ t).val.im ∧
    (((∃ a : I, a < t ∧ ∀ s ∈ Ioo a t, (γ s).val.re < p.val) ∧
      (∃ a : I, t < a ∧ ∀ s ∈ Ioo t a, p.val < (γ s).val.re) ∧ g = op (gen D b hb p)) ∨
     ((∃ a : I, a < t ∧ ∀ s ∈ Ioo a t, p.val < (γ s).val.re) ∧
      (∃ a : I, t < a ∧ ∀ s ∈ Ioo t a, (γ s).val.re < p.val) ∧ g = (op (gen D b hb p))⁻¹))

lemma whole {X : Type} [TopologicalSpace X] {G : Type} [Group G]
    (Φ : Val X G) {b : X} (γ : Path b b) : Φ.val (γ.subpath 0 1) = Φ.val γ := by
  apply Φ.congr
  intro t
  rw [Path.subpath_zero_one]
  rfl

/-- top.turns.spell-a-cord.proof. A time is outside clear exactly when the cord
meets an upward ray, since the nail itself is absent. -/
theorem certificate (D : Setup E N r) (b : space E N) (hb : b.val.im < 0)
    (γ : Path b b) (ts : List I) (label : I → (FundamentalGroup (space E N) b)ᵐᵒᵖ)
    (sorted : ts.Pairwise (· < ·)) (hits : ∀ t, γ t ∉ clear E N ↔ t ∈ ts)
    (signs : ∀ t ∈ ts, letter D b hb γ t (label t)) :
    op (cls γ) = (ts.map label).prod ∧ (ts = [] → γ.Homotopic (Path.refl b)) := by
  obtain ⟨Φ,loops,safe⟩ := Clear.values D b hb
  have eq : op (cls γ) = (ts.map label).prod := by
    rw [← loops γ]
    apply Cut.spell (clear E N) γ Φ ts label (fun _ _ _ => hb) sorted hits (safe γ)
    intro u t v hu hv ht only
    have away : ∀ s ∈ Icc u v, s ≠ t → γ s ∈ clear E N := by
      intro s hs ne
      exact by_contra fun h => ne (only s ((hits s).mp h) hs)
    obtain ⟨p,hx,hy,dir⟩ := signs t ht
    obtain ⟨t',hc⟩ := Lap.up D p
    have cross : Cross.Up D p (lap D p) 0 t' 1 := hc
    have e : Φ.val ((lap D p).subpath 0 1) = op (gen D b hb p) := by
      rw [whole,gen,← loops]
      have h := safe (leg D hb (bottom D p)) (fun s _ _ _ => (leg_lower D hb (bottom D p) s).2)
      unfold gamma
      dsimp only
      rw [Φ.trans,Φ.trans,Φ.symm,h,inv_one,mul_one,one_mul]
    rcases dir with ⟨l,w,f⟩ | ⟨l,w,f⟩
    · have h : Cross.Up D p γ u t v := ⟨hu,hv,hx,hy,away,l,w⟩
      rw [Cross.compareUp D Φ safe p h cross,e,f]
    · have h : Cross.Down D p γ u t v := ⟨hu,hv,hx,hy,away,l,w⟩
      rw [Cross.compareDown D Φ safe p h cross,e,f]
  refine ⟨eq,fun nil => cls_eq.mp ?_⟩
  apply op_injective
  rw [eq,nil,cls_refl]
  rfl


end
end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Spell

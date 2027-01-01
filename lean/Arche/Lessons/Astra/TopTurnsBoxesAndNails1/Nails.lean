import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Induct
import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Remove
import Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Words

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Nails
noncomputable section

open Set Metric
open scoped unitInterval
open Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.Loops.BasePoint
open Shared
variable {E F : Set ℂ} {N M : Finset ℝ} {r : ℝ}

open MulOpposite Induct Arche.Lessons.Loops Arche.Lessons.Topology.Cylinder
open Arche.Lessons.Next.N4Turns.FreeHomotopy

theorem setup (s : Strip E) (hr : 0 < r) (inside : ∀ p ∈ N, closedBall (p:ℂ) r ⊆ E)
    (disj : ∀ p ∈ N, ∀ q ∈ N, p ≠ q → Disjoint (closedBall (p:ℂ) r) (closedBall (q:ℂ) r)) :
    Setup E N r := by
  refine ⟨s,hr,inside,fun p hp q hq h => ?_⟩
  by_contra! h'
  have no := Set.disjoint_left.mp (disj p hp q hq h.ne)
  refine @no (((p+q)/2:ℝ):ℂ) ?_ ?_
  all_goals
    rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith

theorem certificate (D : Setup E N r) (b : space E N) (hb : b.val.im < 0) :
    (∀ p : N, basis D b hb (FreeGroup.of p) = op (gen D b hb p)) ∧
    (∀ α : Path b b, ∃ w : List (N × Bool), basis D b hb (FreeGroup.mk w) = op (cls α)) ∧
    (∀ w v : List (N × Bool), basis D b hb (FreeGroup.mk w) = basis D b hb (FreeGroup.mk v) ↔
      FreeGroup.reduce w = FreeGroup.reduce v) ∧
    ∀ (M : Finset ℝ) (sub : M ⊆ N),
      let i := Glue.incl (Remove.subset E sub)
      (∀ p : N, p.val ∉ M → FundamentalGroup.map i b (gen D b hb p) = 1) ∧
      (∀ p : N, ∀ hp : p.val ∈ M, FundamentalGroup.map i b (gen D b hb p) =
        gen (Remove.smaller D sub) (i b) hb ⟨p.val,hp⟩) ∧
      ∀ (α : Path b b) (w : List (N × Bool)), basis D b hb (FreeGroup.mk w) = op (cls α) →
        let β := α.map i.continuous
        (β.Homotopic (Path.refl _) ↔ FreeGroup.reduce (Words.drop M w) = []) ∧
        (∃! f : C(Circle,space E M), ∀ t : I, f (Lifting.e t) = β t) ∧
        ∀ f : C(Circle,space E M), (∀ t : I, f (Lifting.e t) = β t) →
          ((∃ x : space E M, Homotopic f (ContinuousMap.const Circle x)) ↔
            FreeGroup.reduce (Words.drop M w) = []) := by
  refine ⟨basis_letter D b hb, ?_, ?_, ?_⟩
  · intro α
    refine ⟨((basis D b hb).symm (op (cls α))).toWord, ?_⟩
    rw [FreeGroup.mk_toWord,MulEquiv.apply_symm_apply]
  · intro w v
    rw [(basis D b hb).injective.eq_iff,← FreeGroup.toWord_inj,
      FreeGroup.toWord_mk,FreeGroup.toWord_mk]
  intro M sub i
  refine ⟨Remove.kill D sub b hb,Remove.keep D sub b hb,?_⟩
  intro α w hw β
  have test : cls β = 1 ↔ FreeGroup.reduce (Words.drop M w) = [] := by
    have h := Words.trivial_iff (basis D b hb) (basis (Remove.smaller D sub) (i b) hb)
      (FundamentalGroup.map i b).op sub
      (by intro p hp
          rw [basis_letter]
          exact (congrArg op (Remove.keep D sub b hb p hp)).trans
            (basis_letter (Remove.smaller D sub) (i b) hb ⟨p.val,hp⟩).symm)
      (by intro p hp; rw [basis_letter]; exact congrArg op (Remove.kill D sub b hb p hp)) w
    rw [hw] at h
    change op (cls β) = op 1 ↔ _ at h
    exact op_injective.eq_iff.symm.trans h
  refine ⟨?_,circleMap β,fun f hf => (Words.contract β f hf).symm.trans test⟩
  rw [← cls_eq,cls_refl,test]


end
end Arche.Lessons.Astra.TopTurnsBoxesAndNails1.Nails

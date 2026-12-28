import Arche.Lessons.Simplicial.MayerVietoris
import Arche.Lessons.Simplicial.Components
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes2.Ring
open Arche.Lessons.Simplicial Chains Boundary Components MayerVietoris
noncomputable section
variable {V : Type} [Finite V] [LinearOrder V]

def point {K : Complex V} (p : Vertex K) : Z ℤ K false 1 :=
  ⟨vtx ℤ p.val, by
    have h := gen ℤ (K := K) (l := [p.val]) (by simpa using p.property)
    exact ⟨by simpa [word] using h,by simp [diff]⟩⟩

def arc (x : ℕ → V) (n : ℕ) : E ℤ V :=
  ∑ i ∈ Finset.range n, word ℤ [x i,x (i+1)]

theorem certificate (A D : Complex V)
    (isolated : ∀ u v, ¬ edge (meet A D) u v)
    (p q : Vertex (meet A D)) (ne : p ≠ q)
    (x : ℕ → V) (n : ℕ) (hp : x 0 = p.val) (hq : x n = q.val)
    (z : Z ℤ (union A D) false 2) (b : E ℤ V)
    (ha : arc x n ∈ C ℤ A 2) (hb : b ∈ C ℤ D 2) (split : arc x n + b = z.val) :
    (connection ℤ A D false 1).choose (cls z) = cls (point q) - cls (point p) ∧
    cls (point q) - cls (point p) ≠ 0 ∧
    cls (point q) - cls (point p) ≠ cls (point p) + cls (point q) ∧
    cls (point q) - cls (point p) ≠ cls (point p) := by
  classical
  have bd : diff ℤ false 2 (arc x n) = vtx ℤ q.val - vtx ℤ p.val := by
    unfold arc
    rw [map_sum]
    simp_rw [edgeDiff]
    rw [Finset.sum_range_sub (fun i => vtx ℤ (x i)),hp,hq]
  let K := meet A D
  have bot : B ℤ K false 1 = ⊥ := by
    rw [← edgeImage]
    have h : edges ℤ (edge K) = ⊥ := by
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro _ ⟨i,j,hij,_⟩
      exact (isolated i j hij).elim
    rw [h,Submodule.map_bot]
  have inj : Function.Injective (fun t : Z ℤ K false 1 => cls t) := by
    intro s t h
    have g := (same s t).mp h
    rw [bot,Submodule.mem_bot,sub_eq_zero] at g
    exact Subtype.ext g
  let a : Vertex K →₀ ℤ := Finsupp.single p 1
  let c : Vertex K →₀ ℤ := Finsupp.single q 1
  have ep : (point p).val = coords ℤ K a := by simp [point,a,coords]
  have eq : (point q).val = coords ℤ K c := by simp [point,c,coords]
  change (connection ℤ A D false 1).choose (cls z) = cls (point q - point p) ∧
    cls (point q - point p) ≠ cls (0 : Z ℤ K false 1) ∧
    cls (point q - point p) ≠ cls (point p + point q) ∧
    cls (point q - point p) ≠ cls (point p)
  refine ⟨((connection ℤ A D false 1).choose_spec z ha hb split).trans
    (congrArg cls (Subtype.ext bd)),?_,?_,?_⟩
  all_goals
    intro h
    have t := congrArg Subtype.val (inj h)
    simp only [Submodule.coe_sub,Submodule.coe_zero,Submodule.coe_add,ep,eq,
      ← map_sub,← map_add] at t
    try rw [← map_zero (coords ℤ K)] at t
    have bad := DFunLike.congr_fun (coordInj ℤ K t) p
    norm_num [a,c,Finsupp.single_apply,ne,Ne.symm ne] at bad

end
end Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes2.Ring

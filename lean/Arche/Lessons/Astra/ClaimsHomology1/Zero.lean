import Arche.Lessons.Astra.ClaimsHomology1.Shared

namespace Arche.Lessons.Astra.ClaimsHomology1.Zero

open Arche.Lessons.Singular
open Pairs Chains Shared

/-- Collapse all vertices equivalent modulo boundaries to one representative
per class. The collapsed chain has ordinary integer coefficients. -/
theorem halve {U : Set Space3} {z : Chain ℤ Space3 1} (hz : z ∈ region ℤ U 1)
    (h : Fills U (z+z)) : Fills U z := by
  let B := (region ℤ U 2).map (bd ℤ Space3 1)
  let point (x : C(Δ 1,Space3)) : Chain ℤ Space3 1 := Finsupp.single x 1
  let s : Setoid C(Δ 1,Space3) :=
    ⟨fun x y => point x - point y ∈ B, by
      refine ⟨fun x => ?_, fun {x y} hxy => ?_, fun {x y w} hxy hyw => ?_⟩
      · simp
      · simpa only [neg_sub] using B.neg_mem hxy
      · simpa only [sub_add_sub_cancel] using B.add_mem hxy hyw⟩
  let rep (x : C(Δ 1,Space3)) := (Quotient.mk s x).out
  let P := Finsupp.lmapDomain ℤ ℤ rep
  have move (x) : P (point x) = point (rep x) := by simp [P,point]
  have diff : P z - z ∈ B := by
    refine supported_into (f := P - LinearMap.id) (S := B) (fun x _ => ?_) z hz
    change P (point x) - point x ∈ B
    rw [move]
    exact Quotient.mk_out (s := s) x
  have kills (a : Chain ℤ Space3 2) (ha : a ∈ region ℤ U 2) :
      P (bd ℤ Space3 1 a) = 0 := by
    refine (Submodule.mem_bot ℤ).mp (supported_into (f := P ∘ₗ bd ℤ Space3 1) (S := ⊥)
      (fun σ hσ => ?_) a ha)
    have edge : bd ℤ Space3 1 (Finsupp.single σ 1) =
        point (σ.comp (face 0)) - point (σ.comp (face 1)) := by
      simp [bd_single, Fin.sum_univ_two, point, sub_eq_add_neg]
    have same : rep (σ.comp (face 0)) = rep (σ.comp (face 1)) := by
      apply congrArg Quotient.out
      exact Quotient.sound (s := s) ⟨Finsupp.single σ 1,
        Finsupp.single_mem_supported ℤ _ hσ, edge⟩
    rw [Submodule.mem_bot, LinearMap.comp_apply, edge, map_sub, move, move, same, sub_self]
  obtain ⟨a,ha,e⟩ := h
  have hp := kills a ha
  rw [e,map_add] at hp
  have pz : P z = 0 := by
    ext x
    have := DFunLike.congr_fun hp x
    simp only [add_apply,zero_apply] at this ⊢
    omega
  rw [pz,zero_sub] at diff
  exact B.neg_mem_iff.mp diff

end Arche.Lessons.Astra.ClaimsHomology1.Zero

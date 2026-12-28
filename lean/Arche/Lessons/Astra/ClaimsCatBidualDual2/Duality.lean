import Mathlib
open Module Function
namespace Arche.Lessons.Astra.ClaimsCatBidualDual2.Duality

theorem hill :
    2*(1:ℝ)+2 = 4 ∧
    (∀ x y : ℝ, x^2+y^2 = 5 → 2*x+y ≤ 5 ∧ (2*x+y = 5 ↔ x = 2 ∧ y = 1)) ∧
    (2:ℝ)^2 + 1^2 = 5 ∧
    (∀ x y : ℝ, 2*x+y = (fun p : ℝ × ℝ => p.1+p.2) (2*x,y)) ∧
    (((2*(2:ℝ),1) : ℝ × ℝ) = (4,1)) ∧
    ∃ x y : ℝ, x+y = 0 ∧ 4*x+1*y ≠ 0 := by
  refine ⟨by norm_num,?_,by norm_num,fun _ _ => rfl,by norm_num,1,-1,by norm_num,by norm_num⟩
  intro x y h
  have s := sq_nonneg (x-2)
  have t := sq_nonneg (y-1)
  exact ⟨by nlinarith,fun e => ⟨by nlinarith,by nlinarith⟩,by rintro ⟨rfl,rfl⟩; norm_num⟩

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem pairing [FiniteDimensional K V] [FiniteDimensional K W]
    (B : W →ₗ[K] V →ₗ[K] K)
    (l : ∀ w, (∀ v, B w v = 0) → w = 0) (r : ∀ v, (∀ w, B w v = 0) → v = 0) :
    Bijective B ∧ Bijective B.flip ∧ finrank K V = finrank K W := by
  have i : Injective B := by
    intro x y h
    apply sub_eq_zero.mp
    exact l _ (fun v => by simp [h])
  have j : Injective B.flip := by
    intro x y h
    apply sub_eq_zero.mp
    exact r _ (fun w => by rw [← LinearMap.flip_apply,map_sub,h,sub_self]; rfl)
  have v : finrank K (V →ₗ[K] K) = finrank K V := Subspace.dual_finrank_eq
  have w : finrank K (W →ₗ[K] K) = finrank K W := Subspace.dual_finrank_eq
  have e := le_antisymm ((LinearMap.finrank_le_finrank_of_injective j).trans w.le)
    ((LinearMap.finrank_le_finrank_of_injective i).trans v.le)
  exact ⟨⟨i,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (e.symm.trans v.symm)).mp i⟩,
    ⟨j,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (e.trans w.symm)).mp j⟩,e⟩

theorem vanish (f g : V →ₗ[K] K) (h : ∀ v, f v * g v = 0) : f = 0 ∨ g = 0 := by
  by_contra! bad
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp bad.1
  obtain ⟨y,hy⟩ := DFunLike.ne_iff.mp bad.2
  change f x ≠ 0 at hx
  change g y ≠ 0 at hy
  have p := (mul_eq_zero.mp (h x)).resolve_left hx
  have q := (mul_eq_zero.mp (h y)).resolve_right hy
  simpa [map_add,p,q,hx,hy] using h (x+y)

def sep (z : Fin 3 → K) := z 0 - z 1 - z 2

theorem outside (k : Type*) [Field k] :
    sep ![(1:k),1,0] = 0 ∧ sep ![(1:k),0,1] = 0 ∧ sep ![(3:k),1,1] = 1 ∧
    ¬ ∃ a b : k, a • ![(1:k),1,0] + b • ![(1:k),0,1] = ![(3:k),1,1] := by
  refine ⟨by simp [sep],by simp [sep],by simp [sep]; ring,?_⟩
  rintro ⟨a,b,e⟩
  have h := congrArg sep e
  simp [sep] at h
  apply one_ne_zero (α := k)
  linear_combination -h

theorem both : (type_of% (outside ℚ)) ∧ (type_of% (outside ℝ)) :=
  ⟨outside ℚ,outside ℝ⟩
end Arche.Lessons.Astra.ClaimsCatBidualDual2.Duality

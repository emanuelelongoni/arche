import Mathlib
namespace Arche.Lessons.Astra.ClaimsCatBidualDual1.Plane

theorem slope (a b : ℝ) :
    (a * 1 + b * 1 = 5 ∧ a * 1 + b * (-1) = 1) ↔
    a = 3 ∧ b = 2 ∧ a * 2 + b * (-3) = 0 := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,_⟩
    norm_num

theorem printRow (a b : ℝ) :
    (∀ x y : ℝ, 6*x + 10*y = a*(2*x) + b*(5*y)) ↔ a = 3 ∧ b = 2 := by
  constructor
  · intro h
    exact ⟨by linarith [h 1 0],by linarith [h 0 1]⟩
  · rintro ⟨rfl,rfl⟩ x y
    ring

theorem newBasis {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Module.Basis (Fin 2) ℝ V)
    (f : Module.Dual ℝ V) (h₁ : f (b 0) = 2) (h₂ : f (b 1) = 3) :
    let v := b 0 + b 1
    f v = 5 ∧ f (b 1) = 3 ∧ (∀ a c : ℝ, a • v + c • b 1 = v ↔ a = 1 ∧ c = 0) ∧
    (∀ w : V, ∃ a c : ℝ, a • v + c • b 1 = w) := by
  dsimp only
  refine ⟨by rw [map_add,h₁,h₂]; norm_num,h₂,fun a c => ?_,fun w => ?_⟩
  · constructor
    · intro h
      have h0 := congrArg (b.coord 0) h
      have h1 := congrArg (b.coord 1) h
      simp [Module.Basis.coord_apply,Module.Basis.repr_self] at h0 h1
      exact ⟨h0,by linarith⟩
    · rintro ⟨rfl,rfl⟩
      simp
  · refine ⟨b.repr w 0,b.repr w 1 - b.repr w 0,?_⟩
    have h := b.sum_repr w
    rw [Fin.sum_univ_two] at h
    rw [smul_add,sub_smul,← h]
    simp

end Arche.Lessons.Astra.ClaimsCatBidualDual1.Plane

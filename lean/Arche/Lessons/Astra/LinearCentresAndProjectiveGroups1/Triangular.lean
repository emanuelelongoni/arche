import Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Entries
import Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Shared

namespace Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Triangular
open Matrix Shared
variable {F : Type*} [Field F] {n : ℕ}

lemma polynomial {i j : Fin n} (ne : i ≠ j) (c t : F) :
    (t • (1 : Matrix (Fin n) (Fin n) F) - c • transvection i j 1).det = (t-c)^n := by
  let M := t • (1 : Matrix (Fin n) (Fin n) F) - c • transvection i j 1
  have off (a b : Fin n) (ab : a ≠ b) (other : ¬ (i = a ∧ j = b)) : M a b = 0 := by
    simp [M,transvection,ab,other]
  have diag (a : Fin n) : M a a = t-c := by
    have other : ¬ (i = a ∧ j = a) := fun h => ne (h.1.trans h.2.symm)
    simp [M,transvection,other]
  have e : M.det = ∏ a, M a a := by
    rcases ne.lt_or_gt with h|h
    · apply det_of_isUpperTriangular
      intro a b hab
      change b < a at hab
      exact off a b hab.ne' (by omega)
    · apply det_of_isLowerTriangular
      intro a b hab
      change a < b at hab
      exact off a b hab.ne (by omega)
  change M.det = _
  simp [e,diag]

lemma star (hn : 2 ≤ n) (g : Gen F n)
    (h : ∀ s : Spec F n, ∃ c : Fˣ, g.val * s.val = c.val • (s.val * g.val)) :
    ∃ c : Fˣ, g.val = c.val • 1 := by
  have comm (i j : Fin n) (ne : i ≠ j) :
      g.val * transvection i j 1 = transvection i j 1 * g.val := by
    let x := transvection i j (1 : F)
    obtain ⟨c,hc⟩ := h ⟨x,det_transvection_of_ne i j ne 1⟩
    change g.val * x = c.val • (x * g.val) at hc
    have eq (t : F) : (t-1)^n = (t-c.val)^n := by
      have m : g.val * (t • 1 - (1:F) • x) = (t • 1 - c.val • x) * g.val := by
        rw [one_smul,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
          Matrix.one_mul, Matrix.mul_one,hc]
      have d := congrArg Matrix.det m
      rw [det_mul,det_mul,mul_comm _ (det g.val)] at d
      rw [← polynomial ne 1 t,← polynomial ne c.val t]
      exact mul_left_cancel₀ (GeneralLinearGroup.det_ne_zero g) d
    have one : (1:F) - c.val = 0 := by
      have a := eq 1
      rw [sub_self,zero_pow (by omega)] at a
      exact eq_zero_of_pow_eq_zero a.symm
    rw [← sub_eq_zero.mp one,one_smul] at hc
    exact hc
  obtain ⟨c,e⟩ := Entries.scalar hn g.val comm
  have nz : c ≠ 0 := by
    intro hz
    have d := GeneralLinearGroup.det_ne_zero g
    rw [e,det_smul,Fintype.card_fin,hz,zero_pow (by omega),zero_mul] at d
    exact d rfl
  exact ⟨Units.mk0 c nz,e⟩

theorem certificate (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) : Result F n :=
  finish hn (fun h => star h)

end Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Triangular

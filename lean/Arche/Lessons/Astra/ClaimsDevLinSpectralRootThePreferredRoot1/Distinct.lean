import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSpectralRootThePreferredRoot1.Distinct

open Matrix Real

private lemma roots (x : ℝ) (hx : 0 ≤ x) :
    {t : ℝ | t^2 = x}.ncard = if x = 0 then 1 else 2 := by
  have e : {t : ℝ | t^2 = x} = {√x, -√x} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact (show t^2 = x ↔ t^2 = (√x)^2 by rw [sq_sqrt hx]).trans sq_eq_sq_iff_eq_or_eq_neg
  rw [e]
  split
  · subst x; simp
  · rename_i ne
    exact Set.ncard_pair (by linarith [sqrt_pos.mpr (hx.lt_of_ne (Ne.symm ne))])

theorem counts (l m : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m) (hne : l ≠ m) :
    let S := {R : Matrix (Fin 2) (Fin 2) ℝ | R.IsSymm ∧ R^2 = Matrix.diagonal ![l,m]}
    (l ≠ 0 → m ≠ 0 → S.ncard = 4) ∧ (l = 0 ∨ m = 0 → S.ncard = 2) := by
  intro S
  let D (p : ℝ × ℝ) := Matrix.diagonal ![p.1,p.2]
  have inj : Function.Injective D := by
    intro p q e
    exact Prod.ext (by simpa [D] using congrArg (fun R => R 0 0) e)
      (by simpa [D] using congrArg (fun R => R 1 1) e)
  have eq : S = D '' ({x : ℝ | x^2 = l} ×ˢ {y : ℝ | y^2 = m}) := by
    ext R
    constructor
    · rintro ⟨sym, sq⟩
      have comm : Matrix.diagonal ![l,m] * R = R * Matrix.diagonal ![l,m] := by
        rw [← sq, pow_two, mul_assoc]
      have e := congrArg (fun M => M 0 1) comm
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal] at e
      have z : R 0 1 = 0 := (mul_eq_zero.mp (show (l-m)*R 0 1 = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr hne)
      have w : R 1 0 = 0 := (show R 1 0 = R 0 1 from congrArg (fun M => M 0 1) sym).trans z
      refine ⟨(R 0 0,R 1 1), ⟨?_,?_⟩,?_⟩
      · simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_two, z] using congrArg (fun M => M 0 0) sq
      · simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_two, z] using congrArg (fun M => M 1 1) sq
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [D, z,w]
    · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩,rfl⟩
      change x^2 = l at hx
      change y^2 = m at hy
      refine ⟨by simp [Matrix.IsSymm,D], ?_⟩
      unfold D
      rw [Matrix.diagonal_pow]
      congr 1
      funext i
      fin_cases i <;> simp [hx,hy]
  rw [eq, inj.injOn.ncard_image, Set.ncard_prod, roots l hl, roots m hm]
  constructor
  · exact fun a b => by simp [a,b]
  · rintro (rfl|rfl)
    · simp [hne.symm]
    · simp [hne]

end Arche.Lessons.Astra.ClaimsDevLinSpectralRootThePreferredRoot1.Distinct

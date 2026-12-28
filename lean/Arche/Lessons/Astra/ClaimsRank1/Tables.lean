import Mathlib

namespace Arche.Lessons.Astra.ClaimsRank1.Tables
noncomputable section

open Matrix
theorem balanced {K I J : Type*} [Field K] (A : Matrix I J K) :
    (∃ (u : I → K) (v : J → K), ∀ i j, A i j = u i * v j) ↔
    ∀ i k j l, A i j * A k l = A i l * A k j := by
  constructor
  · rintro ⟨u,v,e⟩ i k j l
    simp_rw [e]; ring
  intro h
  by_cases z : ∀ i j, A i j = 0
  · exact ⟨0,0,by simp [z]⟩
  push Not at z
  obtain ⟨p,q,hq⟩ := z
  refine ⟨fun i => A i q / A p q,A p,fun i j => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hq,h]

theorem strassen {R : Type*} [Ring R] (a b c d e f g h : R) :
    let p₁ := a * (f - h)
    let p₂ := (a + b) * h
    let p₃ := (c + d) * e
    let p₄ := d * (g - e)
    let p₅ := (a + d) * (e + h)
    let p₆ := (b - d) * (g + h)
    let p₇ := (a - c) * (e + f)
    !![a,b;c,d] * !![e,f;g,h] =
      !![p₅+p₄-p₂+p₆,p₁+p₂;p₃+p₄,p₅+p₁-p₃-p₇] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> noncomm_ring

end
end Arche.Lessons.Astra.ClaimsRank1.Tables

import Arche.Lessons.Astra.LevelsAboveTreatises.CountsLine

namespace Arche.Lessons.Astra.LevelsAboveTreatises.CountsFork

open Arche.Lessons.Quivers Arche.Lessons.Quivers.Graphs Finset
noncomputable section

open CountsPoints CountsLine

variable {l : ℕ}

def arrows (x : Values 1 l) : Fin (l+3) → ℤ :=
  Fin.cons (line x 0 1 - line x 1 1)
    (Fin.cons (line x 0 1 + line x 1 1 - x none) (steps x))

lemma identity (x : Values 1 l) :
    ∑ i, arrows x i ^ 2 = 2 * form (starG ![1,1,l]) x := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [arrows,Fin.cons_zero,Fin.cons_succ,squareSteps,form_star,
    Fin.sum_univ_three, show ![1,1,l] 0 = 1 by rfl, show ![1,1,l] 1 = 1 by rfl,
    show ![1,1,l] 2 = l by rfl, sum_range_one, zero_add]
  simp only [show line x 0 0 = x none by rfl,show line x 1 0 = x none by rfl]
  ring

lemma even (x : Values 1 l) : ∑ i, arrows x i = 2 * line x 0 1 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [arrows,Fin.cons_zero,Fin.cons_succ,total]
  ring

lemma onto (y : Fin (l+3) → ℤ) (k : ℤ) (hk : ∑ i, y i = 2*k) :
    ∃ x, arrows x = y := by
  let d : Fin (l+1) → ℤ := fun i => y i.succ.succ
  let x := fromSteps 1 k (k-y 0) d
  have hd : steps x = d := recover _ _ _ _
  have hu : line x 0 1 = k := rfl
  have hv : line x 1 1 = k-y 0 := rfl
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,
    show (fun i : Fin (l+1) => y i.succ.succ) = d from rfl, ← hd, total] at hk
  refine ⟨x,?_⟩
  funext i
  cases i using Fin.cases with
  | zero => rw [arrows,Fin.cons_zero,hu,hv]; ring
  | succ i =>
    cases i using Fin.cases with
    | zero => rw [arrows,Fin.cons_succ,Fin.cons_zero,hu,hv]; linarith
    | succ i => rw [arrows,Fin.cons_succ,Fin.cons_succ,hd]

lemma parity {n : ℕ} (y : Point n false) : ∃ k : ℤ, ∑ i, y.val i = 2*k := by
  obtain ⟨⟨s,p⟩,rfl⟩ := make_bij.2 y
  change ∃ k : ℤ, ∑ i, put s p i = 2*k
  rw [sumPair s _ (fun i hi => not_ne_iff.mp (mt (support s p i).mp hi)),first,second]
  unfold sign
  split_ifs
  · exact ⟨1,by norm_num⟩
  · exact ⟨0,by norm_num⟩
  · exact ⟨0,by norm_num⟩
  · exact ⟨-1,by norm_num⟩

lemma inj : Function.Injective (arrows (l:=l)) := by
  intro x y he
  have hd : steps x = steps y := by
    funext i
    simpa [arrows] using congrFun he i.succ.succ
  have ha := congrFun he 0
  have hb := congrFun he (Fin.succ 0)
  simp only [arrows,Fin.cons_zero,Fin.cons_succ] at ha hb
  have hc : x none = y none := by rw [← total x,← total y,hd]
  exact CountsLine.unique (by decide) hd (by linarith) (by linarith)

theorem fork (r : ℕ) (hr : 1 ≤ r) :
    (∀ x : Option (Arm ![1,1,r-1]) → ℤ, x ≠ 0 → 0 < form (tri 2 2 r) x) ∧
    Nat.card {x : Option (Arm ![1,1,r-1]) → ℤ // form (tri 2 2 r) x = 1} =
      2 * ((r+2)*(r+1)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have sur (y : Point (l+3) false) : ∃ x, arrows x = y.val := by
    obtain ⟨k,hk⟩ := parity y
    exact onto y.val k hk
  have t := transfer false (form (starG ![1,1,l])) arrows identity
    (by intro x h; contradiction) inj sur (by simp [form])
  refine ⟨t.1,t.2.trans ?_⟩
  have hdiv : 2 ∣ (l+3)*(l+2) := by
    rcases Nat.even_or_odd (l+2) with ⟨k,hk⟩|⟨k,hk⟩
    · exact dvd_mul_of_dvd_right ⟨k,by omega⟩ _
    · exact dvd_mul_of_dvd_left ⟨k+1,by omega⟩ _
  rw [Nat.choose_two_right, show l+3-1 = l+2 by omega, show (if false then 2 else 4) = 2*2 by rfl,
    ← mul_assoc, Nat.div_mul_cancel hdiv,Nat.succ_eq_add_one]
  ring

end
end Arche.Lessons.Astra.LevelsAboveTreatises.CountsFork

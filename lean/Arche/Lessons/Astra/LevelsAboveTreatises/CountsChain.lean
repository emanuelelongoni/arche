import Arche.Lessons.Astra.LevelsAboveTreatises.CountsLine

namespace Arche.Lessons.Astra.LevelsAboveTreatises.CountsChain

open Arche.Lessons.Quivers Arche.Lessons.Quivers.Graphs Finset
noncomputable section

open CountsPoints CountsLine

variable {l : ℕ}

def differences (x : Values 0 l) : Fin (l+2) → ℤ :=
  Fin.cons (-x none) (steps x)

lemma identity (x : Values 0 l) :
    ∑ i, differences x i ^ 2 = 2 * form (starG ![0,0,l]) x := by
  rw [Fin.sum_univ_succ]
  simp only [differences, Fin.cons_zero, Fin.cons_succ, squareSteps, form_star,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    range_zero,sum_empty]
  change _ = 2 * (_ + (_ + ∑ i ∈ range l, (line x 2 (i+1)^2 - line x 2 i * line x 2 (i+1))))
  ring

lemma lift (y : Point (l+2) true) : ∃ x, differences x = y.val := by
  let d : Fin (l+1) → ℤ := fun i => y.val i.succ
  let x := fromSteps 0 0 0 d
  have hd : steps x = d := recover _ _ _ _
  have h := y.property.2 rfl
  rw [Fin.sum_univ_succ, show (fun i : Fin (l+1) => y.val i.succ) = d from rfl, ← hd, total] at h
  refine ⟨x,?_⟩
  funext i
  cases i using Fin.cases with
  | zero => rw [differences,Fin.cons_zero]; linarith
  | succ i => rw [differences,Fin.cons_succ,hd]

theorem arm (l : ℕ) :
    (∀ x : Values 0 l, x ≠ 0 → 0 < form (starG ![0,0,l]) x) ∧
    Nat.card {x : Values 0 l // form (starG ![0,0,l]) x = 1} = (l+2).choose 2 * 2 := by
  apply transfer true _ differences identity _ _ lift
  · simp [form]
  · intro x _
    rw [Fin.sum_univ_succ]
    simp [differences,total]
  · intro x y he
    have hd : steps x = steps y := by
      funext i
      simpa [differences] using congrFun he i.succ
    exact CountsLine.unique (by decide) hd (by simp [line]) (by simp [line])

theorem chain (n : ℕ) :
    (∀ x : Fin n → ℤ, x ≠ 0 → 0 < form (path n) x) ∧
    Nat.card {x : Fin n → ℤ // form (path n) x = 1} = n*(n+1) := by
  cases n with
  | zero =>
    have h (x : Fin 0 → ℤ) : x = 0 := Subsingleton.elim _ _
    have : IsEmpty {x : Fin 0 → ℤ // form (path 0) x = 1} :=
      ⟨fun x => by have hx := x.property; simp [form] at hx⟩
    exact ⟨fun x hx => (hx (h x)).elim, by simp⟩
  | succ l =>
    have g : GIso (starG ![0,0,l]) (path (l+1)) := by
      have h0 : GIso (starG ![0,0,l]) (path (0+l+1)) := star_path ![0,0,l] rfl
      rwa [zero_add] at h0
    obtain ⟨e,he⟩ := g.form (R := ℤ)
    have h : Function.Bijective (fun x : Fin (l+1) → ℤ => x ∘ e) :=
      (Equiv.arrowCongr e.symm (Equiv.refl ℤ)).bijective
    constructor
    · intro x hx
      rw [he]
      exact (arm l).1 _ (fun h0 => hx (h.1 (show x ∘ e = (0 : Fin (l+1) → ℤ) ∘ e from h0)))
    · let f : {x : Fin (l+1) → ℤ // form (path (l+1)) x = 1} →
          {x : Values 0 l // form (starG ![0,0,l]) x = 1} :=
        fun x => ⟨x.val ∘ e,(he x.val).symm.trans x.property⟩
      have hf : Function.Bijective f := by
        constructor
        · exact fun _ _ heq => Subtype.ext (h.1 (congrArg Subtype.val heq))
        · intro y
          obtain ⟨x,hx⟩ := h.2 y.val
          exact ⟨⟨x,(he x).trans (by rw [show x ∘ e = y.val from hx,y.property])⟩,Subtype.ext hx⟩
      rw [Nat.card_congr (Equiv.ofBijective f hf), (arm l).2, Nat.choose_two_right]
      have hdiv : 2 ∣ (l+2)*(l+1) := by
        rcases Nat.even_or_odd (l+1) with ⟨k,hk⟩|⟨k,hk⟩
        · exact dvd_mul_of_dvd_right ⟨k,by omega⟩ _
        · exact dvd_mul_of_dvd_left ⟨k+1,by omega⟩ _
      rw [show l+2-1 = l+1 by omega, Nat.div_mul_cancel hdiv]
      ring

end
end Arche.Lessons.Astra.LevelsAboveTreatises.CountsChain

import Mathlib

namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Rectangle
open scoped RealInnerProductSpace
noncomputable section

/-- Nonembedding assertion in the model of the band by unordered pairs
of points of a circle. The diagonal is the boundary. -/
def NoBand : Prop :=
  ∀ F : Circle × Circle → ℂ × ℝ, Continuous F →
    (∀ a b, F (a,b) = F (b,a)) →
    Function.Injective (fun a => F (a,a)) →
    (∀ a, (F (a,a)).2 = 0) → (∀ a b, a ≠ b → 0 < (F (a,b)).2) →
    ∃ a b c d, F (a,b) = F (c,d) ∧ ¬(a = c ∧ b = d) ∧ ¬(a = d ∧ b = c)

def mark (f : Circle → ℂ) (p : Circle × Circle) : ℂ × ℝ :=
  ((f p.1 + f p.2)/2, ‖f p.1 - f p.2‖)

lemma geometry (a b c d : ℂ) (m : a+b=c+d) (h : ‖a-b‖ = ‖c-d‖)
    (n : ¬(a = c ∧ b = d)) (n' : ¬(a = d ∧ b = c)) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ a ≠ b ∧ c ≠ d ∧ ⟪c-a,d-a⟫ = 0 := by
  have ne : a ≠ c := fun e => n ⟨e,add_left_cancel (e ▸ m)⟩
  have ne' : a ≠ d := by
    intro e
    subst d
    rw [add_comm c] at m
    exact n' ⟨rfl, add_left_cancel m⟩
  have ab : a ≠ b := by
    intro e
    subst b
    have eq : c = d := by simpa [sub_eq_zero] using h.symm
    subst d
    exact ne (by linear_combination m / 2)
  refine ⟨ne,ne',fun e => n' ⟨by rw [e,add_comm c] at m; exact add_right_cancel m,e⟩,
    fun e => n ⟨by rw [e] at m; exact add_right_cancel m,e⟩,ab,?_,?_⟩
  · intro e
    rw [e] at h
    exact ab (by simpa [sub_eq_zero] using h)
  · have he : ‖(c-a)+(d-a)‖ ^ 2 = ‖(c-a)-(d-a)‖ ^ 2 := by
      rw [show c-a+(d-a) = -(a-b) by linear_combination -m,
        show c-a-(d-a) = c-d by abel,norm_neg,h]
    rw [norm_add_sq_real,norm_sub_sq_real (c-a) (d-a)] at he
    linarith

/-- The geometric reduction of Vaughan's theorem to nonembedding. -/
theorem conditional (noBand : NoBand) (f : Circle → ℂ) (hf : Continuous f)
    (inj : Function.Injective f) :
    ∃ a b c d, a ∈ Set.range f ∧ b ∈ Set.range f ∧ c ∈ Set.range f ∧ d ∈ Set.range f ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ a ≠ b ∧ c ≠ d ∧
      a+b = c+d ∧ ⟪c-a,d-a⟫ = 0 := by
  have diag (a : Circle) : mark f (a,a) = (f a,0) := by
    simp [mark]
  obtain ⟨a,b,c,d,eq,n,n'⟩ := noBand (mark f) (by unfold mark; fun_prop)
    (fun a b => by simp [mark, add_comm, norm_sub_rev])
    (fun a b h => inj (by simpa [diag] using h))
    (fun a => by rw [diag])
    (fun a b ha => norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ha)))
  simp only [mark, Prod.mk.injEq,div_left_inj₀ (by norm_num : (2:ℂ) ≠ 0)] at eq
  obtain ⟨u,v,w,x,y,z,o⟩ := geometry _ _ _ _ eq.1 eq.2
    (fun t => n ⟨inj t.1,inj t.2⟩) (fun t => n' ⟨inj t.1,inj t.2⟩)
  exact ⟨_,_,_,_,⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩,u,v,w,x,y,z,eq.1,o⟩

end
end Arche.Lessons.Astra.ClaimsGluingSpaces1.Rectangle

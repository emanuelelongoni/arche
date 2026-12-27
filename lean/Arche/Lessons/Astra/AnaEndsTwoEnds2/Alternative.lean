import Arche.Lessons.Astra.AnaEndsTwoEnds2.Initial
open Filter Topology
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Alternative
open Set MeasureTheory Shared OneEnd
noncomputable section
variable {P : Coeff} {q : ℝ → ℝ} {f u v y z : F} {l r : BC}

lemma transfer {x : ℝ} (a : r.holds P x y z) (n : y x ≠ 0 ∨ z x ≠ 0)
    (w : W u v y z x = 0) : r.holds P x u v := by
  unfold W at w
  unfold BC.holds at *
  rcases n with n | n
  · apply mul_left_cancel₀ n
    linear_combination u x * a - r.β * P.r x * w
  · apply mul_left_cancel₀ n
    linear_combination v x * a + r.α * w

lemma diff {s t : F} (a : Adm P (cx q) l r f u v) (b : Adm P (cx q) l r f s t) :
    Adm P (cx q) l r 0 (u-s) (v-t) := by
  refine ⟨by simpa using a.1.sub b.1,?_,?_⟩
  · simp only [BC.holds,Pi.sub_apply,mul_sub]
    have A := a.2.1
    have B := b.2.1
    unfold BC.holds at A B
    linear_combination A - B
  · simp only [BC.holds,Pi.sub_apply,mul_sub]
    have A := a.2.2
    have B := b.2.2
    unfold BC.holds at A B
    linear_combination A - B

lemma affine (a : Adm P (cx q) l r f u v) (b : Adm P (cx q) l r 0 y z) (t : ℂ) :
    Adm P (cx q) l r f (u+t • y) (v+t • z) := by
  refine ⟨by simpa [sub_eq_add_neg] using a.1.sub (b.1.scale (-t)),?_,?_⟩
  · simp only [BC.holds,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have A := a.2.1
    have B := b.2.1
    unfold BC.holds at A B
    linear_combination A + t * B
  · simp only [BC.holds,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have A := a.2.2
    have B := b.2.2
    unfold BC.holds at A B
    linear_combination A + t * B

theorem certificate (cq : ContinuousOn q P.I) (cf : ContinuousOn f P.I)
    (h : Adm P (cx q) l r 0 y z) (n : ¬ EqOn y 0 P.I) :
    (∀ u v, Adm P (cx q) l r 0 u v → ∃ t : ℂ, EqOn u (t • y) P.I ∧ EqOn v (t • z) P.I) ∧
    ((∃ u v, Adm P (cx q) l r f u v) ↔ (∫ x in P.a..P.b, f x*y x) = 0) ∧
    (∀ u v, Adm P (cx q) l r f u v →
      (∀ t : ℂ, Adm P (cx q) l r f (u+t • y) (v+t • z)) ∧
      ∀ s d, Adm P (cx q) l r f s d → ∃ t : ℂ, EqOn s (u+t • y) P.I ∧ EqOn d (v+t • z) P.I) := by
  have spanH (u v) (k : Adm P (cx q) l r 0 u v) :=
    Identity.multiple (cc cq) h.1 k.1 n P.left (Identity.same h.2.1 k.2.1 P.left)
  refine ⟨spanH,⟨?_,?_⟩,?_⟩
  · rintro ⟨u,v,k⟩
    simpa [mul_comm] using Identity.exchange k h cf continuousOn_const
  · intro e
    obtain ⟨u,v,k,a,b⟩ := Initial.flux cq cf P.left 0 0
    have left : l.holds P P.a u v := by simp [BC.holds,a,b]
    refine ⟨u,v,k,left,transfer h.2.2 (Identity.nonvanish (cc cq) h.1 n P.right) ?_⟩
    have H := Identity.integrate k h.1 cf continuousOn_const
    rw [Identity.same left h.2.1 P.left] at H
    simpa [mul_comm] using H.symm.trans (by simpa [mul_comm] using e :
      (∫ x in P.a..P.b, y x*f x - u x*(0 : F) x) = 0)
  · intro u v a
    refine ⟨affine a h,?_⟩
    intro s d b
    obtain ⟨t,e,g⟩ := spanH _ _ (diff b a)
    exact ⟨t,fun x hx => by rw [Pi.add_apply,← e hx,Pi.sub_apply]; abel,
      fun x hx => by rw [Pi.add_apply,← g hx,Pi.sub_apply]; abel⟩
end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.Alternative

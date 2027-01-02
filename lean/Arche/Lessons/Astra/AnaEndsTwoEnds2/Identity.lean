import Arche.Lessons.Astra.AnaEndsTwoEnds2.Unique
open Filter Topology
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Identity
open Set MeasureTheory Shared
noncomputable section
variable {P : Coeff} {q f g u v y z : F}

lemma diff (h : Sol P q f u v) (k : Sol P q g y z) :
    ∀ x ∈ P.I, HasDerivWithinAt (W u v y z) (y x * f x - u x * g x) P.I x := by
  intro x hx
  unfold W
  convert (((h x hx).1.mul (k x hx).2).sub ((h x hx).2.mul (k x hx).1)) using 1
  ring

lemma integrate (h : Sol P q f u v) (k : Sol P q g y z)
    (cf : ContinuousOn f P.I) (cg : ContinuousOn g P.I) :
    (∫ x in P.a..P.b, y x * f x - u x * g x) = W u v y z P.b - W u v y z P.a :=
  ftc P.lt.le (Subset.refl _) (diff h k) ((k.cu.mul cf).sub (h.cu.mul cg))

lemma same {d : BC} {x : ℝ} (a : d.holds P x u v) (b : d.holds P x y z)
    (hx : x ∈ P.I) : W u v y z x = 0 := by
  unfold BC.holds at a b
  unfold W
  rcases d.nz with e|e
  · apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr e)
    linear_combination z x * a - v x * b
  · apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr e) (P.rne hx))
    linear_combination u x * b - y x * a

lemma exchange {l r : BC} (h : Adm P q l r f u v) (k : Adm P q l r g y z)
    (cf : ContinuousOn f P.I) (cg : ContinuousOn g P.I) :
    (∫ x in P.a..P.b, y x * f x) = ∫ x in P.a..P.b, u x * g x := by
  have H := integrate h.1 k.1 cf cg
  rw [intervalIntegral.integral_sub (f := fun x => y x * f x) (g := fun x => u x * g x) ((k.1.cu.mul cf).intervalIntegrable_of_Icc P.lt.le)
    ((h.1.cu.mul cg).intervalIntegrable_of_Icc P.lt.le),same h.2.2 k.2.2 P.right,
    same h.2.1 k.2.1 P.left,sub_self] at H
  exact sub_eq_zero.mp H

lemma constant (_hq : ContinuousOn q P.I) (h : Sol P q 0 u v) (k : Sol P q 0 y z)
    (x : ℝ) (hx : x ∈ P.I) : W u v y z x = W u v y z P.a := by
  have d : ∀ t ∈ P.I, HasDerivWithinAt (W u v y z) ((0 : F) t) P.I t := by
    simpa using diff h k
  have H := ftc hx.1 (Icc_subset_Icc le_rfl hx.2) d continuousOn_const
  exact sub_eq_zero.mp (by simpa using H.symm)

lemma nonvanish (cq : ContinuousOn q P.I) (h : Sol P q 0 u v) (hn : ¬ EqOn u 0 P.I)
    {x : ℝ} (hx : x ∈ P.I) : u x ≠ 0 ∨ v x ≠ 0 := by
  by_contra! e
  exact hn (Unique.unique cq hx h (Sol.zero P q) e.1 e.2).1

lemma multiple (cq : ContinuousOn q P.I) (h : Sol P q 0 u v) (k : Sol P q 0 y z)
    (hn : ¬ EqOn u 0 P.I) {x : ℝ} (hx : x ∈ P.I) (e : W u v y z x = 0) :
    ∃ c : ℂ, EqOn y (c • u) P.I ∧ EqOn z (c • v) P.I := by
  have s (c : ℂ) : Sol P q 0 (c • u) (c • v) := by simpa using h.scale c
  have E := sub_eq_zero.mp e
  rcases nonvanish cq h hn hx with n|n
  · refine ⟨y x / u x, Unique.unique cq hx k (s _) ?_ ?_⟩
    · simp [n]
    · simp only [Pi.smul_apply,smul_eq_mul]
      field_simp
      linear_combination E
  · refine ⟨z x / v x, Unique.unique cq hx k (s _) ?_ ?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul]
      field_simp
      linear_combination -E
    · simp [n]

lemma prop (hq : ContinuousOn q P.I) (h : Sol P q 0 u v) (k : Sol P q 0 y z)
    (nu : ¬ EqOn u 0 P.I) (ny : ¬ EqOn y 0 P.I) (hw : W u v y z P.a = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ EqOn y (c • u) P.I ∧ EqOn z (c • v) P.I := by
  obtain ⟨c,a,b⟩ := multiple hq h k nu P.left hw
  exact ⟨c,fun e => ny (by simpa [e] using a),a,b⟩

lemma fluxEq (h : Sol P q f u v) (k : Sol P q g y z) (e : EqOn u y P.I) :
    EqOn v z P.I := by
  intro x hx
  exact mul_left_cancel₀ (P.rne hx) ((uniqueDiffOn_Icc P.lt x hx).eq_deriv _
    ((h x hx).1.congr e.symm (e hx).symm) (k x hx).1)

lemma dependence (cq : ContinuousOn q P.I) (h : Sol P q 0 u v) (k : Sol P q 0 y z)
    (x : ℝ) (hx : x ∈ P.I) :
    W u v y z x = 0 ↔ ∃ c : ℂ, EqOn y (c • u) P.I ∨ EqOn u (c • y) P.I := by
  constructor
  · intro e
    by_cases n : EqOn u 0 P.I
    · exact ⟨0,Or.inr (by simpa)⟩
    obtain ⟨c,d,_⟩ := multiple cq h k n hx e
    exact ⟨c,Or.inl d⟩
  · rintro ⟨c,d|d⟩
    · simp only [W,d hx,fluxEq k (h.scale c) d hx,Pi.smul_apply,smul_eq_mul]; ring
    · simp only [W,d hx,fluxEq h (k.scale c) d hx,Pi.smul_apply,smul_eq_mul]; ring

lemma shift {w : F} {l : ℂ} (h : Sol P q (fun t => l*w t*u t) u v) :
    Sol P (fun t => q t-l*w t) 0 u v := by
  intro t ht
  simp only [Pi.zero_apply,sub_zero,sub_mul]
  exact h t ht

theorem certificate (h : Sol P q f u v) (k : Sol P q g y z)
    (cf : ContinuousOn f P.I) (cg : ContinuousOn g P.I) :
    (∀ x ∈ P.I, HasDerivWithinAt (W u v y z) (y x * f x - u x * g x) P.I x) ∧
    (∫ x in P.a..P.b, y x * f x - u x * g x) = W u v y z P.b - W u v y z P.a ∧
    (∀ (d : BC) x, x ∈ P.I → d.holds P x u v → d.holds P x y z → W u v y z x = 0) ∧
    (∀ l r, Adm P q l r f u v → Adm P q l r g y z →
      (∫ x in P.a..P.b, y x * f x) = ∫ x in P.a..P.b, u x * g x) ∧
    (∀ (w : F) (l : ℂ), ContinuousOn q P.I → ContinuousOn w P.I →
      f = (fun t => l*w t*u t) → g = (fun t => l*w t*y t) →
      ∀ x ∈ P.I, W u v y z x = W u v y z P.a ∧
      (W u v y z x = 0 ↔ ∃ c : ℂ, EqOn y (c • u) P.I ∨ EqOn u (c • y) P.I)) := by
  refine ⟨diff h k,integrate h k cf cg,fun _ _ hx a b => same a b hx,
    fun _ _ a b => exchange a b cf cg,?_⟩
  rintro w l cq cw rfl rfl x hx
  have C : ContinuousOn (fun t => q t-l*w t) P.I := cq.sub (continuousOn_const.mul cw)
  exact ⟨constant C (shift h) (shift k) x hx,dependence C (shift h) (shift k) x hx⟩
end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.Identity

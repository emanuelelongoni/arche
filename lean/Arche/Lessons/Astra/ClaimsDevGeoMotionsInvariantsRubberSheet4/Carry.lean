import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet4.Carry
open Complex
open scoped ComplexConjugate
noncomputable section

def flat (P Q R : ℂ) : Prop := P = Q ∨ ∃ t : ℝ, R = P + t • (Q-P)

def sends (P Q R S T U : ℂ) (f : ℂ → ℂ) : Prop := f P = S ∧ f Q = T ∧ f R = U

def carries (P Q R S T U : ℂ) (c : ℝ) : Prop :=
  ∃ f : ℂ → ℂ, Function.Bijective f ∧ sends P Q R S T U f ∧
    ∀ x y, dist (f x) (f y) = c * dist x y

def sides (P Q R S T U : ℂ) (c : ℝ) : Prop :=
  dist T S = c * dist Q P ∧ dist U S = c * dist R P ∧ dist U T = c * dist R Q

lemma two (z w : ℂ) (a : ‖w‖ = ‖z‖) (b : ‖w-1‖ = ‖z-1‖) :
    w = z ∨ w = conj z := by
  replace a := congrArg (fun r : ℝ => r^2) a
  replace b := congrArg (fun r : ℝ => r^2) b
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero] at a b
  have hr : w.re = z.re := by linarith
  rw [hr] at a
  have k : (w.im - z.im) * (w.im + z.im) = 0 := by linarith
  rcases mul_eq_zero.mp k with h | h
  · exact Or.inl (Complex.ext hr (sub_eq_zero.mp h))
  · exact Or.inr (Complex.ext hr (show w.im = -z.im by linarith))

variable {P Q R S T U : ℂ} {c : ℝ}

lemma ratios (h : P ≠ Q) (k : S ≠ T) (hc : 0 < c) (hs : sides P Q R S T U c) :
    (U-S)/(T-S) = (R-P)/(Q-P) ∨ (U-S)/(T-S) = conj ((R-P)/(Q-P)) := by
  obtain ⟨a,b,d⟩ := hs
  simp only [dist_eq_norm] at a b d
  apply two
  · rw [norm_div, norm_div, a, b, mul_div_mul_left _ _ hc.ne']
  · rw [div_sub_one (sub_ne_zero.mpr k.symm), div_sub_one (sub_ne_zero.mpr h.symm),
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, norm_div, norm_div, a, d,
      mul_div_mul_left _ _ hc.ne']

lemma byRatio (h : P ≠ Q) (k : S ≠ T) (hs : dist T S = c * dist Q P)
    (σ : ℂ ≃+* ℂ) (hn : ∀ z, ‖σ z‖ = ‖z‖)
    (eq : (U-S)/(T-S) = σ ((R-P)/(Q-P))) : carries P Q R S T U c := by
  have hp := sub_ne_zero.mpr h.symm
  have ht := sub_ne_zero.mpr k.symm
  let f := fun x : ℂ => S + σ ((x-P)/(Q-P)) * (T-S)
  have bij : Function.Bijective f := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun y => P + σ.symm ((y-S)/(T-S)) * (Q-P), ?_, ?_⟩
    · intro x
      simp [f, hp, ht]
    · intro y
      simp [f, hp, ht, -map_div₀]
  refine ⟨f, bij, ⟨by simp [f], by simp [f, hp, -map_div₀], ?_⟩, ?_⟩
  · unfold f
    rw [← eq, div_mul_cancel₀ _ ht, add_sub_cancel]
  · intro x y
    simp only [f, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_mul, ← map_sub,
      ← sub_div, sub_sub_sub_cancel_right, norm_mul, hn, norm_div]
    rw [dist_eq_norm, dist_eq_norm] at hs
    rw [hs]
    field_simp [norm_ne_zero_iff.mpr hp]

lemma criterion (h : P ≠ Q) (k : S ≠ T) (hc : 0 < c) :
    carries P Q R S T U c ↔ sides P Q R S T U c := by
  constructor
  · rintro ⟨f, -, ⟨rfl,rfl,rfl⟩, e⟩
    exact ⟨e Q P, e R P, e R Q⟩
  · intro hs
    rcases ratios h k hc hs with e | e
    · exact byRatio h k hs.1 (RingEquiv.refl _) (fun _ => rfl) e
    · exact byRatio h k hs.1 conjAe.toRingEquiv norm_conj e

def aff (P Q R S T U : ℂ) : Prop :=
  ∃ f : ℂ →ᵃ[ℝ] ℂ, Function.Bijective f ∧ sends P Q R S T U f

lemma mapParam (f : ℂ →ᵃ[ℝ] ℂ) (P Q : ℂ) (t : ℝ) :
    f (P + t • (Q-P)) = f P + t • (f Q-f P) := by
  have d : f.linear (Q-P) = f Q-f P := f.linear_apply_vsub Q P
  rw [add_comm, ← vadd_eq_add, f.map_vadd, map_smul, d, vadd_eq_add, add_comm]

lemma affinePair (h : P ≠ Q) (k : S ≠ T) :
    ∃ f : ℂ →ᵃ[ℝ] ℂ, Function.Bijective f ∧ f P = S ∧ f Q = T := by
  let a := (T-S)/(Q-P)
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr k.symm) (sub_ne_zero.mpr h.symm)
  let f : ℂ →ᵃ[ℝ] ℂ := ⟨fun z => S + a * (z-P), LinearMap.mul ℝ ℂ a, by
    intro x v
    change S + a * (v+x-P) = a*v + (S + a*(x-P))
    ring⟩
  refine ⟨f, ?_, by change S + a * (P-P) = S; simp, ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr ⟨fun w => (w-S)/a + P, ?_, ?_⟩
    · intro z
      change (S + a * (z-P) - S)/a + P = z
      simp [ha]
    · intro w
      change S + a * ((w-S)/a + P-P) = w
      rw [add_sub_cancel_right, mul_div_cancel₀ _ ha]
      ring
  · change S + (T-S)/(Q-P) * (Q-P) = T
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]
    ring

lemma onLine (h : P ≠ Q) (k : S ≠ T) (hc : 0 < c) (t u : ℝ) :
    carries P Q (P+t • (Q-P)) S T (S+u • (T-S)) c ↔
      dist T S = c * dist Q P ∧ t = u := by
  constructor
  · intro hm
    have e := (criterion h k hc).mp hm
    refine ⟨e.1, ?_⟩
    have d := ratios h k hc e
    simp only [add_sub_cancel_left, Complex.real_smul, mul_div_cancel_right₀ _ (sub_ne_zero.mpr k.symm),
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr h.symm), Complex.conj_ofReal, or_self] at d
    exact Complex.ofReal_injective d.symm
  · rintro ⟨e,rfl⟩
    apply byRatio h k e (RingEquiv.refl _) (fun _ => rfl)
    simp [Complex.real_smul, sub_ne_zero.mpr k.symm, sub_ne_zero.mpr h.symm]

/-- Scale one means a bijective isometry. A positive scale gives a similarity.
All three vertices are ordered, including when the third coincides with an endpoint. -/
theorem certificate :
    (∀ P Q R S T U : ℂ, ¬ flat P Q R → ¬ flat S T U →
      (carries P Q R S T U 1 ↔ sides P Q R S T U 1) ∧
      ((∃ c > 0, carries P Q R S T U c) ↔ ∃ c > 0, sides P Q R S T U c)) ∧
    (∀ P Q S T : ℂ, P ≠ Q → S ≠ T → ∀ t u : ℝ,
      let R := P + t • (Q-P)
      let U := S + u • (T-S)
      (carries P Q R S T U 1 ↔ dist P Q = dist S T ∧ t = u) ∧
      ((∃ c > 0, carries P Q R S T U c) ↔ t = u) ∧
      (aff P Q R S T U ↔ t = u)) ∧
    ∀ P Q R S T U : ℂ, ¬ flat P Q R → flat S T U → ¬ aff P Q R S T U := by
  refine ⟨?_, ?_, ?_⟩
  · intro P Q R S T U hp hs
    have h : P ≠ Q := fun e => hp (Or.inl e)
    have k : S ≠ T := fun e => hs (Or.inl e)
    exact ⟨criterion h k one_pos, exists_congr fun _ => and_congr_right fun hc => criterion h k hc⟩
  · intro P Q S T h k t u R U
    refine ⟨?_, ?_, ?_⟩
    · rw [onLine h k one_pos t u, one_mul, dist_comm T S, dist_comm Q P, eq_comm (a := dist S T)]
    · constructor
      · rintro ⟨c,hc,m⟩
        exact ((onLine h k hc t u).mp m).2
      · intro e
        have hp := dist_pos.mpr h.symm
        have hc := div_pos (dist_pos.mpr k.symm) hp
        exact ⟨_, hc, (onLine h k hc t u).mpr ⟨(div_mul_cancel₀ _ hp.ne').symm, e⟩⟩
    · constructor
      · rintro ⟨f, -, p,q,r⟩
        unfold R U at r
        rw [mapParam, p, q] at r
        exact smul_left_injective ℝ (sub_ne_zero.mpr k.symm) (add_left_cancel r)
      · rintro rfl
        obtain ⟨f,hf,p,q⟩ := affinePair h k
        exact ⟨f,hf,p,q,by simp only [R,U,mapParam,p,q]⟩
  · rintro P Q R S T U hp hs ⟨f, hf, rfl,rfl,rfl⟩
    apply hp
    rcases hs with e | ⟨t,e⟩
    · exact Or.inl (hf.1 e)
    · exact Or.inr ⟨t,hf.1 (by rw [mapParam, e])⟩

end
end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet4.Carry

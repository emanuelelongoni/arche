import Mathlib

open Set Polynomial
namespace Arche.Lessons.RiemannIntegral.AbsoluteValue

private noncomputable def q : ℕ → ℝ[X]
  | 0 => 0
  | k+1 => q k + C (1/2) * (X^2 - q k ^ 2)

private lemma geometric (x : ℝ) (hx : |x| ≤ 1) (k : ℕ) :
    0 ≤ (q k).eval x ∧ (q k).eval x ≤ |x| ∧
    |x| - (q k).eval x ≤ |x| * (1-|x|/2)^k := by
  induction k with
  | zero => simp [q]
  | succ k ih =>
    obtain ⟨hl,hu,he⟩ := ih
    have eq : |x| - (q (k+1)).eval x =
        (|x| - (q k).eval x) * (1 - (|x| + (q k).eval x)/2) := by
      simp only [q, eval_add, eval_mul, eval_C, eval_sub, eval_pow, eval_X]
      linear_combination (1/2) * sq_abs x
    have hf : 0 ≤ 1 - (|x| + (q k).eval x)/2 := by linarith
    have h := sub_nonneg.mpr hu
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left
        (show 1 - (|x| + (q k).eval x)/2 ≤ 1 by linarith) h]
    · exact sub_nonneg.mp (eq.symm ▸ mul_nonneg h hf : 0 ≤ |x| - (q (k+1)).eval x)
    · rw [eq, pow_succ, ← mul_assoc]
      exact mul_le_mul he (by linarith) hf (h.trans he)

private lemma absApprox (ε : ℝ) (he : 0 < ε) :
    ∃ p : ℝ[X], ∀ x : ℝ, |x| ≤ 1 → |(|x|) - p.eval x| ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have hk0 : 0 < (k:ℝ) := lt_trans (by positivity) hk
  refine ⟨q k, fun x hx => ?_⟩
  obtain ⟨_,hu,hg⟩ := geometric x hx k
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  let u := |x|/2
  have u0 : 0 ≤ u := by unfold u; positivity
  have u1 : u ≤ 1 := by unfold u; linarith
  have inv : 1-u ≤ (1+u)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith
  have bern := one_add_mul_le_pow (show -2 ≤ u by linarith) k
  calc
    _ ≤ |x| * (1-u)^k := hg
    _ ≤ |x| * ((1+u)⁻¹)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) inv k) (abs_nonneg _)
    _ ≤ |x| * (1+k*u)⁻¹ := by
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) bern
        |> fun h => by simpa only [one_div] using h) (abs_nonneg _)
    _ ≤ 2/(k:ℝ) := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hk0]
      unfold u
      nlinarith
    _ ≤ ε := by
      rw [div_le_iff₀ hk0]
      rw [div_lt_iff₀ he] at hk
      linarith

private def Approx (g : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ p : ℝ[X], ∀ x ∈ Icc (0:ℝ) 1, |g x - p.eval x| ≤ ε

-- Adding half the slope change times (x-c)+|x-c| preserves the left side.
private noncomputable def corner (g : ℝ → ℝ) (c γ x : ℝ) :=
  g x + γ * ((x-c) + |x-c|)

private lemma addCorner {g : ℝ → ℝ} (hg : Approx g) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (γ : ℝ) : Approx (corner g c γ) := by
  intro ε he
  obtain ⟨p,hp⟩ := hg (ε/2) (by positivity)
  obtain ⟨r,hr⟩ := absApprox (ε/2 / (|γ|+1)) (by positivity)
  refine ⟨p + C γ * ((X-C c) + r.comp (X-C c)), fun x hx => ?_⟩
  have h := hr (x-c) (by rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hc.1,hc.2])
  rw [le_div_iff₀ (by positivity)] at h
  simp only [corner, eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_comp]
  rw [show g x + γ * (x-c+|x-c|) - (p.eval x + γ * (x-c+r.eval (x-c))) =
    (g x - p.eval x) + γ * (|x-c| - r.eval (x-c)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith [hp x hx, abs_nonneg (|x-c| - r.eval (x-c))]

-- A polygon is built one segment at a time, keeping an affine continuation.
private lemma extend {g : ℝ → ℝ} (hg : Approx g) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (y s : ℝ) (tail : ∀ x ≥ c, g x = y + s*(x-c)) (t : ℝ) :
    ∃ G, Approx G ∧ (∀ x ≤ c, G x = g x) ∧ (∀ x ≥ c, G x = y + t*(x-c)) := by
  refine ⟨_, addCorner hg hc ((t-s)/2), ?_, ?_⟩
  · intro x hx
    unfold corner
    rw [abs_of_nonpos (sub_nonpos.mpr hx)]
    ring
  · intro x hx
    unfold corner
    rw [tail x hx, abs_of_nonneg (sub_nonneg.mpr hx)]
    ring

private lemma polygon (f : ℝ → ℝ) (ε h : ℝ) (hh : 0 < h)
    (osc : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x-y| ≤ h → |f x-f y| ≤ ε/4)
    (i : ℕ) (hi : i*h ≤ 1) :
    ∃ g, Approx g ∧ (∀ x ∈ Icc (0:ℝ) (i*h), |f x-g x| ≤ ε/2) ∧
      ∃ s : ℝ, ∀ x ≥ i*h, g x = f (i*h) + s*(x-i*h) := by
  induction i with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    refine ⟨fun _ => f 0, ?_, ?_, 0, by simp⟩
    · intro δ hd
      exact ⟨C (f 0), fun _ _ => by simpa using hd.le⟩
    · intro x hx
      have hz := le_antisymm hx.2 hx.1
      have := osc 0 ⟨le_rfl,zero_le_one⟩ 0 ⟨le_rfl,zero_le_one⟩ (by simpa using hh.le)
      rw [hz]
      linarith [abs_nonneg (f 0 - f 0)]
  | succ i ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hi ⊢
    let c := (i:ℝ)*h
    have hc : c ∈ Icc (0:ℝ) 1 := ⟨by unfold c; positivity, by unfold c; linarith⟩
    obtain ⟨g,hg,herr,s,tail⟩ := ih hc.2
    let t := (f (c+h)-f c)/h
    obtain ⟨G,hG,left,right⟩ := extend hg hc (f c) s tail t
    have endpt : t*h = f (c+h)-f c := div_mul_cancel₀ _ hh.ne'
    refine ⟨G,hG,?_,t,?_⟩
    · intro x hx
      have hx' : x ≤ c+h := hx.2
      by_cases hl : x ≤ c
      · rw [left x hl]
        exact herr x ⟨hx.1,hl⟩
      have h1 := osc x ⟨hx.1,hx'.trans hi⟩ c hc (by rw [abs_le]; constructor <;> linarith)
      have h2 := osc (c+h) ⟨add_nonneg hc.1 hh.le,hi⟩ c hc (by simp [abs_of_pos hh])
      have h3 : |t*(x-c)| ≤ ε/4 := by
        rw [← endpt, abs_mul] at h2
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (by rw [abs_of_pos hh, abs_of_nonneg (by linarith : 0 ≤ x-c)]; linarith)
          (abs_nonneg t)).trans h2
      rw [right x (by linarith), abs_le]
      rw [abs_le] at h1 h3
      constructor <;> linarith
    · intro x hx
      change c+h ≤ x at hx
      change G x = f (c+h) + t*(x-(c+h))
      rw [right x (by linarith)]
      linarith

/-- ana.integral.weierstrass.proof-by-absolute-values on the unit interval. -/
theorem unitApprox (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (ε : ℝ) (he : 0 < ε) : ∃ p : ℝ[X], ∀ x ∈ Icc (0:ℝ) 1, |f x - p.eval x| ≤ ε := by
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε/4) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  have hn0 : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have mesh : 1/(n:ℝ) < d := by
    rw [div_lt_iff₀ hd] at hn
    rw [div_lt_iff₀ hn0]
    linarith
  have eq : (n:ℝ)*(1/n) = 1 := by field_simp
  simp only [Real.dist_eq] at hu
  obtain ⟨g,hg,herr,_⟩ := polygon f ε (1/n) (by positivity)
    (fun x hx y hy h => (hu x hx y hy (h.trans_lt mesh)).le) n eq.le
  rw [eq] at herr
  obtain ⟨p,hp⟩ := hg (ε/2) (by positivity)
  refine ⟨p, fun x hx => ?_⟩
  linarith [abs_sub_le (f x) (g x) (p.eval x), herr x hx, hp x hx]

/-- ana.integral.weierstrass.proof-by-absolute-values, transported to any closed interval. -/
theorem approximate (a b : ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b))
    (ε : ℝ) (he : 0 < ε) : ∃ p : ℝ[X], ∀ x ∈ Icc a b, |f x - p.eval x| ≤ ε := by
  by_cases hab : a < b
  · have hd := sub_pos.mpr hab
    let T := fun t : ℝ => a + (b-a)*t
    have maps : MapsTo T (Icc 0 1) (Icc a b) := by
      intro t ht
      unfold T
      constructor <;> nlinarith [ht.1,ht.2]
    obtain ⟨p,hp⟩ := unitApprox (f ∘ T) (hf.comp (by unfold T; fun_prop) maps) ε he
    refine ⟨p.comp ((X - C a) * C (b-a)⁻¹), fun x hx => ?_⟩
    have ht : (x-a)/(b-a) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le, (div_le_one hd).mpr (by linarith [hx.2])⟩
    have eq : T ((x-a)/(b-a)) = x := by unfold T; field_simp; ring
    have h := hp _ ht
    rw [Function.comp_apply, eq] at h
    simpa only [eval_comp, eval_mul, eval_sub, eval_X, eval_C, div_eq_mul_inv] using h
  · refine ⟨C (f a), fun x hx => ?_⟩
    have : x = a := by linarith [hx.1,hx.2]
    simpa [this] using he.le

end Arche.Lessons.RiemannIntegral.AbsoluteValue

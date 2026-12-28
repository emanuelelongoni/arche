import Mathlib

open Set Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand2.Half

abbrev E := ℝ × ℝ
def side (b : ℝ) := {p : E | b < p.1}
def ray (p u : E) (t : ℝ) := p + t • u
def f (p : E) := p.1^4 - 6*p.1^2 + p.2^2
def g (p : E) := p.1^3 + 3*p.1*p.2 + 3*p.2^2

lemma criterion (b : ℝ) (F : E → ℝ) (d : E → E → ℝ → ℝ) (q : E → E → ℝ)
    (hd : ∀ p u t, HasDerivAt (F ∘ ray p u) (d p u t) t)
    (hq : ∀ p u t, HasDerivAt (d p u) (q (ray p u t) u) t) :
    ConvexOn ℝ (side b) F ↔ ∀ p ∈ side b, ∀ u, 0 ≤ q p u := by
  have c : Convex ℝ (side b) := by
    intro x hx y hy a r ha hr e
    change b < x.1 at hx
    change b < y.1 at hy
    change b < a * x.1 + r * y.1
    rcases ha.eq_or_lt with h|h
    · subst a; simp at e; simpa [e] using hy
    nlinarith [mul_pos h (sub_pos.mpr hx), mul_nonneg hr (sub_nonneg.mpr hy.le),
      congrArg (· * b) e]
  have aff (p u : E) (x y a r : ℝ) (e : a+r = 1) :
      ray p u (a • x + r • y) = a • ray p u x + r • ray p u y := by
    unfold ray
    rw [smul_eq_mul,smul_eq_mul]
    ext <;> simp
    · linear_combination -p.1 * e
    · linear_combination -p.2 * e
  have cv (p u : E) : Convex ℝ (ray p u ⁻¹' side b) := by
    intro x hx y hy a r ha hr e
    rw [mem_preimage, aff _ _ _ _ _ _ e]
    exact c hx hy ha hr e
  have eq (p u) : deriv (F ∘ ray p u) = d p u := funext fun t => (hd p u t).deriv
  constructor
  · intro h p hp u
    have line : ConvexOn ℝ (ray p u ⁻¹' side b) (F ∘ ray p u) := by
      refine ⟨cv _ _, fun x hx y hy a r ha hr e => ?_⟩
      rw [Function.comp_apply, aff _ _ _ _ _ _ e]
      exact h.2 hx hy ha hr e
    have mono := line.monotoneOn_deriv fun t _ => (hd p u t).differentiableAt
    rw [eq] at mono
    have mem : ray p u ⁻¹' side b ∈ 𝓝 (0 : ℝ) := by
      have op : IsOpen (side b) := isOpen_lt continuous_const continuous_fst
      exact (op.preimage (show Continuous (ray p u) by unfold ray; fun_prop)).mem_nhds
        (by simpa [ray] using hp)
    have result := mono.derivWithin_nonneg (x := 0)
    rw [derivWithin_of_mem_nhds mem, (hq p u 0).deriv] at result
    simpa [ray] using result
  · intro h
    refine ⟨c, fun x hx y hy a r ha hr e => ?_⟩
    let u := y - x
    have line : ConvexOn ℝ (ray x u ⁻¹' side b) (F ∘ ray x u) := by
      apply convexOn_of_deriv2_nonneg' (cv x u)
      · exact fun t _ => (hd x u t).differentiableAt.differentiableWithinAt
      · rw [eq]
        exact fun t _ => (hq x u t).differentiableAt.differentiableWithinAt
      · intro t ht
        change 0 ≤ deriv (deriv (F ∘ ray x u)) t
        rw [eq, (hq x u t).deriv]
        exact h _ ht u
    have zero : ray x u 0 = x := by simp [ray]
    have one : ray x u 1 = y := by simp [ray, u]
    have ineq := line.2 (show (0 : ℝ) ∈ ray x u ⁻¹' side b by simpa only [mem_preimage,zero] using hx)
      (show (1 : ℝ) ∈ ray x u ⁻¹' side b by simpa only [mem_preimage,one] using hy) ha hr e
    simpa only [Function.comp_apply, aff x u 0 1 a r e, zero, one] using ineq

lemma coord (p u : E) (t : ℝ) :
    HasDerivAt (fun s => (ray p u s).1) u.1 t ∧
    HasDerivAt (fun s => (ray p u s).2) u.2 t := by
  constructor
  · simpa [ray] using (((hasDerivAt_id' t).mul_const u.1).const_add p.1)
  · simpa [ray] using (((hasDerivAt_id' t).mul_const u.2).const_add p.2)

lemma first (b : ℝ) : ConvexOn ℝ (side b) f ↔
    ∀ p ∈ side b, ∀ u : E, 0 ≤ (12*p.1^2-12)*u.1^2 + 2*u.2^2 := by
  apply criterion b f (fun p u t =>
    4*(ray p u t).1^3*u.1 - 12*(ray p u t).1*u.1 + 2*(ray p u t).2*u.2)
  · intro p u t
    obtain ⟨x,y⟩ := coord p u t
    convert ((x.pow 4).sub ((x.pow 2).const_mul 6)).add (y.pow 2) using 1
    · rfl
    norm_num; ring
  · intro p u t
    obtain ⟨x,y⟩ := coord p u t
    convert ((((x.pow 3).const_mul 4).mul_const u.1).sub
      ((x.const_mul 12).mul_const u.1)).add ((y.const_mul 2).mul_const u.2) using 1
    norm_num; ring

lemma second (b : ℝ) : ConvexOn ℝ (side b) g ↔
    ∀ p ∈ side b, ∀ u : E, 0 ≤ 6*p.1*u.1^2 + 6*u.1*u.2 + 6*u.2^2 := by
  apply criterion b g (fun p u t =>
    3*(ray p u t).1^2*u.1 + (3*u.1*(ray p u t).2 + 3*(ray p u t).1*u.2)
      + 6*(ray p u t).2*u.2)
  · intro p u t
    obtain ⟨x,y⟩ := coord p u t
    convert ((x.pow 3).add ((x.const_mul 3).mul y)).add ((y.pow 2).const_mul 3) using 1
    · rfl
    norm_num; ring
  · intro p u t
    obtain ⟨x,y⟩ := coord p u t
    convert ((((x.pow 2).const_mul 3).mul_const u.1).add
      ((y.const_mul (3*u.1)).add ((x.const_mul 3).mul_const u.2))).add
      ((y.const_mul 6).mul_const u.2) using 1
    norm_num; ring

theorem certificate :
    IsLeast {b : ℝ | 0 ≤ b ∧ ConvexOn ℝ (side b) f} 1 ∧
    IsLeast {b : ℝ | 0 ≤ b ∧ ConvexOn ℝ (side b) g} (1/4) := by
  refine ⟨⟨⟨by norm_num, (first _).mpr ?_⟩, ?_⟩, ⟨⟨by norm_num, (second _).mpr ?_⟩, ?_⟩⟩
  · intro p hp u
    change 1 < p.1 at hp
    exact add_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) (by positivity)
  · rintro b ⟨hb,h⟩
    by_contra! lt
    have bad := (first b).mp h ((b+1)/2,0) (show b < (b+1)/2 by linarith) (1,0)
    norm_num at bad
    rw [abs_of_nonneg (by positivity)] at bad
    linarith
  · intro p hp u
    change 1/4 < p.1 at hp
    nlinarith [sq_nonneg (u.1 + 2*u.2), mul_nonneg (sub_nonneg.mpr hp.le) (sq_nonneg u.1)]
  · rintro b ⟨_,h⟩
    by_contra! lt
    have bad := (second b).mp h ((b+1/4)/2,0) (show b < (b+1/4)/2 by linarith) (2,-1)
    norm_num at bad
    linarith

end Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand2.Half

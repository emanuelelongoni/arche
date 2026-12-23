import Mathlib
import Arche.Lessons.QuadraticForms.Shared2

/-! nt.quadratic.hasse-minkowski.proof, the approximation in step 3: a rational value of a binary form that is
similar to given `v`-adic values at finitely many places. -/

namespace Arche.Lessons.QuadraticForms.Approximation
open Shared Diagonal PadicInt Padic.Squares Shared2 Rat.AbsoluteValue

lemma padicNorm_eq (p : Nat.Primes) (r : ℚ) : padic p r = ‖(r : ℚ_[p])‖ := by
  rw [padic_eq_padicNorm,Padic.eq_padicNorm]

/-- The absolute values of the places in `S` and of `∞`. -/
noncomputable def abv (S : Finset Nat.Primes) : Option S → AbsoluteValue ℚ ℝ
  | none => real
  | some p => padic p.1

lemma small (p : Nat.Primes) : padic p (p : ℕ) < 1 := by
  rw [padicNorm_eq,Rat.cast_natCast]; exact Padic.norm_p_lt_one

lemma nontrivial (S : Finset Nat.Primes) (i : Option S) : (abv S i).IsNontrivial := by
  cases i with
  | none => exact ⟨2,two_ne_zero,by simp [abv]⟩
  | some p => exact ⟨((p.1 : ℕ) : ℚ),by exact_mod_cast p.1.2.ne_zero,(small p.1).ne⟩

/-- Different places have absolute values that are not equivalent. -/
lemma inequivalent (S : Finset Nat.Primes) : Pairwise fun i j => ¬ (abv S i).IsEquiv (abv S j) := by
  intro i j ne h
  match i, j with
  | none, none => exact ne rfl
  | none, some p => exact not_real_isEquiv_padic p.1 h
  | some p, none => exact not_real_isEquiv_padic p.1 h.symm
  | some p, some q =>
    have pq : p.1 ≠ q.1 := fun e => ne (congrArg some (Subtype.ext e))
    have := h.lt_one_iff.mp (small p.1)
    change padic q.1 _ < 1 at this
    rw [padicNorm_eq,Product.normOne q.1 p.1 pq.symm] at this
    exact lt_irrefl _ this

/-- Rational numbers can be chosen near to given elements of `ℚ_v` for finitely many places at the same time. -/
theorem approximate (S : Finset Nat.Primes) (x : ∀ p : Nat.Primes, ℚ_[p]) (y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℚ, (∀ p ∈ S, ‖(r : ℚ_[p])-x p‖ < δ) ∧ ‖(r : ℝ)-y‖ < δ := by
  have h2 := half_pos hδ
  choose c hc using fun p : Nat.Primes => Padic.rat_dense p (x p) h2
  obtain ⟨d,d1,d2⟩ := exists_rat_btwn (show y < y+δ/2 by linarith)
  let z : (i : Option S) → WithAbs (abv S i) := fun i => match i with
    | none => WithAbs.toAbs _ d
    | some p => WithAbs.toAbs _ (c p.1)
  obtain ⟨r,hr⟩ := Metric.denseRange_iff.mp
    (AbsoluteValue.denseRange_algebraMap_pi (nontrivial S) (inequivalent S)) z (δ/2) h2
  rw [dist_pi_lt_iff h2] at hr
  refine ⟨r,fun p hp => ?_,?_⟩
  · have k : padic p (c p-r) < δ/2 := by
      have := hr (some ⟨p,hp⟩)
      rw [dist_eq_norm,WithAbs.norm_eq_apply_ofAbs] at this; exact this
    rw [padicNorm_eq,Rat.cast_sub] at k
    have e : (r : ℚ_[p])-x p = -((c p : ℚ_[p])-r)+-(x p-c p) := by ring
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_neg,norm_neg]; linarith [hc p]
  · have k : Rat.AbsoluteValue.real (d-r) < δ/2 := by
      have := hr none
      rw [dist_eq_norm,WithAbs.norm_eq_apply_ofAbs] at this; exact this
    rw [real_eq_abs] at k
    have k' : |(d:ℝ)-r| < δ/2 := by exact_mod_cast k
    rw [Real.norm_eq_abs]
    rw [abs_lt] at k' ⊢
    constructor <;> linarith [k'.1,k'.2]

/-- Numbers near to `1` are squares in `ℚ_p`. -/
lemma nearOne (p : ℕ) [Fact p.Prime] : ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℚ_[p], ‖x-1‖ < ε → x ≠ 0 ∧ IsSquare x := by
  have two : (2 : ℤ_[p]) ≠ 0 := two_ne_zero
  refine ⟨min 1 (‖(2 : ℤ_[p])‖^2),lt_min one_pos (pow_pos (norm_pos_iff.mpr two) 2),fun x hx => ⟨?_,?_⟩⟩
  · rintro rfl
    have := hx.trans_le (min_le_left _ _)
    rw [zero_sub,norm_neg,norm_one] at this; exact lt_irrefl _ this
  · have le : ‖x‖ ≤ 1 := by
      have := Padic.nonarchimedean (x-1) 1
      rw [sub_add_cancel,norm_one] at this
      exact this.trans (max_le (hx.le.trans (min_le_left _ _)) le_rfl)
    let u : ℤ_[p] := ⟨x,le⟩
    have near : ‖u-1‖ < ‖(2 : ℤ_[p])‖^2 := hx.trans_le (min_le_right _ _)
    obtain ⟨b,hb⟩ := squareLift u 1 (by rwa [one_pow,mul_one,norm_sub_rev])
    exact ⟨b,congrArg ((↑) : ℤ_[p] → ℚ_[p]) hb⟩

/-- The values of `⟨a,b⟩` depend continuously on the point. -/
lemma continuity {K : Type*} [NormedField K] {a b t : K} (ht : t ≠ 0) {x : Fin 2 → K} (hx : diag ![a,b] x = t)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ r s : K, ‖r-x 0‖ < δ → ‖s-x 1‖ < δ → ‖(a*r^2+b*s^2)/t-1‖ < ε := by
  have c : Continuous fun u : K × K => (a*u.1^2+b*u.2^2)/t := by fun_prop
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp c (x 0,x 1) ε hε
  refine ⟨δ,hδ,fun r s h0 h1 => ?_⟩
  have := h (r,s) (by rw [Prod.dist_eq]; exact max_lt (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm]))
  rw [diag_apply,Fin.sum_univ_two] at hx
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hx
  rwa [dist_eq_norm,hx,div_self ht] at this

/-- nt.quadratic.hasse-minkowski.proof, step 3: a rational value `t = h(x,y)` with `t ∼ t_v` for `v ∈ Σ`. -/
theorem rationalValue (S : Finset Nat.Primes) {a b : ℚ} {t : ∀ p : Nat.Primes, ℚ_[p]} (ht : ∀ p, t p ≠ 0) {s : ℝ}
    (hs : s ≠ 0) (val : ∀ p : Nat.Primes, ∃ x, diag ![(a : ℚ_[p]),(b : ℚ_[p])] x = t p)
    (valR : ∃ x, diag ![(a : ℝ),(b : ℝ)] x = s) :
    ∃ r₀ r₁ : ℚ, a*r₀^2+b*r₁^2 ≠ 0 ∧ (∀ p ∈ S, Sim ((a*r₀^2+b*r₁^2 : ℚ) : ℚ_[p]) (t p)) ∧
      Sim ((a*r₀^2+b*r₁^2 : ℚ) : ℝ) s := by
  choose x hx using val
  obtain ⟨y,hy⟩ := valR
  choose ε hε sq using fun p : Nat.Primes => nearOne p
  choose δ hδ near using fun p => continuity (ht p) (hx p) (hε p)
  obtain ⟨η,hη,nearR⟩ := continuity hs hy one_pos
  -- one distance for all places
  obtain ⟨θ,hθ,le,leR⟩ : ∃ θ : ℝ, 0 < θ ∧ (∀ p ∈ S, θ ≤ δ p) ∧ θ ≤ η := by
    obtain ⟨i,hi⟩ := Finite.exists_min (fun i : Option S => i.elim η fun p => δ p.1)
    refine ⟨_,?_,fun p hp => hi (some ⟨p,hp⟩),hi none⟩
    cases i with
    | none => exact hη
    | some p => exact hδ p.1
  obtain ⟨r₀,h0,h0R⟩ := approximate S (fun p => x p 0) (y 0) hθ
  obtain ⟨r₁,h1,h1R⟩ := approximate S (fun p => x p 1) (y 1) hθ
  have real := nearR r₀ r₁ (h0R.trans_le leR) (h1R.trans_le leR)
  have pos : 0 < ((a : ℝ)*r₀^2+b*r₁^2)/s := by
    rw [Real.norm_eq_abs,abs_lt] at real; linarith [real.1]
  refine ⟨r₀,r₁,fun z => ?_,fun p hp => ?_,?_⟩
  · have : (a : ℝ)*r₀^2+b*r₁^2 = 0 := by exact_mod_cast z
    rw [this,zero_div] at pos; exact lt_irrefl _ pos
  · have := (sq p _ (near p r₀ r₁ ((h0 p hp).trans_le (le p hp)) ((h1 p hp).trans_le (le p hp)))).2
    unfold Sim; push_cast; exact this
  · refine Real.isSquare_iff.mpr ?_
    push_cast; exact pos.le

end Arche.Lessons.QuadraticForms.Approximation

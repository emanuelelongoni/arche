import Mathlib
open Set Filter Topology Real
namespace Arche.Lessons.Derivatives.Exponential
/-- x.ana.deriv.own-derivative.solution -/
theorem own (f : ℝ → ℝ) :
    (∀ x, HasDerivAt f (f x) x) ↔ ∃ c : ℝ, ∀ x, f x = c * exp x := by
  constructor
  · intro h
    let g := fun x => f x * exp (-x)
    have dg (x : ℝ) : HasDerivAt g 0 x := by
      simpa [g, mul_comm] using! (h x).mul ((hasDerivAt_id' x).neg.exp)
    refine ⟨f 0, fun x => ?_⟩
    have e := is_const_of_deriv_eq_zero (fun t => (dg t).differentiableAt)
      (fun t => (dg t).deriv) x 0
    simpa [g, exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_pos x).ne'] using e
  · rintro ⟨c,h⟩
    rw [show f = _ from funext h]
    exact fun x => (hasDerivAt_exp x).const_mul c

private lemma lose {m : ℕ} {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    (z : Fin (m+1) → ℝ) (hz : StrictMono z) (h : ∀ i, f (z i) = 0) :
    ∃ w : Fin m → ℝ, StrictMono w ∧ ∀ i, d (w i) = 0 := by
  have pair (i : Fin m) := exists_hasDerivAt_eq_zero (f := f) (f' := d)
    (hz (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    ((h _).trans (h _).symm) (fun x _ => hd x)
  choose w hw he using pair
  exact ⟨w, fun i j hij => (hw i).2.trans_le ((hz.monotone
    (show i.succ ≤ j.castSucc from hij)).trans (hw j).1.le), he⟩

private lemma impossible (m : ℕ) (p : Polynomial ℝ) (hp : p.degree < m)
    (z : Fin (m+1) → ℝ) (hz : StrictMono z) (h : ∀ i, exp (z i) = p.eval (z i)) :
    False := by
  induction m generalizing p with
  | zero =>
    have e : p = 0 := by
      by_contra hn
      rw [Polynomial.degree_eq_natDegree hn] at hp
      simp at hp
    exact (exp_pos _).ne' (by simpa [e] using h 0 : exp (z 0) = 0)
  | succ m ih =>
    obtain ⟨w,hw,he⟩ := lose (f := fun x => exp x - p.eval x)
      (d := fun x => exp x - p.derivative.eval x)
      (fun x => (hasDerivAt_exp x).sub (p.hasDerivAt x)) z hz (fun i => sub_eq_zero.mpr (h i))
    apply ih p.derivative _ w hw (fun i => sub_eq_zero.mp (he i))
    by_cases hn : p = 0
    · simp [hn]
    have hlt := Polynomial.degree_derivative_lt hn
    rw [Polynomial.degree_eq_natDegree hn] at hp hlt
    have bound : p.natDegree < m+1 := by exact_mod_cast hp
    exact hlt.trans_le (by exact_mod_cast Nat.le_of_lt_succ bound)

/-- x.ana.deriv.exponential-and-polynomial.solution -/
theorem atMost (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ n)
    (s : Finset ℝ) (hs : ∀ x ∈ s, exp x = p.eval x) : s.card ≤ n+1 := by
  by_contra! h
  obtain ⟨u,hu,he⟩ := Finset.exists_subset_card_eq (show n+1+1 ≤ s.card from h)
  apply impossible (n+1) p (Polynomial.degree_le_natDegree.trans_lt
    (by exact_mod_cast Nat.lt_succ_of_le hp)) _ (u.orderEmbOfFin he).strictMono
  exact fun i => hs _ (hu (u.orderEmbOfFin_mem he i))



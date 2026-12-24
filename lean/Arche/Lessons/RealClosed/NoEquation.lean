import Arche.Lessons.RealClosed.Sturm

/-! # Systems without an equation (step 4 of logic.real.elimination.proof) -/

open Polynomial
namespace Arche.Lessons.RealClosed.NoEquation
open Shared Closed

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Between consecutive roots `a < b` of `G ≠ 0` the derivative has a root. With
`G = (X - a)^m (X - b)^n u` one has `G' = (X - a)^{m-1} (X - b)^{n-1} w`, and `w` changes its sign. -/
lemma exists_root_derivative {G : R[X]} (hG : G ≠ 0) {a b : R} (hab : a < b) (ha : G.eval a = 0)
    (hb : G.eval b = 0) (hno : ∀ c, a < c → c < b → G.eval c ≠ 0) :
    ∃ c, a < c ∧ c < b ∧ (derivative G).eval c = 0 := by
  obtain ⟨H, hH, hHa⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG a
  have hm : G.rootMultiplicity a ≠ 0 := ((rootMultiplicity_pos hG).2 ha).ne'
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [hm] at hH
  have hH0 : H ≠ 0 := by rintro rfl; simp at hHa
  have hHb : H.IsRoot b := by
    rw [hH, eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero] at hb
    exact hb.resolve_left (pow_ne_zero _ (sub_ne_zero.2 hab.ne'))
  obtain ⟨u, hu, hub⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd H hH0 b
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hH0).2 hHb).ne'
  rw [hn] at hu
  have e : G = (X - C a) ^ (m + 1) * ((X - C b) ^ (n + 1) * u) := by rw [← hu]; exact hH
  have hua : u.eval a ≠ 0 := by
    intro h
    exact hHa (dvd_iff_isRoot.2 (by rw [hu, IsRoot, eval_mul, h, mul_zero]))
  have hub' : u.eval b ≠ 0 := fun h => hub (dvd_iff_isRoot.2 h)
  have hsign : SignType.sign (u.eval a) = SignType.sign (u.eval b) := by
    refine sign_eq_of_no_root hab.le fun c h1 h2 h3 => ?_
    rcases h1.eq_or_lt with rfl | h1
    · exact hua h3
    rcases h2.eq_or_lt with rfl | h2
    · exact hub' h3
    exact hno c h1 h2 (by rw [e, eval_mul, eval_mul, h3, mul_zero, mul_zero])
  set w : R[X] := C ((m : R) + 1) * (X - C b) * u + C ((n : R) + 1) * (X - C a) * u +
    (X - C a) * (X - C b) * derivative u with hw
  have hG' : derivative G = (X - C a) ^ m * (X - C b) ^ n * w := by
    rw [e, hw]
    simp only [derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one, C_add, C_1, map_natCast]
    ring
  have hwa : w.eval a = (m + 1) * (a - b) * u.eval a := by simp [hw]
  have hwb : w.eval b = (n + 1) * (b - a) * u.eval b := by simp [hw]
  have hma : ((m : R) + 1) * (a - b) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hnb : 0 < ((n : R) + 1) * (b - a) := mul_pos (by positivity) (by linarith)
  have hroot : ∃ c, a < c ∧ c < b ∧ w.eval c = 0 := by
    refine rootsBetween w a b hab ?_
    rw [hwa, hwb]
    rcases hua.lt_or_gt with h | h
    · have h' : u.eval b < 0 := by
        rwa [← sign_eq_neg_one_iff, ← hsign, sign_eq_neg_one_iff]
      exact .inr ⟨mul_pos_of_neg_of_neg hma h, mul_neg_of_pos_of_neg hnb h'⟩
    · have h' : 0 < u.eval b := by rwa [← sign_eq_one_iff, ← hsign, sign_eq_one_iff]
      exact .inl ⟨mul_neg_of_neg_of_pos hma h, mul_pos hnb h'⟩
  obtain ⟨c, h1, h2, h3⟩ := hroot
  exact ⟨c, h1, h2, by rw [hG', eval_mul, h3, mul_zero]⟩

omit [IsRealClosed R] in
lemma eval_prod_pos {gs : List R[X]} {x : R} (hx : ∀ g ∈ gs, 0 < g.eval x) :
    0 < gs.prod.eval x := by
  induction gs with
  | nil => simp
  | cons g l ih =>
    rw [List.prod_cons, eval_mul]
    exact mul_pos (hx g (by simp)) (ih fun g h => hx g (by simp [h]))

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
lemma eval_prod_eq_zero {gs : List R[X]} {g : R[X]} (hg : g ∈ gs) {c : R} (hc : g.eval c = 0) :
    gs.prod.eval c = 0 := by
  obtain ⟨d, hd⟩ := List.dvd_prod hg
  rw [hd, eval_mul, hc, zero_mul]

/-- Without a root of the product between them, `x` and `y` are both solutions or both not. -/
lemma solution_of_no_root {gs : List R[X]} {x y : R} (hx : ∀ g ∈ gs, 0 < g.eval x)
    (h : ∀ c, min x y ≤ c → c ≤ max x y → gs.prod.eval c ≠ 0) : ∀ g ∈ gs, 0 < g.eval y := by
  intro g hg
  have key : SignType.sign (g.eval x) = SignType.sign (g.eval y) := by
    rcases le_total x y with hxy | hxy
    · exact sign_eq_of_no_root hxy fun c h1 h2 h3 =>
        h c (by simpa [hxy] using h1) (by simpa [hxy] using h2) (eval_prod_eq_zero hg h3)
    · exact (sign_eq_of_no_root hxy fun c h1 h2 h3 =>
        h c (by simpa [hxy] using h1) (by simpa [hxy] using h2) (eval_prod_eq_zero hg h3)).symm
  rw [← sign_eq_one_iff, ← key, sign_eq_one_iff]
  exact hx g hg

/-- Step 4: a system `g₁ > 0 ∧ ⋯ ∧ g_k > 0` with the product `G` has a solution if and only if it has one
near `∞` or near `-∞`, which is a condition on the signs of the highest coefficients, or if `G' ≠ 0` and
a root of `G'` is a solution. -/
theorem exists_iff (gs : List R[X]) : (∃ x, ∀ g ∈ gs, 0 < g.eval x) ↔
    ((∀ g ∈ gs, 0 < g.leadingCoeff) ∨ ∀ g ∈ gs, 0 < (-1) ^ g.natDegree * g.leadingCoeff) ∨
      derivative gs.prod ≠ 0 ∧ ∃ x, (derivative gs.prod).eval x = 0 ∧ ∀ g ∈ gs, 0 < g.eval x := by
  constructor
  · rintro ⟨x, hx⟩
    have hG : 0 < gs.prod.eval x := eval_prod_pos hx
    have hG0 : gs.prod ≠ 0 := by intro h; rw [h, eval_zero] at hG; exact hG.false
    have hne : ∀ g ∈ gs, g ≠ 0 := by rintro g hg rfl; simpa using hx 0 hg
    obtain ⟨M, h1, hM⟩ := Sturm.exists_large gs hne
    have hM0 : 0 < M := by linarith
    by_cases hr : ∃ c, x < c ∧ gs.prod.eval c = 0
    · by_cases hl : ∃ c, c < x ∧ gs.prod.eval c = 0
      · -- `x` lies between consecutive roots `a < b`.
        right
        obtain ⟨b, ⟨hbx, hb⟩, hbmin⟩ := (gs.prod.roots.toFinset.filter (x < ·)).exists_minimal
          (by obtain ⟨c, h, h'⟩ := hr; exact ⟨c, by simp [hG0, h, h']⟩) |>.imp fun b h => by
            simpa [Minimal, hG0, and_comm, and_imp] using h
        obtain ⟨a, ⟨hax, ha⟩, hamax⟩ := (gs.prod.roots.toFinset.filter (· < x)).exists_maximal
          (by obtain ⟨c, h, h'⟩ := hl; exact ⟨c, by simp [hG0, h, h']⟩) |>.imp fun a h => by
            simpa [Maximal, hG0, and_comm, and_imp] using h
        have hno : ∀ c, a < c → c < b → gs.prod.eval c ≠ 0 := by
          intro c h1 h2 h3
          rcases lt_trichotomy c x with h | rfl | h
          · exact (hamax h h3 h1.le).not_gt h1
          · exact hG.ne' h3
          · exact (hbmin h h3 h2.le).not_gt h2
        obtain ⟨c, h1, h2, h3⟩ := exists_root_derivative hG0 (hax.trans hbx) ha hb hno
        refine ⟨fun h => ?_, c, h3, solution_of_no_root hx fun d h4 h5 => hno d
          ((lt_min hax h1).trans_le h4) (h5.trans_lt (max_lt hbx h2))⟩
        -- A constant with the root `a` is `0`.
        have hC := eq_C_of_derivative_eq_zero h
        rw [hC, eval_C] at ha
        rw [hC, ha, C_0] at hG0
        exact hG0 rfl
      · push Not at hl
        refine .inl (.inr fun g hg => ?_)
        have hy := solution_of_no_root (y := min x (-M)) hx (fun c _ h2 h3 => by
          rcases (h2.trans_eq (max_eq_left (min_le_left _ _))).eq_or_lt with rfl | h
          · exact hG.ne' h3
          · exact hl c h h3) g hg
        have hle : M ≤ |min x (-M)| := le_abs.2 (.inr (le_neg.2 (min_le_right _ _)))
        have hneg : 0 < -min x (-M) := hM0.trans_le (le_neg.2 (min_le_right _ _))
        rw [← sign_eq_one_iff, hM g hg _ hle, ← neg_neg (min x (-M)), neg_pow, ← mul_assoc, sign_mul,
          sign_pos (pow_pos hneg _), mul_one, sign_eq_one_iff, mul_comm] at hy
        exact hy
    · push Not at hr
      refine .inl (.inl fun g hg => ?_)
      have hy := solution_of_no_root (y := max x M) hx (fun c h2 _ h3 => by
        rcases ((min_eq_left (le_max_left _ _)).symm.trans_le h2).eq_or_lt with rfl | h
        · exact hG.ne' h3
        · exact hr c h h3) g hg
      have hle : M ≤ max x M := le_max_right _ _
      rw [← sign_eq_one_iff, hM g hg _ (hle.trans (le_abs_self _)), sign_mul,
        sign_pos (pow_pos (hM0.trans_le hle) _), mul_one, sign_eq_one_iff] at hy
      exact hy
  · rintro ((h | h) | ⟨-, x, -, hx⟩)
    · obtain ⟨M, h1, hM⟩ := Sturm.exists_large gs (by rintro g hg rfl; simpa using h 0 hg)
      refine ⟨M, fun g hg => ?_⟩
      rw [← sign_eq_one_iff, hM g hg M (le_abs_self M), sign_eq_one_iff]
      exact mul_pos (h g hg) (pow_pos (by linarith) _)
    · obtain ⟨M, h1, hM⟩ := Sturm.exists_large gs (by rintro g hg rfl; simpa using h 0 hg)
      refine ⟨-M, fun g hg => ?_⟩
      rw [← sign_eq_one_iff, hM g hg (-M) (by rw [abs_neg]; exact le_abs_self M), sign_eq_one_iff,
        neg_pow, ← mul_assoc, mul_comm g.leadingCoeff]
      exact mul_pos (h g hg) (pow_pos (by linarith) _)
    · exact ⟨x, hx⟩

end Arche.Lessons.RealClosed.NoEquation

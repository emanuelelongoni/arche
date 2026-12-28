import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Singular

open Set Real
noncomputable section

/-- Here v is the flux x²u'. The first integral avoids splitting according
to the discriminant of the indicial equation. -/
private def F (u v : ℝ → ℝ) (l x : ℝ) :=
  v x ^ 2 / x + v x * u x + l * x * u x ^ 2

variable {u v : ℝ → ℝ} {l : ℝ}

private theorem first (du : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (v x / x^2) x)
    (dv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v (-l * u x) x)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (F u v l) 0 x := by
  have a := du x hx
  have b := dv x hx
  have d := hasDerivAt_id' x
  have nx := hx.1.ne'
  convert ((((b.pow 2).div d nx).add (b.mul a)).add ((d.const_mul l).mul (a.pow 2))) using 1
  · rfl
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem upper (du : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (v x / x^2) x)
    (dv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v (-l * u x) x)
    (B : ℝ) (hb : ∀ x ∈ Ioc (0:ℝ) 1, |u x| ≤ B)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : F u v l x ≤ 0 := by
  by_contra! h
  have xp := hx.1
  have xl := hx.2
  have bp := (abs_nonneg _).trans (hb 1 ⟨zero_lt_one, le_rfl⟩)
  let C := (4*B)^2 + (4*B)*B + |l| *B^2 + 1
  have cp : 0 < C := by unfold C; positivity
  let t := min (x/4) (F u v l x / (4*C))
  have tp : 0 < t := lt_min (by positivity) (by positivity)
  have tx : 2*t < x := by linarith [show t ≤ x/4 from min_le_left _ _]
  have tc : t*(4*C) ≤ F u v l x :=
    (le_div_iff₀ (by positivity : 0 < 4*C)).mp (min_le_right _ _)
  have sub : Icc t (2*t) ⊆ Ioo (0:ℝ) 1 := by
    rintro z ⟨a,b⟩
    constructor <;> linarith
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope u (fun y => v y/y^2)
    (by linarith : t < 2*t)
    (fun y hy => (du y (sub hy)).continuousAt.continuousWithinAt)
    (fun y hy => du y (sub (Ioo_subset_Icc_self hy)))
  have zi := sub (Ioo_subset_Icc_self hz)
  have zp := zi.1
  have zt := hz.2
  have zx : z < x := by linarith
  have eq : F u v l x = F u v l z := by
    have inside : Icc z x ⊆ Ioo (0:ℝ) 1 := fun y hy => ⟨zp.trans_le hy.1, hy.2.trans_lt xl⟩
    obtain ⟨y,_,ey⟩ := exists_hasDerivAt_eq_slope (F u v l) (fun _ => 0) zx
      (fun y hy => (first du dv y (inside hy)).continuousAt.continuousWithinAt)
      (fun y hy => first du dv y (inside (Ioo_subset_Icc_self hy)))
    exact sub_eq_zero.mp (by simpa using ((eq_div_iff (sub_ne_zero.mpr zx.ne')).mp ey).symm)
  have db : |u (2*t) - u t| ≤ 2*B := by
    have p := hb (2*t) ⟨by linarith, by linarith⟩
    have q := hb t ⟨tp, by linarith⟩
    linarith [abs_sub (u (2*t)) (u t)]
  have vb : |v z / z| ≤ 4*B := by
    rw [show v z / z = z * ((u (2*t) - u t) / t) by
          rw [show 2*t - t = t by ring] at e
          rw [← e]
          field_simp,
        abs_mul, abs_of_pos zp, abs_div, abs_of_pos tp, ← mul_div_assoc]
    apply (div_le_iff₀ tp).mpr
    nlinarith [mul_le_mul_of_nonneg_left db zp.le]
  have ub := hb z (Ioo_subset_Ioc_self zi)
  have bound : (v z / z)^2 + (v z / z) * u z + l * u z ^ 2 ≤ C := by
    have sq := pow_le_pow_left₀ (abs_nonneg _) vb 2
    have usq := pow_le_pow_left₀ (abs_nonneg _) ub 2
    rw [sq_abs] at sq usq
    have prod := mul_le_mul vb ub (abs_nonneg _) (by positivity)
    rw [← abs_mul] at prod
    unfold C
    linarith [le_abs_self (v z / z * u z),
      mul_le_mul (le_abs_self l) usq (sq_nonneg _) (abs_nonneg _)]
  have he : F u v l z = z * ((v z / z)^2 + (v z / z) * u z + l * u z ^ 2) := by
    unfold F
    field_simp
  linarith only [eq, he, tc, mul_le_mul_of_nonneg_left bound zp.le,
    mul_lt_mul_of_pos_right (show z < 4*t by linarith) cp]

/-- The flux form needs no differentiability at the held endpoint. -/
theorem no_tones (l : ℝ) (u v : ℝ → ℝ)
    (du : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (v x / x^2) x)
    (dv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v (-l * u x) x)
    (cu : ContinuousOn u (Ioc 0 1)) (h1 : u 1 = 0)
    (bound : ∃ B, ∀ x ∈ Ioc (0:ℝ) 1, |u x| ≤ B) :
    ∀ x ∈ Ioc (0:ℝ) 1, u x = 0 := by
  obtain ⟨B,hb⟩ := bound
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(4-l))
  let g := fun x : ℝ => x^(n+1)*u x^2
  have mg : MonotoneOn g (Ioc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 1)
      ((continuousOn_id.pow _).mul (cu.pow 2))
      (f' := fun x => x^n * (((n:ℝ)+1)*u x^2 + 2*(v x/x)*u x)) ?_ ?_
    · rw [interior_Ioc]
      intro x hx
      have xp := hx.1
      apply HasDerivAt.hasDerivWithinAt
      convert (hasDerivAt_pow (n+1) x).mul ((du x hx).pow 2) using 1
      simp only [Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
      field_simp
      ring
    · rw [interior_Ioc]
      intro x hx
      have xp := hx.1
      have eq : (v x/x)^2 + (v x/x)*u x + l*u x^2 = F u v l x / x := by
        unfold F
        field_simp
      have b := eq.le.trans (div_nonpos_of_nonpos_of_nonneg (upper du dv B hb x hx) xp.le)
      apply mul_nonneg (pow_nonneg xp.le _)
      have p : 0 ≤ 3*((n:ℝ)+1) - 2*(4-l) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith only [mul_nonneg p (sq_nonneg (u x)), sq_nonneg (v x/x + 2*u x), b]
  intro x hx
  have e := mg hx (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) hx.2
  simp only [g, h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at e
  by_contra h
  have xp := hx.1
  exact (not_lt.mpr e) (by positivity)

import Arche.Lessons.CircleMaps.Distortion

/-! Denjoy's theorem. -/

namespace Arche.Lessons.CircleMaps.Denjoy
open Set Filter Topology Function Shared Semiconjugacy
noncomputable section

/-- Step 1: the variation of the logarithm of the derivative. -/
lemma logVariation {F : Lift} (cd : ContDiff ℝ 1 F) (pos : ∀ x, 0 < deriv F x) {W : ℝ}
    (h : VariationAtMost (deriv F) W) :
    ∃ V, VariationAtMost (fun x => Real.log (deriv F x)) V := by
  obtain ⟨c,hc,low⟩ := lower (Distortion.cont cd) (fun x => by
    rw [← deriv_comp_add_const, show (fun x => F (x+1)) = fun x => F x + 1 from
      funext F.map_add_one, deriv_add_const]) pos
  have one {s t : ℝ} (hs : c ≤ s) (ht : c ≤ t) : Real.log s - Real.log t ≤ |s - t| / c := by
    have s0 := hc.trans_le hs
    have t0 := hc.trans_le ht
    rw [← Real.log_div s0.ne' t0.ne']
    calc Real.log (s/t) ≤ s/t - 1 := Real.log_le_sub_one_of_pos (div_pos s0 t0)
      _ = (s - t)/t := by field_simp
      _ ≤ |s - t|/t := div_le_div_of_nonneg_right (le_abs_self _) t0.le
      _ ≤ |s - t|/c := div_le_div_of_nonneg_left (abs_nonneg _) hc ht
  refine ⟨W/c, fun m t hm h0 mono h1 => ?_⟩
  refine le_trans ?_ (div_le_div_of_nonneg_right (h m t hm h0 mono h1) hc.le)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => abs_le.mpr ⟨?_, one (low _) (low _)⟩
  have := one (low (t i)) (low (t (i+1)))
  rw [abs_sub_comm] at this
  linarith

/-- Step 2: if `h` is constant on `[a,b]`, the integer translates of the intervals `F^n([a,b])`
do not overlap. -/
lemma separate {F : Lift} (irr : Irrational F.rho) {h : ℝ → ℝ} (H : Solves F h) {a b : ℝ}
    (ab : a < b) (e : h a = h b) (n k m l : ℤ) (no : ¬(n = k ∧ m = l)) :
    (F ^ n) b + m ≤ (F ^ k) a + l ∨ (F ^ k) b + l ≤ (F ^ n) a + m := by
  -- a left end inside another interval is a common point
  have key (n k m l : ℤ) (h1 : (F ^ n) a + m ≤ (F ^ k) a + l) (h2 : (F ^ k) a + l ≤ (F ^ n) b + m) :
      n = k ∧ m = l := by
    let y := (F ^ n)⁻¹ ((F ^ k) a + l - m)
    have hy : (F ^ n) y = (F ^ k) a + l - m := Lift.apply_inv_self _ _
    refine H.apart irr e (x := y) (y := a) ⟨?_,?_⟩ ⟨le_rfl,ab.le⟩ (by rw [hy]; ring)
    · rw [← (F ^ n).strictMono.le_iff_le, hy]; linarith
    · rw [← (F ^ n).strictMono.le_iff_le, hy]; linarith
  by_contra! bad
  obtain ⟨h1,h2⟩ := bad
  rcases le_total ((F ^ n) a + m) ((F ^ k) a + l) with g | g
  · exact no (key n k m l g h1.le)
  · obtain ⟨rfl,rfl⟩ := key k n l m g h2.le
    exact no ⟨rfl,rfl⟩

/-- Step 2: the lengths of finitely many images have a sum at most one. -/
lemma lengths {F : Lift} (irr : Irrational F.rho) {h : ℝ → ℝ} (H : Solves F h) {a b : ℝ}
    (ab : a < b) (e : h a = h b) (S : Finset ℤ) :
    ∑ n ∈ S, ((F ^ n) b - (F ^ n) a) ≤ 1 := by
  have lt (n : ℤ) : (F ^ n) a < (F ^ n) b := (F ^ n).strictMono ab
  have ap := separate irr H ab e
  obtain ⟨m,hm⟩ := place lt (fun i j m l => ap i j m l) 0
  have pack := packed id S (u := fun i => (F ^ i) a + m i) (v := fun i => (F ^ i) b + m i)
    (fun i => by linarith [lt i]) (fun i => (hm i).1)
    (fun i j h => ap i j _ _ fun h' => h h'.1) _ (fun i _ => (hm i).2)
  have hle : (F ^ (0:ℤ)) a ≤ (F ^ (0:ℤ)) a + 1 := by linarith
  have line := (monotone_id.monotoneOn (Icc ((F ^ (0:ℤ)) a) ((F ^ (0:ℤ)) a + 1))).eVariationOn_eq
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
  rw [inter_self] at line
  have := pack.trans line.le
  simp only [id, edist_dist, Real.dist_eq, add_sub_add_right_eq_sub, add_sub_cancel_left] at this
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,
    ENNReal.ofReal_le_ofReal_iff zero_le_one] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) this
  rw [abs_of_pos (sub_pos.mpr (lt n))]

/-- Step 3: at a closest return the two images are not both short. -/
lemma long {F : Lift} (cd : ContDiff ℝ 1 F) (pos : ∀ x, 0 < deriv F x) {V : ℝ} {q : ℕ}
    (low : ∀ x, Real.exp (-V) ≤ deriv F^[q] x * deriv (F ^ (-(q:ℤ))) x) {a b : ℝ} (ab : a < b) :
    2 * Real.exp (-V/2) * (b - a) ≤
      ((F ^ (q:ℤ)) b - (F ^ (q:ℤ)) a) + ((F ^ (-(q:ℤ))) b - (F ^ (-(q:ℤ))) a) := by
  have cF := Distortion.cont cd
  have c1 : Continuous (deriv F^[q]) := by
    rw [funext fun x => (Distortion.powDeriv cd q x).deriv]
    exact continuous_finsetProd _ fun k _ => cF.comp (F.continuous.iterate k)
  have c2 : Continuous (deriv (F ^ (-(q:ℤ)))) := by
    rw [funext fun x => (Distortion.invDeriv cd pos q x).deriv]
    exact (continuous_finsetProd _ fun k _ => cF.comp
      ((F.continuous.iterate k).comp (F ^ (-(q:ℤ))).continuous)).inv₀
      fun x => (Distortion.prod_pos pos q _).ne'
  have i1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x _ => (Distortion.powDeriv cd q x).differentiableAt.hasDerivAt)
    (c1.intervalIntegrable _ _)
  have i2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x _ => (Distortion.invDeriv cd pos q x).differentiableAt.hasDerivAt)
    (c2.intervalIntegrable _ _)
  rw [zpow_natCast, F.coe_pow, ← i1, ← i2, ← intervalIntegral.integral_add
    (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  have const : ∫ _ in a..b, 2 * Real.exp (-V/2) = 2 * Real.exp (-V/2) * (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← const]
  apply intervalIntegral.integral_mono_on ab.le (continuous_const.intervalIntegrable _ _)
    ((c1.add c2).intervalIntegrable _ _)
  intro x _
  have p1 : 0 < deriv F^[q] x := by
    rw [(Distortion.powDeriv cd q x).deriv]; exact Distortion.prod_pos pos q x
  have p2 : 0 < deriv (F ^ (-(q:ℤ))) x := by
    rw [(Distortion.invDeriv cd pos q x).deriv]; exact inv_pos.mpr (Distortion.prod_pos pos q _)
  have sq : Real.exp (-V/2) ^ 2 = Real.exp (-V) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have root : Real.exp (-V/2) ≤ √(deriv F^[q] x * deriv (F ^ (-(q:ℤ))) x) :=
    Real.le_sqrt_of_sq_le (sq.trans_le (low x))
  have mean : 2 * √(deriv F^[q] x * deriv (F ^ (-(q:ℤ))) x) ≤
      deriv F^[q] x + deriv (F ^ (-(q:ℤ))) x := by
    rw [Real.sqrt_mul p1.le]
    have := sq_nonneg (√(deriv F^[q] x) - √(deriv (F ^ (-(q:ℤ))) x))
    rw [sub_sq, Real.sq_sqrt p1.le, Real.sq_sqrt p2.le] at this
    linarith
  change 2 * Real.exp (-V/2) ≤ deriv F^[q] x + deriv (F ^ (-(q:ℤ))) x
  linarith

/-- Steps 2 and 3: the function `h` is strictly increasing. -/
lemma increasing {F : Lift} (cd : ContDiff ℝ 1 F) (pos : ∀ x, 0 < deriv F x)
    (irr : Irrational F.rho) {W : ℝ} (hW : VariationAtMost (deriv F) W) {h : ℝ → ℝ}
    (H : Solves F h) : StrictMono h := by
  by_contra no
  obtain ⟨a,b,ab,e⟩ := H.flat no
  obtain ⟨V,hV⟩ := logVariation cd pos hW
  obtain ⟨bd,inf⟩ := Distortion.distortion F cd pos irr V hV
  let len (n : ℤ) : ℝ := (F ^ n) b - (F ^ n) a
  have sm : Summable len := summable_of_sum_le
    (fun n => (sub_pos.mpr ((F ^ n).strictMono ab)).le) (lengths irr H ab e)
  let C := Real.exp (-V/2) * (b - a)
  have hC : 0 < C := mul_pos (Real.exp_pos _) (sub_pos.mpr ab)
  have ev : ∀ᶠ n in cofinite, len n < C := sm.tendsto_cofinite_zero.eventually (gt_mem_nhds hC)
  have ev1 : ∀ᶠ q : ℕ in cofinite, len q < C :=
    (Nat.cast_injective (R := ℤ)).tendsto_cofinite.eventually ev
  have ev2 : ∀ᶠ q : ℕ in cofinite, len (-(q:ℤ)) < C :=
    (neg_injective.comp (Nat.cast_injective (R := ℤ))).tendsto_cofinite.eventually ev
  obtain ⟨q,⟨p,hq⟩,h1,h2⟩ :=
    ((frequently_cofinite_iff_infinite.mpr inf).and_eventually (ev1.and ev2)).exists
  have := long cd pos (fun x => (bd q p hq x).1) ab
  change 2 * Real.exp (-V/2) * (b - a) ≤ len q + len (-(q:ℤ)) at this
  have : 2 * C ≤ len q + len (-(q:ℤ)) := by
    rw [show 2 * C = 2 * Real.exp (-V/2) * (b - a) by simp only [C]; ring]; exact this
  linarith

/-- Step 4: two continuous derivatives give bounded variation. -/
lemma twice {F : Lift} (cd : ContDiff ℝ 2 F) : ∃ W, VariationAtMost (deriv F) W := by
  have c1 : ContDiff ℝ 1 (deriv F) := by
    have : ContDiff ℝ (1+1) F := by norm_num; exact cd
    exact (contDiff_succ_iff_deriv.mp this).2.2
  obtain ⟨W,hW⟩ := isCompact_Icc (a := (0:ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    (c1.continuous_deriv le_rfl).continuousOn
  have W0 : 0 ≤ W := (norm_nonneg _).trans (hW 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨W, fun m t hm h0 mono h1 => ?_⟩
  have grow (i k : ℕ) (ik : i ≤ k) : k ≤ m → t i ≤ t k := by
    induction k, ik using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih => exact fun hk => (ih (by omega)).trans (mono k (by omega))
  have up (i : ℕ) (hi : i ≤ m) : 0 ≤ t i := h0.trans (grow 0 i (Nat.zero_le _) hi)
  have down (i : ℕ) (hi : i ≤ m) : t i ≤ 1 := (grow i m hi le_rfl).trans h1
  calc ∑ i ∈ Finset.range m, |deriv F (t (i+1)) - deriv F (t i)|
      ≤ ∑ i ∈ Finset.range m, W * (t (i+1) - t i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi := Finset.mem_range.mp hi
        have := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := deriv F) (C := W)
          (fun x _ => c1.differentiable one_ne_zero x) hW
          (x := t i) (y := t (i+1)) ⟨up i hi.le,down i hi.le⟩ ⟨up _ hi,down _ hi⟩
        rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (mono i hi))] at this
    _ = W * (t m - t 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ W := by nlinarith

/-- top.circle-maps.denjoy.proof -/
theorem denjoy (F : Lift) (pos : ∀ x, 0 < deriv F x) (irr : Irrational F.rho) :
    ((ContDiff ℝ 1 F ∧ ∃ W, VariationAtMost (deriv F) W) →
      (∃ φ, Conjugates F φ) ∧ ∀ z, DenseOrbit F z) ∧
    (ContDiff ℝ 2 F → (∃ φ, Conjugates F φ) ∧ ∀ z, DenseOrbit F z) := by
  have main (h : ContDiff ℝ 1 F ∧ ∃ W, VariationAtMost (deriv F) W) :
      (∃ φ, Conjugates F φ) ∧ ∀ z, DenseOrbit F z := by
    obtain ⟨cd,W,hW⟩ := h
    obtain ⟨⟨h,ch,H⟩,all⟩ := semiconjugacy F irr
    obtain ⟨_,_,conj,dense,_⟩ := all h ch H
    have c := conj.mp (increasing cd pos irr hW H)
    exact ⟨c, dense c⟩
  exact ⟨main, fun cd => main ⟨cd.of_le (by norm_num), twice cd⟩⟩

end
end Arche.Lessons.CircleMaps.Denjoy

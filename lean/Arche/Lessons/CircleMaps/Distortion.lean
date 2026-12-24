import Arche.Lessons.CircleMaps.Semiconjugacy

/-! Denjoy's inequality at the times of closest return. -/

namespace Arche.Lessons.CircleMaps.Distortion
open Set Filter Topology Function Shared
noncomputable section

/-- `q ≥ 1` is a time of closest return: `|qα-p|` is less than `1/2` and less than all
`|jα-m|` with `1 ≤ j < q`. -/
def Closest (r : ℝ) (q : ℕ) (p : ℤ) : Prop :=
  1 ≤ q ∧ (∀ (j : ℕ) (m : ℤ), 1 ≤ j → j < q → |q * r - p| < |j * r - m|) ∧ |q * r - p| < 1/2

section derivatives
variable {F : Lift} (cd : ContDiff ℝ 1 F) (pos : ∀ x, 0 < deriv F x)
include cd

lemma has (x : ℝ) : HasDerivAt F (deriv F x) x :=
  (cd.differentiable one_ne_zero x).hasDerivAt

lemma cont : Continuous (deriv F) := cd.continuous_deriv le_rfl

/-- The chain rule for `F^q`. -/
lemma powDeriv (q : ℕ) (x : ℝ) :
    HasDerivAt F^[q] (∏ k ∈ Finset.range q, deriv F (F^[k] x)) x := by
  induction q with
  | zero => simpa using hasDerivAt_id x
  | succ q ih =>
    rw [Finset.prod_range_succ, mul_comm, iterate_succ']
    exact (has cd _).comp x ih

omit cd in
lemma prod_pos (pos : ∀ x, 0 < deriv F x) (q : ℕ) (x : ℝ) :
    0 < ∏ k ∈ Finset.range q, deriv F (F^[k] x) := Finset.prod_pos fun _ _ => pos _

include pos in
/-- The derivative of the inverse of `F^q`. -/
lemma invDeriv (q : ℕ) (x : ℝ) : HasDerivAt (F ^ (-(q:ℤ)))
    (∏ k ∈ Finset.range q, deriv F (F^[k] ((F ^ (-(q:ℤ))) x)))⁻¹ x := by
  apply HasDerivAt.of_local_left_inverse (f := F^[q]) (F ^ (-(q:ℤ))).continuous.continuousAt
    (powDeriv cd q _) (prod_pos pos q _).ne'
  filter_upwards with y
  rw [← F.pow_apply, ← zpow_natCast, ← F.zpow_add_apply]
  simp

include pos in
/-- Step 1: the logarithm of the product as a sum of differences. -/
lemma logarithm (q : ℕ) (x : ℝ) :
    0 < deriv F^[q] x * deriv (F ^ (-(q:ℤ))) x ∧
    Real.log (deriv F^[q] x * deriv (F ^ (-(q:ℤ))) x) = ∑ k ∈ Finset.range q,
      (Real.log (deriv F ((F ^ (k:ℤ)) x)) - Real.log (deriv F ((F ^ ((k:ℤ)-q)) x))) := by
  rw [(powDeriv cd q x).deriv, (invDeriv cd pos q x).deriv]
  have a := prod_pos pos q x
  have b := prod_pos pos q ((F ^ (-(q:ℤ))) x)
  refine ⟨mul_pos a (inv_pos.mpr b), ?_⟩
  rw [Real.log_mul a.ne' (inv_pos.mpr b).ne', Real.log_inv, Real.log_prod fun _ _ => (pos _).ne',
    Real.log_prod fun _ _ => (pos _).ne', ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← F.pow_apply, ← F.pow_apply, ← zpow_natCast, ← F.zpow_add_apply, ← sub_eq_add_neg]

end derivatives

/-- Step 2: the intervals between `F^k(x)` and `F^(k-q)(x)+p`, moved by integers,
do not overlap. -/
lemma separate {F : Lift} (irr : Irrational F.rho) {q : ℕ} {p : ℤ} (c : Closest F.rho q p)
    (x : ℝ) : ∃ u v : Fin q → ℝ, (∀ k, u k < v k) ∧
    (∀ k, (u k = (F ^ (k:ℤ)) x ∧ v k = (F ^ ((k:ℤ)-q)) x + p) ∨
      (v k = (F ^ (k:ℤ)) x ∧ u k = (F ^ ((k:ℤ)-q)) x + p)) ∧
    ∀ k j (m l : ℤ), ¬(k = j ∧ m = l) → v k + m ≤ u j + l ∨ v j + l ≤ u k + m := by
  obtain ⟨hq,best,half⟩ := c
  have ord := Semiconjugacy.order F irr x
  -- numbers at a distance less than `|qα-p|` belong to the same pair
  have key (k j : Fin q) (m l : ℤ)
      (h : |((k:ℕ):ℝ) * F.rho + m - (((j:ℕ):ℝ) * F.rho + l)| < |q * F.rho - p|) :
      k = j ∧ m = l := by
    rcases lt_trichotomy (k:ℕ) (j:ℕ) with g | g | g
    · exfalso
      have := best (j - k) (m - l) (by omega) (by omega)
      rw [Nat.cast_sub g.le] at this
      rw [abs_sub_comm] at h
      push_cast at this
      apply h.not_gt
      convert this using 2
      ring
    · refine ⟨Fin.ext g, ?_⟩
      rw [g, add_sub_add_left_eq_sub] at h
      have := h.trans half
      have : |((m - l : ℤ):ℝ)| < 1 := by push_cast; linarith
      have : |m - l| < 1 := by exact_mod_cast this
      rw [Int.abs_lt_one_iff] at this
      omega
    · exfalso
      have := best (k - j) (l - m) (by omega) (by omega)
      rw [Nat.cast_sub g.le] at this
      push_cast at this
      apply h.not_gt
      convert this using 2
      ring
  have ne : q * F.rho - p ≠ 0 :=
    sub_ne_zero.mpr ((irr.natCast_mul (by omega)).ne_int p)
  rcases ne.lt_or_gt with s | s
  · rw [abs_of_neg s] at key
    refine ⟨fun k => (F ^ (k:ℤ)) x, fun k => (F ^ ((k:ℤ)-q)) x + p, fun k => ?_,
      fun k => Or.inl ⟨rfl,rfl⟩, fun k j m l no => ?_⟩
    · have := (ord k 0 (k-q) p).mpr (by push_cast; linarith)
      simpa using this
    · by_contra! h
      obtain ⟨h1,h2⟩ := h
      have h1 := (ord j l (k-q) (p+m)).mp (by push_cast; linarith)
      have h2 := (ord k m (j-q) (p+l)).mp (by push_cast; linarith)
      push_cast at h1 h2
      exact no (key k j m l (abs_lt.mpr ⟨by linarith, by linarith⟩))
  · rw [abs_of_pos s] at key
    refine ⟨fun k => (F ^ ((k:ℤ)-q)) x + p, fun k => (F ^ (k:ℤ)) x, fun k => ?_,
      fun k => Or.inr ⟨rfl,rfl⟩, fun k j m l no => ?_⟩
    · have := (ord (k-q) p k 0).mpr (by push_cast; linarith)
      simpa using this
    · by_contra! h
      obtain ⟨h1,h2⟩ := h
      have h1 := (ord (j-q) (p+l) k m).mp (by push_cast; linarith)
      have h2 := (ord (k-q) (p+m) j l).mp (by push_cast; linarith)
      push_cast at h1 h2
      exact no (key k j m l (abs_lt.mpr ⟨by linarith, by linarith⟩))

/-- The variation of a function with period one does not depend on the period. -/
lemma period {g : ℝ → ℝ} (P : Periodic g 1) (c : ℝ) :
    eVariationOn g (Icc c (c+1)) ≤ eVariationOn g (Icc 0 1) := by
  have move (a b : ℝ) (m : ℤ) : eVariationOn g (Icc (a+m) (b+m)) = eVariationOn g (Icc a b) := by
    have h := eVariationOn.comp_eq_of_monotoneOn g (t := Icc a b) (fun x => x + (m:ℝ))
      (fun x _ y _ h => by simpa using h)
    rw [image_add_const_Icc] at h
    rw [← h]
    congr 1
    funext x
    have := P.int_mul m x
    rwa [mul_one] at this
  have h1 := Int.le_ceil c
  have h2 := (Int.ceil_lt_add_one c).le
  have join {a b d : ℝ} (h : a ≤ b) (h' : b ≤ d) :
      eVariationOn g (Icc a b) + eVariationOn g (Icc b d) = eVariationOn g (Icc a d) := by
    simpa using eVariationOn.Icc_add_Icc g (s := univ) h h' (mem_univ b)
  have e1 := move c ⌈c⌉ 1
  have e2 := move 0 1 ⌈c⌉
  rw [← join h1 h2, ← e1, ← e2, add_comm, Int.cast_one, zero_add, add_comm (1:ℝ),
    join h2 (by linarith)]

/-- The text's bound on sums bounds the variation. -/
lemma variation {g : ℝ → ℝ} {V : ℝ} (h : VariationAtMost g V) :
    0 ≤ V ∧ eVariationOn g (Icc 0 1) ≤ ENNReal.ofReal V := by
  have z : 0 ≤ V := by
    simpa using h 1 (fun _ => 0) le_rfl le_rfl (fun _ _ => le_rfl) zero_le_one
  refine ⟨z, iSup_le ?_⟩
  rintro ⟨m,t,mono,mem⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have := h m t hm (mem 0).1 (fun i _ => mono (Nat.le_succ i)) (mem m).2
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal this)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  exact Finset.sum_congr rfl fun i _ => by rw [edist_dist, Real.dist_eq]

/-- Step 3. -/
lemma bound {F : Lift} (cd : ContDiff ℝ 1 F) (pos : ∀ x, 0 < deriv F x)
    (irr : Irrational F.rho) {V : ℝ} (hV : VariationAtMost (fun x => Real.log (deriv F x)) V)
    {q : ℕ} {p : ℤ} (c : Closest F.rho q p) (x : ℝ) :
    Real.exp (-V) ≤ deriv F^[q] x * deriv (F ^ (-(q:ℤ))) x ∧
      deriv F^[q] x * deriv (F ^ (-(q:ℤ))) x ≤ Real.exp V := by
  let g := fun x => Real.log (deriv F x)
  have P : Periodic g 1 := fun x => by
    have : deriv F (x+1) = deriv F x := by
      rw [← deriv_comp_add_const, show (fun x => F (x+1)) = fun x => F x + 1 from
        funext F.map_add_one, deriv_add_const]
    simp only [g, this]
  have Pi (y : ℝ) (m : ℤ) : g (y + m) = g y := by
    have := P.int_mul m y
    rwa [mul_one] at this
  obtain ⟨hp,hl⟩ := logarithm cd pos q x
  obtain ⟨u,v,lt,ends,ap⟩ := separate irr c x
  obtain ⟨m,hm⟩ := place lt ap ⟨0,c.1⟩
  have pack := packed g Finset.univ (u := fun i => u i + m i) (v := fun i => v i + m i)
    (fun i => by linarith [lt i]) (fun i => (hm i).1) (fun i j h => ap i j _ _ fun h' => h h'.1)
    _ (fun i _ => (hm i).2)
  obtain ⟨V0,hV⟩ := variation hV
  have total := (pack.trans (period P _)).trans hV
  simp only [Pi, edist_dist, Real.dist_eq] at total
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,
    ENNReal.ofReal_le_ofReal_iff V0] at total
  have small : |Real.log (deriv F^[q] x * deriv (F ^ (-(q:ℤ))) x)| ≤ V := by
    rw [hl, Finset.sum_range (fun k => Real.log (deriv F ((F ^ (k:ℤ)) x)) -
      Real.log (deriv F ((F ^ ((k:ℤ)-q)) x)))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) total)
    refine Finset.sum_congr rfl fun k _ => ?_
    change |g _ - g _| = _
    rcases ends k with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a, b, Pi, abs_sub_comm]
    · rw [a, b, Pi]
  obtain ⟨a,b⟩ := abs_le.mp small
  exact ⟨(Real.le_log_iff_exp_le hp).mp a, (Real.log_le_iff_le_exp hp).mp b⟩

/-- Step 4: infinitely many closest returns. -/
lemma returns {r : ℝ} (irr : Irrational r) : {q : ℕ | ∃ p, Closest r q p}.Infinite := by
  let d (q : ℕ) : ℝ := |q * r - round (q * r)|
  have dpos (q : ℕ) (hq : 1 ≤ q) : 0 < d q :=
    abs_pos.mpr (sub_ne_zero.mpr ((irr.natCast_mul (by omega)).ne_int _))
  apply infinite_of_not_bddAbove
  rintro ⟨N,hN⟩
  have low : ∃ e > 0, e ≤ 1/4 ∧ ∀ j, 1 ≤ j → j ≤ N → e ≤ d j := by
    clear hN
    induction N with
    | zero => exact ⟨1/4, by norm_num, le_rfl, fun j a b => by omega⟩
    | succ N ih =>
      obtain ⟨e,he,h4,h⟩ := ih
      refine ⟨min e (d (N+1)), lt_min he (dpos _ (by omega)), (min_le_left _ _).trans h4,
        fun j a b => ?_⟩
      rcases b.lt_or_eq with b | rfl
      · exact (min_le_left _ _).trans (h j a (by omega))
      · exact min_le_right _ _
  obtain ⟨e,he,h4,h⟩ := low
  have ex : ∃ q : ℕ, 1 ≤ q ∧ d q < e := by
    obtain ⟨n,m,hn,a,b⟩ := Approximation.Kronecker.smallSteps irr (neg_lt_self he)
    obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hn)
    refine ⟨q, by exact_mod_cast hn, (round_le _ m).trans_lt (abs_lt.mpr ⟨?_,?_⟩)⟩
    · simpa using a
    · simpa using b
  classical
  obtain ⟨h1,h2⟩ := Nat.find_spec ex
  have big : ¬ Nat.find ex ≤ N := fun l => (h _ h1 l).not_gt h2
  apply big
  apply hN
  refine ⟨round ((Nat.find ex : ℕ) * r), h1, fun j m a b => ?_, by change d _ < _; linarith⟩
  have := Nat.find_min ex b
  push Not at this
  exact (h2.trans_le (this a)).trans_le (round_le _ m)

/-- top.circle-maps.distortion.proof -/
theorem distortion (F : Lift) (cd : ContDiff ℝ 1 F) (pos : ∀ x, 0 < deriv F x)
    (irr : Irrational F.rho) (V : ℝ)
    (hV : VariationAtMost (fun x => Real.log (deriv F x)) V) :
    (∀ (q : ℕ) (p : ℤ), Closest F.rho q p → ∀ x,
      Real.exp (-V) ≤ deriv F^[q] x * deriv (F ^ (-(q:ℤ))) x ∧
      deriv F^[q] x * deriv (F ^ (-(q:ℤ))) x ≤ Real.exp V) ∧
    {q : ℕ | ∃ p, Closest F.rho q p}.Infinite :=
  ⟨fun _ _ c x => bound cd pos irr hV c x, returns irr⟩

end
end Arche.Lessons.CircleMaps.Distortion

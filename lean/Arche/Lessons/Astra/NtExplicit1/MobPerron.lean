import Arche.Lessons.Astra.NtExplicit1.Shared
import Arche.Lessons.ExplicitFormula.FormulaSum

/-! The truncated Perron integral for the summatory Möbius function.
Adapted from FormulaSum. The weights have norm at most one, so even the
terms in the middle range cost just one logarithm. -/

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.NtExplicit1.MobPerron
open Set Filter Complex MeasureTheory
open scoped Topology Real
open Arche.Lessons.ExplicitFormula
open FormulaSum (ab abBounds abPow logPos logLower err farTerm)
open Arche.Lessons.Astra.NtExplicit1.Shared
local notation "ζ" => riemannZeta
local notation "μ₀" => ArithmeticFunction.moebius
variable {x T : ℝ}

/-- The integral over the line. -/
def line (x c T : ℝ) : ℂ := 1 / (2 * π * I) *
  (I * ∫ t in (-T)..T, (ζ (c + t * I))⁻¹ * Perron.f x (c + t * I))

/-- The series is uniformly convergent on the segment and is integrated term by term. -/
lemma exchange (hx : 0 < x) {c : ℝ} (hc : 1 < c) :
    HasSum (fun n : ℕ => (μ₀ n : ℂ) * Perron.J c T (x / n)) (line x c T) := by
  have cr : ∀ t : ℝ, (c + t * I : ℂ).re = c := fun t => by simp
  have nz : ∀ t : ℝ, (c + t * I : ℂ) ≠ 0 := fun t h => by
    have := cr t; rw [h] at this; simp at this; linarith
  have cn : ∀ t : ℝ, c ≤ ‖(c + t * I : ℂ)‖ := fun t => by
    have := re_le_norm (c + t * I : ℂ); rwa [cr] at this
  let F := fun (n : ℕ) (t : ℝ) => (μ₀ n : ℂ) * Perron.f (x / n) (c + t * I)
  let b := fun n : ℕ => ‖(μ₀ n : ℂ)‖ / (n : ℝ) ^ c * (x ^ c / c)
  have F0 (t : ℝ) : F 0 t = 0 := by simp [F]
  have bound (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ b n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [F0]; simp [b]
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [F, b]
    rw [norm_mul, Perron.fNorm (by positivity), cr, Real.div_rpow hx.le n0.le]
    calc _ ≤ ‖(μ₀ n : ℂ)‖ * (x ^ c / (n : ℝ) ^ c / c) := by gcongr; exact cn t
      _ = _ := by ring
  have S : Summable fun n : ℕ => ‖(μ₀ n : ℂ)‖ / (n : ℝ) ^ c := by
    refine (series (s := c) (by simpa using hc)).summable.norm.congr
      fun n => ?_
    rw [norm_div]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [norm_natCast_cpow_of_pos hn, ofReal_re]
  have fm (y : ℝ) (hy : 0 < y) : Continuous fun t : ℝ => Perron.f y (c + t * I) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact ContinuousAt.comp (g := Perron.f y) (f := fun t : ℝ => (c : ℂ) + t * I)
      (Perron.fDiff hy (nz t)).continuousAt (by fun_prop)
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := -T)
    (b := T) (F := F) (f := fun t : ℝ => (ζ (c + t * I))⁻¹ *
      Perron.f x (c + t * I)) (fun n _ => b n) (fun n => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [show F 0 = fun _ => 0 from funext F0]; exact aestronglyMeasurable_const
        · have n0 : (0 : ℝ) < n := by exact_mod_cast hn
          exact ((fm _ (div_pos hx n0)).const_mul _).aestronglyMeasurable)
    (fun n => .of_forall fun t _ => bound n t) (.of_forall fun _ _ => S.mul_right _)
    (by simp) (.of_forall fun t _ => by
      refine ((series (s := c + t * I) (by rw [cr]; exact hc)).mul_right _).congr_fun fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [F0]; simp
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [F, Perron.f]
      rw [ofReal_div, ofReal_natCast, ← ofReal_natCast, Complex.div_cpow_ofReal_nonneg hx.le n0.le]
      ring)
  rw [line, ← mul_assoc]
  refine (H.mul_left (1 / (2 * π * I) * I)).congr_fun fun n => ?_
  simp only [F, Perron.J]
  rw [intervalIntegral.integral_const_mul]; ring

lemma mobSum (hx : 0 < x) (no : ∀ n : ℕ, (n : ℝ) ≠ x) :
    HasSum (fun n : ℕ => (μ₀ n : ℂ) * (Perron.δ (x / n) : ℂ)) (M x : ℂ) := by
  let f := fun n : ℕ => (μ₀ n : ℂ) * (Perron.δ (x / n) : ℂ)
  have val (n : ℕ) (hn : 0 < n) :
      f n = if (n : ℝ) < x then (μ₀ n : ℂ) else 0 := by
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [f,Perron.δ,one_lt_div n0,div_eq_one_iff_eq n0.ne',ite_eq_right (no n).symm]
    split <;> simp
  have e : (M x : ℂ) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n := by
    unfold M
    rw [ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
    rw [val n h1,ite_eq_left (((Nat.le_floor_iff hx.le).mp h2).lt_of_ne (no n))]
    simp
  rw [e]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · simp
  have gt : x < n := not_le.mp fun h => hn (Finset.mem_Icc.mpr ⟨h1,Nat.le_floor h⟩)
  change f n = 0
  rw [val n h1,ite_eq_right gt.not_gt]

lemma weight (n : ℕ) : ‖(μ₀ n : ℂ)‖ ≤ 1 := by
  rw [← ofReal_intCast,norm_real,Real.norm_eq_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

/-- The factor left after removing the pole stays bounded on [1,3]. -/
lemma zeta_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    (∑' n : ℕ, 1 / (n : ℝ) ^ ab x) ≤ K * Real.log x := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (f := fun c : ℝ => riemannZeta₁ (c : ℂ))
    (differentiable_riemannZeta₁.continuous.comp continuous_ofReal).continuousOn
  refine ⟨K,(norm_nonneg _).trans (hK 1 (by simp)),fun x hx => ?_⟩
  have ⟨c1,c2⟩ := abBounds hx
  have lx := logPos hx
  have eq : ((∑' n : ℕ, 1 / (n : ℝ)^ab x : ℝ) : ℂ) = ζ (ab x) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using c1),ofReal_tsum]
    simp only [one_div, ofReal_inv, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast]
  have ne : (ab x : ℂ) ≠ 1 := by exact_mod_cast c1.ne'
  have pos : 0 < ab x - 1 := sub_pos.mpr c1
  calc
    _ ≤ ‖((∑' n : ℕ, 1 / (n : ℝ)^ab x : ℝ) : ℂ)‖ := by rw [norm_real]; exact le_abs_self _
    _ = ‖riemannZeta₁ (ab x)‖ * Real.log x := by
      rw [eq,riemannZeta_eq_inv_sub_mul ne,norm_mul,norm_inv,← ofReal_one,
        ← ofReal_sub,norm_real,Real.norm_of_nonneg pos.le,ab,add_sub_cancel_left,one_div,
        inv_inv,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hK _ ⟨c1.le,by linarith⟩) (by linarith)

/-- The members with `n` near `x`. -/
lemma nearTerm (hx : 2 ≤ x) (hT : 0 < T) {n : ℕ} (h1 : 3/4 * x < n) (h2 : (n : ℝ) < 5/4 * x)
    (h3 : (n : ℝ) ≠ x) : err x T n ≤
      6 * min 1 (x / (T * |x - n|)) := by
  have x0 : 0 < x := by linarith
  have lx := logPos hx
  have n0 : (0 : ℝ) < n := by linarith
  have hd : 0 < |x - n| := abs_pos.mpr (sub_ne_zero.mpr h3.symm)
  have ne : x / n ≠ 1 := fun k => h3 ((div_eq_one_iff_eq n0.ne').mp k).symm
  have P := (Perron.perron (by linarith [(abBounds hx).1] : 0 < ab x) hT).1 (x / n)
    (by positivity) ne
  have p3 : (x / n) ^ ab x ≤ 3 := by
    have b : x / n ≤ 4/3 := by rw [div_le_iff₀ n0]; linarith
    calc (x / n) ^ ab x ≤ (4/3 : ℝ) ^ ab x :=
          Real.rpow_le_rpow (by positivity) b (by linarith [(abBounds hx).1])
      _ ≤ (4/3 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [(abBounds hx).2])
      _ ≤ 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have m : min 1 (1 / (T * |Real.log (x / n)|)) ≤ 2 * min 1 (x / (T * |x - n|)) := by
    have L := logLower x0 n0 h2
    rw [mul_min_of_nonneg _ _ zero_le_two]
    refine min_le_min (by norm_num) ?_
    calc 1 / (T * |Real.log (x / n)|) ≤ 1 / (T * (|x - n| / (2 * x))) := by gcongr
      _ = _ := by field_simp
  refine (P.trans (mul_le_mul p3 m (le_min zero_le_one (by positivity)) (by norm_num))).trans ?_
  exact le_of_eq (by ring)

/-- Bound the two closest terms directly, then sum harmonically on either side. -/
lemma nearSum (hx : 2 ≤ x) (hT : 0 < T) :
    ∑ n ∈ (Finset.range (⌊2 * x⌋₊ + 1)).filter (fun n : ℕ => 3/4 * x < n ∧ (n : ℝ) < 5/4 * x ∧
      (n : ℝ) ≠ x), err x T n ≤
      12 + 36 * (x * Real.log x / T) := by
  classical
  have x0 : 0 < x := by linarith
  have lx := logPos hx
  let N := (Finset.range (⌊2 * x⌋₊ + 1)).filter (fun n : ℕ => 3/4 * x < n ∧ (n : ℝ) < 5/4 * x ∧
      (n : ℝ) ≠ x)
  let g := fun n : ℕ => if n ∈ N then err x T n else 0
  have g0 (n : ℕ) : 0 ≤ g n := by
    simp only [g]; split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have first (n : ℕ) : g n ≤ 6 := by
    by_cases hn : n ∈ N
    · simp only [g, ite_eq_left hn]
      obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hn
      exact (nearTerm hx hT h1 h2 h3).trans (by linarith [min_le_left (1:ℝ) (x / (T * |x - n|))])
    · simp only [g, ite_eq_right hn]; norm_num
  have further (n k : ℕ) (hk : 0 < k) (h : (k : ℝ) ≤ |x - n|) :
      g n ≤ 6 * (x / T) * (1 / k) := by
    have k0 : (0 : ℝ) < k := by exact_mod_cast hk
    by_cases hn : n ∈ N
    · simp only [g, ite_eq_left hn]
      obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hn
      refine (nearTerm hx hT h1 h2 h3).trans ?_
      rw [mul_assoc (6)]
      refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by linarith)
      rw [div_mul_div_comm, mul_one]
      gcongr
    · simp only [g, ite_eq_right hn]; positivity
  let a := ⌊x⌋₊ + 1
  let b := ⌈x⌉₊ - 1
  let K := Finset.Icc 1 ⌊x⌋₊
  have ax : x < a := by simp only [a]; push_cast; exact Nat.lt_floor_add_one x
  have c1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr x0
  have bx : (b : ℝ) < x := by
    have := Nat.ceil_lt_add_one x0.le
    simp only [b]; rw [Nat.cast_sub c1]; push_cast; linarith
  have cover : N ⊆ ({a} ∪ {b}) ∪ (K.image (fun k => a + k) ∪ K.image fun k => b - k) := by
    intro n hn
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hn
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, K, Finset.mem_Icc]
    rcases lt_or_gt_of_ne h3 with h | h
    · have nb : n ≤ b := by
        have := Nat.lt_ceil.mpr h
        simp only [b]; omega
      rcases nb.eq_or_lt with e | e
      · exact .inl (.inr e)
      · refine .inr (.inr ⟨b - n, ⟨by omega, Nat.le_floor ?_⟩, by omega⟩)
        rw [Nat.cast_sub nb]; linarith
    · have na : a ≤ n := (Nat.floor_lt x0.le).mpr h
      rcases na.eq_or_lt with e | e
      · exact .inl (.inl e.symm)
      · refine .inr (.inl ⟨n - a, ⟨by omega, Nat.le_floor ?_⟩, by omega⟩)
        rw [Nat.cast_sub na]; linarith
  have harm : ∑ k ∈ K, (1 : ℝ) / k ≤ 3 * Real.log x := by
    have h := harmonic_le_one_add_log ⌊x⌋₊
    have e : ∑ k ∈ K, (1 : ℝ) / k = (harmonic ⌊x⌋₊ : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; simp [K]
    have : Real.log ⌊x⌋₊ ≤ Real.log x := Real.log_le_log
      (by exact_mod_cast Nat.floor_pos.mpr (by linarith)) (Nat.floor_le x0.le)
    rw [e]; linarith
  have B : ∀ (φ : ℕ → ℕ), (∀ k ∈ K, (φ k ∈ N) → (k : ℝ) ≤ |x - φ k|) →
      ∑ n ∈ K.image φ, g n ≤ 18 * (x * Real.log x / T) := by
    intro φ hφ
    have im : ∑ n ∈ K.image φ, g n ≤ ∑ k ∈ K, g (φ k) :=
      Finset.sum_image_le_of_nonneg fun n _ => g0 n
    refine im.trans ?_
    calc ∑ k ∈ K, g (φ k) ≤ ∑ k ∈ K, 6 * (x / T) * (1 / k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          by_cases h : φ k ∈ N
          · exact further _ k (Finset.mem_Icc.mp hk).1 (hφ k hk h)
          · simp only [g, ite_eq_right h]; positivity
      _ ≤ 6 * (x / T) * (3 * Real.log x) := by
          rw [← Finset.mul_sum]; gcongr
      _ = _ := by ring
  have B1 := B (fun k => a + k) fun k _ _ => by
    rw [abs_sub_comm]; push_cast
    exact le_trans (by linarith) (le_abs_self _)
  have B2 := B (fun k => b - k) fun k _ hN => by
    obtain ⟨-, h1, -, -⟩ := Finset.mem_filter.mp hN
    have kb : k ≤ b := by
      by_contra h
      rw [show b - k = 0 by omega] at h1
      push_cast at h1; linarith
    rw [Nat.cast_sub kb]
    exact le_trans (by linarith) (le_abs_self _)
  have e : ∑ n ∈ N, err x T n = ∑ n ∈ N, g n :=
    Finset.sum_congr rfl fun n hn => by simp only [g, ite_eq_left hn]
  change ∑ n ∈ N, _ ≤ _
  rw [e]
  have un (A B : Finset ℕ) : ∑ n ∈ A ∪ B, g n ≤ ∑ n ∈ A, g n + ∑ n ∈ B, g n := by
    rw [← Finset.sum_union_inter]
    linarith [Finset.sum_nonneg fun n (_ : n ∈ A ∩ B) => g0 n]
  refine (Finset.sum_le_sum_of_subset_of_nonneg cover fun n _ _ => g0 n).trans ?_
  have u1 := un ({a} ∪ {b}) (K.image (fun k => a + k) ∪ K.image fun k => b - k)
  have u2 := un {a} {b}
  have u3 := un (K.image fun k => a + k) (K.image fun k => b - k)
  rw [Finset.sum_singleton, Finset.sum_singleton] at u2
  linarith [first a, first b]


/-- Perron with a single logarithmic loss whenever T ≥ x and x is not an integer. -/
theorem truncated : ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → x ≤ T →
    (∀ n : ℕ, (n : ℝ) ≠ x) →
    ‖(M x : ℂ) - line x (ab x) T‖ ≤ C * Real.log x := by
  obtain ⟨K,K0,hK⟩ := zeta_bound
  refine ⟨5 * Real.exp 1 * K + 54,by positivity,fun x T hx ht no => ?_⟩
  have x0 : 0 < x := by linarith
  have hT := x0.trans_le ht
  have lx := logPos hx
  have c1 := (abBounds hx).1
  have H := (mobSum x0 no).sub (exchange (T := T) x0 c1)
  let N := (Finset.range (⌊2 * x⌋₊ + 1)).filter (fun n : ℕ => 3/4 * x < n ∧ (n : ℝ) < 5/4 * x ∧
      (n : ℝ) ≠ x)
  let far := fun n : ℕ => 1 / (n : ℝ) ^ ab x * (5 * x ^ ab x / T)
  let near := fun n : ℕ => if n ∈ N then err x T n else 0
  have far0 (n : ℕ) : 0 ≤ far n := by unfold far; positivity
  have near0 (n : ℕ) : 0 ≤ near n := by
    unfold near
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have bound (n : ℕ) : ‖(μ₀ n : ℂ) * (Perron.δ (x / n) : ℂ) -
      (μ₀ n : ℂ) * Perron.J (ab x) T (x / n)‖ ≤ far n + near n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using add_nonneg (far0 0) (near0 0)
    rw [← mul_sub,norm_mul,norm_sub_rev]
    refine le_trans (show ‖(μ₀ n : ℂ)‖ * err x T n ≤ err x T n from
      mul_le_of_le_one_left (norm_nonneg _) (weight n)) ?_
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases f : (n : ℝ) ≤ 3/4 * x ∨ 5/4 * x ≤ n
    · refine (farTerm hx hT hn f).trans (le_trans (le_of_eq ?_) (le_add_of_nonneg_right (near0 n)))
      unfold far
      rw [Real.div_rpow x0.le n0.le]
      ring
    · push Not at f
      have mN : n ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
        (Nat.le_floor (by linarith))),f.1,f.2,no n⟩
      rw [show near n = err x T n by simp [near,mN]]
      exact le_add_of_nonneg_left (far0 n)
  have S1 : HasSum far ((∑' n : ℕ, 1 / (n : ℝ) ^ ab x) * (5 * x ^ ab x / T)) :=
    (Real.summable_one_div_nat_rpow.mpr c1).hasSum.mul_right _
  have S2 : HasSum near (∑ n ∈ N, err x T n) := by
    have h : HasSum near (∑ n ∈ N, near n) := hasSum_sum_of_ne_finset_zero fun n hn => by
      simp only [near,ite_eq_right hn]
    rwa [Finset.sum_congr rfl fun n hn => show near n = err x T n by
      simp only [near,ite_eq_left hn]] at h
  have total := H.tsum_eq ▸ tsum_of_norm_bounded (S1.add S2) bound
  have lpos : 0 < Real.log x := by linarith
  have r1 : 5 * x ^ ab x / T ≤ 5 * Real.exp 1 := by
    rw [abPow hx,div_le_iff₀ hT,← mul_assoc]
    gcongr
  have r2 : x * Real.log x / T ≤ Real.log x := by
    rw [div_le_iff₀ hT,mul_comm]
    exact mul_le_mul_of_nonneg_left ht lpos.le
  calc
    _ ≤ _ := total
    _ ≤ K * Real.log x * (5 * Real.exp 1) + (12 + 36 * (x * Real.log x / T)) :=
      add_le_add (mul_le_mul (hK x hx) r1 (by positivity) (by positivity)) (nearSum hx hT)
    _ ≤ _ := by linarith

theorem perron : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → (∀ n : ℕ, (n : ℝ) ≠ x) →
    ‖(M x : ℂ) - line x (ab x) (x+1)‖ ≤ C * Real.log x := by
  obtain ⟨C,hC,h⟩ := truncated
  exact ⟨C,hC,fun x hx => h x (x+1) hx (by linarith)⟩

theorem half : ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (N : ℕ), 2 ≤ x → x = N + 1/2 →
    ‖(M x : ℂ) - line x (ab x) (x+1)‖ ≤ C * Real.log x := by
  obtain ⟨C,hC,h⟩ := perron
  refine ⟨C,hC,fun x N hx he => h x hx (fun n hn => ?_)⟩
  rcases le_or_gt n N with a | a
  · have : (n : ℝ) ≤ N := by exact_mod_cast a
    linarith
  · have : (N : ℝ) + 1 ≤ n := by exact_mod_cast (show N + 1 ≤ n from a)
    linarith

end Arche.Lessons.Astra.NtExplicit1.MobPerron

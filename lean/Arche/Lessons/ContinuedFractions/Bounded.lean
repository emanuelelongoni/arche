import Arche.Lessons.ContinuedFractions.EverySequence
import Arche.Lessons.ContinuedFractions.Comparison
import Arche.Lessons.Ergodic.GaussMap
import Arche.Lessons.Ergodic.Birkhoff

namespace Arche.Lessons.ContinuedFractions.Bounded

open Filter Topology MeasureTheory Set
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.Ergodic
open GaussMap (G X gamma digit)

noncomputable section

/-- The inequality in the definition of a badly approximable number, with the constant c. -/
def Keeps (x c : ℝ) : Prop := ∀ u v : ℤ, 1 ≤ v → c / (v:ℝ)^2 ≤ |x - u / v|

/-- Badly approximable numbers. -/
def Bad (x : ℝ) : Prop := Irrational x ∧ ∃ c : ℝ, 0 < c ∧ Keeps x c

/-- Step 1. The partial quotients of a badly approximable number are less than 1/c. -/
lemma small_digits {x c : ℝ} (h : Irrational x) (hc : 0 < c) (H : Keeps x c) (k : ℕ) :
    (a x (k+1) : ℝ) < 1 / c := by
  have Q := Error.q_pos h k
  have A : (0:ℝ) < a x (k+1) := by exact_mod_cast Error.digit_pos h k
  have L := (H (p x (k+1)) (q x (k+1)) (pos h k).2).trans_lt ((Error.error h).2.2 k).2
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at L
  rw [lt_div_iff₀ hc]
  have Q2 := pow_pos Q 2
  by_contra n
  nlinarith

/-- Step 2. Digits at most M give the constant 1/(M+2). -/
lemma keeps {x : ℝ} (h : Irrational x) {M : ℤ} (H : ∀ k, a x (k+1) ≤ M) :
    0 < 1 / ((M:ℝ)+2) ∧ Keeps x (1 / ((M:ℝ)+2)) := by
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast (Error.digit_pos h 0).trans (H 0)
  refine ⟨by positivity, fun u v hv => ?_⟩
  have V : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  obtain ⟨k, lo, hi⟩ := Comparison.locate h hv
  have Q := Error.q_pos h k
  have A : (1:ℝ) ≤ a x (k+1) := by exact_mod_cast Error.digit_pos h k
  have AM : (a x (k+1):ℝ) ≤ M := by exact_mod_cast H k
  have lo' : (q x (k+1):ℝ) ≤ v := by exact_mod_cast lo
  have scale (w z : ℝ) (hz : 0 < z) : |z * x - w| = z * |x - w / z| := by
    rw [← abs_of_pos hz, ← abs_mul, abs_of_pos hz]
    congr 1
    field_simp
  have one : 1 / ((M+2) * (v:ℝ)) ≤ |v * x - u| := calc
    1 / ((M+2) * (v:ℝ)) ≤ 1 / ((a x (k+1)+2) * (q x (k+1):ℝ)) := by gcongr
    _ = q x (k+1) * (1 / ((a x (k+1)+2) * (q x (k+1):ℝ)^2)) := by field_simp
    _ ≤ q x (k+1) * |x - p x (k+1) / q x (k+1)| :=
      mul_le_mul_of_nonneg_left ((Error.error h).2.2 k).1.le Q.le
    _ = |q x (k+1) * x - p x (k+1)| := (scale _ _ Q).symm
    _ ≤ |v * x - u| := Comparison.compare h k u v (by omega) hi
  rw [scale _ _ V] at one
  have two := div_le_div_of_nonneg_right one V.le
  rw [mul_div_cancel_left₀ _ V.ne'] at two
  refine le_trans (le_of_eq ?_) two
  field_simp

/-- Part (a). -/
theorem criterion {x : ℝ} (h : Irrational x) :
    (∃ c : ℝ, 0 < c ∧ Keeps x c) ↔ ∃ M : ℤ, ∀ k, 1 ≤ k → a x k ≤ M := by
  constructor
  · rintro ⟨c, hc, H⟩
    refine ⟨⌈1/c⌉, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact_mod_cast (small_digits h hc H k).le.trans (Int.le_ceil _)
  · rintro ⟨M, H⟩
    exact ⟨_, keeps h fun k => H (k+1) (by omega)⟩

/-! Step 3: the set has measure zero. -/

/-- The complete quotients are the reciprocals of the orbit under Gauss's map. -/
lemma t_orbit {x : ℝ} (hx : x ∈ X) (k : ℕ) : t x (k+1) = (G^[k] x)⁻¹ := by
  induction k with
  | zero =>
    have F : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1.1.le, hx.1.2⟩
    simp [t, F]
  | succ k ih =>
    rw [t, ih, Function.iterate_succ_apply', one_div]
    rfl

lemma digit_orbit {x : ℝ} (hx : x ∈ X) (k : ℕ) : a x (k+1) = digit (G^[k] x) := by
  have O := (GaussMap.maps.iterate k hx).1.1
  unfold a digit
  rw [t_orbit hx, Int.natCast_floor_eq_floor (by positivity)]

/-- The numbers with first digit j have positive measure. -/
lemma cylinder_pos {j : ℕ} (hj : 1 ≤ j) : gamma {x | digit x = j} ≠ 0 := by
  intro z
  have l := GaussMap.reverseAC z
  have J : (1:ℝ) ≤ j := by exact_mod_cast hj
  have sub : Ioo (1/((j:ℝ)+1)) (1/j) ∩ X ⊆ {x | digit x = j} := by
    rintro x ⟨⟨h1, h2⟩, hx⟩
    have x0 := hx.1.1
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [lt_div_iff₀ (by positivity)] at h2
    refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_, ?_⟩
    · rw [← one_div, le_div_iff₀ x0]; linarith
    · rw [← one_div, div_lt_iff₀ x0]; linarith
  have v : volume (Ioo (1/((j:ℝ)+1)) (1/j)) = 0 := by
    have e : (Ioo (1/((j:ℝ)+1)) (1/j) ∩ X : Set ℝ) =ᵐ[volume] Ioo (1/((j:ℝ)+1)) (1/(j:ℝ)) := by
      filter_upwards [GaussMap.irr] with x hx
      refine ⟨fun h => h.1, fun h => ⟨h, ⟨lt_trans (by positivity) h.1, h.2.trans_le ?_⟩, hx⟩⟩
      exact (div_le_one (by positivity)).mpr J
    rw [← measure_congr e]
    have := measure_mono_null (inter_subset_inter_left X sub) (by
      have := l
      unfold GaussMap.lam at this
      rwa [Measure.restrict_apply' GaussMap.mx] at this)
    rwa [inter_assoc, inter_self] at this
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at v
  exact v.not_gt (one_div_lt_one_div_of_lt (by positivity) (by linarith))

instance : IsProbabilityMeasure gamma := GaussMap.gauss.2.2.2.1

/-- What the proof takes from ana.ergodic.digits: for almost every number in (0,1) every
integer j ≥ 1 occurs among the digits. By the ergodic theorem its frequency is positive. -/
theorem all_digits : ∀ᵐ x ∂gamma, ∀ j : ℕ, 1 ≤ j → ∃ k, digit (G^[k] x) = j := by
  rw [ae_all_iff]
  intro j
  by_cases hj : 1 ≤ j
  swap
  · exact Eventually.of_forall fun x h => absurd h hj
  have mS : MeasurableSet {x | digit x = j} := by
    have : Measurable digit := by unfold digit; fun_prop
    exact this (measurableSet_singleton j)
  let f : ℝ → ℝ := indicator {x | digit x = j} 1
  have fi : Integrable f gamma := (integrable_const (1:ℝ)).indicator mS
  obtain ⟨g, lim, _, _, _, _, erg⟩ := Birkhoff.birkhoff GaussMap.preserves fi
  have ge := erg fun A mA inv => GaussMap.ergodicity A mA fun x _ =>
    show x ∈ G ⁻¹' A ↔ x ∈ A by rw [inv]
  have If : ∫ x, f x ∂gamma ≠ 0 := by
    rw [integral_indicator_one mS]
    exact (measureReal_ne_zero_iff (measure_ne_top _ _)).mpr (cylinder_pos hj)
  filter_upwards [lim, ge] with x hx hg _
  by_contra none
  push Not at none
  have zero : Birkhoff.mean G f x = fun _ => 0 := by
    ext n
    simp [Birkhoff.mean, birkhoffSum, f, none]
  rw [zero, hg] at hx
  exact If (tendsto_nhds_unique hx tendsto_const_nhds)

/-- The numbers with bounded digits in (0,1) form a null set. -/
lemma unit_null : volume {x | x ∈ X ∧ ∃ M : ℤ, ∀ k, a x (k+1) ≤ M} = 0 := by
  have h : ∀ᵐ x ∂(volume.restrict X), ∀ j : ℕ, 1 ≤ j → ∃ k, digit (G^[k] x) = j :=
    GaussMap.reverseAC.ae_le all_digits
  rw [ae_restrict_iff' GaussMap.mx] at h
  refine measure_mono_null ?_ h
  rintro x ⟨hx, M, H⟩ all
  obtain ⟨k, hk⟩ := all hx (M.toNat+1) (by omega)
  have := H k
  rw [digit_orbit hx, hk] at this
  push_cast at this
  omega

/-- Adding an integer changes only the digit with the number 0. -/
lemma translate (x : ℝ) (m : ℤ) (k : ℕ) : a (x - m) (k+1) = a x (k+1) := by
  unfold a
  rw [EverySequence.t_shift, EverySequence.t_shift x]
  have : t (x - m) 1 = t x 1 := by
    change 1 / (x - m - ⌊x - m⌋) = 1 / (x - ⌊x⌋)
    rw [Int.floor_sub_intCast]
    push_cast
    congr 1
    ring
  rw [this]

/-- Part (b). -/
theorem null : volume {x | Bad x} = 0 := by
  let N := {x | x ∈ X ∧ ∃ M : ℤ, ∀ k, a x (k+1) ≤ M}
  have cover : {x | Bad x} ⊆ ⋃ m : ℤ, (fun x => x - (m:ℝ)) ⁻¹' N := by
    rintro x ⟨h, hc⟩
    obtain ⟨M, H⟩ := (criterion h).mp hc
    have I := h.sub_intCast ⌊x⌋
    refine mem_iUnion.mpr ⟨⌊x⌋, ⟨⟨lt_of_le_of_ne (Int.fract_nonneg x) I.ne_zero.symm,
      Int.fract_lt_one x⟩, I⟩, M, fun k => ?_⟩
    rw [translate]
    exact H (k+1) (by omega)
  refine measure_mono_null cover (measure_iUnion_null fun m => ?_)
  simp_rw [sub_eq_add_neg]
  rw [measure_preimage_add_right]
  exact unit_null

/-! Step 4: the set is uncountable. -/

/-- The sequence of digits 0 and then ones and twos. -/
def code (b : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | k+1 => if b k then 2 else 1

lemma code_pos (b : ℕ → Bool) (k : ℕ) : 1 ≤ code b (k+1) := by
  simp only [code]; split_ifs <;> norm_num

/-- The number with these digits. -/
def number (b : ℕ → Bool) : ℝ := (EverySequence.everySequence (code_pos b)).choose

lemma number_spec (b : ℕ → Bool) : Irrational (number b) ∧ ∀ k, a (number b) k = code b k :=
  let h := (EverySequence.everySequence (code_pos b)).choose_spec
  ⟨h.1.2, h.2.1⟩

lemma number_injective : Function.Injective number := by
  intro b c e
  ext k
  have h := (number_spec b).2 (k+1)
  rw [e, (number_spec c).2] at h
  unfold code at h
  cases hb : b k <;> cases hc : c k <;> simp [hb, hc] at h ⊢

lemma number_bad (b : ℕ → Bool) : Bad (number b) := by
  refine ⟨(number_spec b).1, _, keeps (number_spec b).1 (M := 2) fun k => ?_⟩
  rw [(number_spec b).2]
  simp only [code]
  split_ifs <;> norm_num

/-- Part (c). -/
theorem uncountable : ¬ {x | Bad x}.Countable := by
  intro h
  have c := h.preimage_of_injOn (f := number) number_injective.injOn
  rw [show number ⁻¹' {x | Bad x} = univ from eq_univ_of_forall number_bad,
    countable_univ_iff] at c
  -- the diagonal argument for the sequences
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg fun k => !g k k
  have := congrFun hn n
  simp at this

/-- nt.continued-fractions.bounded.proof. An irrational number is badly approximable exactly when
its partial quotients are bounded (a); the set of these numbers has measure 0 (b) and is not
countable (c). -/
theorem bounded :
    (∀ x : ℝ, Irrational x → (Bad x ↔ ∃ M : ℤ, ∀ k, 1 ≤ k → a x k ≤ M)) ∧
    volume {x | Bad x} = 0 ∧ ¬ {x | Bad x}.Countable :=
  ⟨fun _ h => ⟨fun b => (criterion h).mp b.2, fun b => ⟨h, (criterion h).mpr b⟩⟩,
    null, uncountable⟩

end
end Arche.Lessons.ContinuedFractions.Bounded

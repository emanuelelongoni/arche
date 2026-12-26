import Arche.Lessons.Next.N14Ergodic.Strangers
import Arche.Lessons.Next.N14Ergodic.Arcs
import Arche.Lessons.Next.N14Return.Throws
import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! The shift on the rows of tosses of a coin is ergodic for each coin; the row tells the coin; and on
the circle the shift becomes doubling. -/

open MeasureTheory Set Function Filter
open scoped Topology ENNReal symmDiff

namespace Arche.Lessons.Next.N14Ergodic.Coins

open Stretching Strangers Arche.Lessons.Next.N14Return.Throws

/-- The rows of tosses. -/
abbrev Row := ℕ → Fin 2

/-- One toss of the coin that shows `1` with the chance `p`. -/
noncomputable def coin (p : Ioo (0 : ℝ) 1) : Measure (Fin 2) :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0

lemma coin_one (p : Ioo (0 : ℝ) 1) : coin p {1} = ENNReal.ofReal p := by simp [coin]

lemma coin_zero (p : Ioo (0 : ℝ) 1) : coin p {0} = ENNReal.ofReal (1 - p) := by simp [coin]

instance (p : Ioo (0 : ℝ) 1) : IsProbabilityMeasure (coin p) := ⟨by
  have h1 := p.2.1
  have h2 := p.2.2
  simp only [coin, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h1.le (by linarith)]
  simp⟩

/-- The law `μ_p` of independent tosses. -/
noncomputable abbrev μ (p : Ioo (0 : ℝ) 1) : Measure Row := law (coin p)

/-- The rows that begin with the word `w`, which has `k` ones, have the chance `p^k (1-p)^(m-k)`. -/
lemma word (p : Ioo (0 : ℝ) 1) {m : ℕ} (w : Fin m → Fin 2) :
    (μ p).real (piece w) = (p : ℝ) ^ (Finset.univ.filter fun i => w i = 1).card *
      (1 - p : ℝ) ^ (m - (Finset.univ.filter fun i => w i = 1).card) := by
  have h1 := p.2.1
  have h2 := p.2.2
  have e (a : Fin 2) : (coin p {a}).toReal = if a = 1 then (p : ℝ) else 1 - p := by
    fin_cases a
    · simp [coin_zero, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 - p by linarith)]
    · simp [coin_one, ENNReal.toReal_ofReal h1.le]
  have c := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => w i = 1)
  rw [Finset.card_univ, Fintype.card_fin] at c
  rw [Measure.real, law_piece, ENNReal.toReal_prod]
  simp only [e]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    show (Finset.univ.filter fun i => ¬ w i = 1).card =
      m - (Finset.univ.filter fun i => w i = 1).card by omega]

/-- After the first `m` tosses one begins anew: whether `σ^m(x)` is in `A` does not depend on them. -/
lemma anew (p : Ioo (0 : ℝ) 1) {m : ℕ} (w : Fin m → Fin 2) {A : Set Row} (hA : MeasurableSet A) :
    μ p (shift^[m] ⁻¹' A ∩ piece w) = μ p (piece w) * μ p A := by
  have h := congrArg (fun ν => ν A) (map_restrict_box (coin p) fun i => {w i})
  rw [Measure.map_apply (shift_measurable.iterate m) hA,
    Measure.restrict_apply (shift_measurable.iterate m hA), ← piece_eq_box] at h
  exact h

/-- The sets `I_w`. -/
def pieces : Set (Set Row) := {J | ∃ (m : ℕ) (w : Fin m → Fin 2), J = piece w}

/-- Every measurable set can be approximated by disjoint unions of finitely many `I_w`: it can by
sets that depend on finitely many tosses. -/
lemma approximates (p : Ioo (0 : ℝ) 1) : Approximates (μ p) pieces := by
  classical
  intro B hB ε he
  obtain ⟨t, ht, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ p)
    (isSetRing_measurableCylinders (α := fun _ : ℕ => Fin 2))
    ⟨{univ}, countable_singleton _, singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
    generateFrom_measurableCylinders.symm hB (ENNReal.ofReal_pos.2 he)
  rw [measurableCylinders_nat] at ht
  simp only [mem_iUnion, mem_singleton_iff] at ht
  obtain ⟨N, S, -, rfl⟩ := ht
  let F : Finset (Set Row) := ((Finset.univ : Finset (Fin (N + 1) → Fin 2)).filter
    fun w => piece w ⊆ cylinder (Finset.Iic N) S).image piece
  have mF {J} : J ∈ F ↔ ∃ w : Fin (N + 1) → Fin 2, piece w ⊆ cylinder (Finset.Iic N) S ∧ piece w = J := by
    simp [F]
  have hU : ⋃ J ∈ F, J = cylinder (Finset.Iic N) S := by
    ext x
    constructor
    · intro hx
      obtain ⟨J, hJ, hxJ⟩ := mem_iUnion₂.1 hx
      obtain ⟨w, hw, rfl⟩ := mF.1 hJ
      exact hw hxJ
    · intro hx
      refine mem_iUnion₂.2 ⟨piece fun i => x i, mF.2 ⟨_, fun y hy => ?_, rfl⟩, fun i => rfl⟩
      rw [mem_cylinder] at hx ⊢
      convert hx using 1
      ext i
      have := hy ⟨i, by have := Finset.mem_Iic.1 i.2; omega⟩
      exact congrArg Fin.val this
  refine ⟨F, fun J hJ => ?_, fun J hJ K hK h => ?_, ?_⟩
  · obtain ⟨w, -, rfl⟩ := mF.1 hJ
    exact ⟨_, w, rfl⟩
  · obtain ⟨v, -, rfl⟩ := mF.1 hJ
    obtain ⟨w, -, rfl⟩ := mF.1 hK
    exact disjoint_left.2 fun x hv hw => h (by rw [funext fun i => (hv i).symm.trans (hw i)])
  · rw [hU, symmDiff_comm, Measure.real]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hlt

/-- The shift is ergodic for each coin. -/
lemma ergodic (p : Ioo (0 : ℝ) 1) : ZeroOne shift (μ p) := by
  refine stretching (shift_preserves _) pieces ?_ 1 one_pos (approximates p) ?_
  · rintro _ ⟨m, w, rfl⟩
    exact measurableSet_piece w
  · rintro _ ⟨m, w, rfl⟩
    refine ⟨m, fun A hA => le_of_eq ?_⟩
    rw [Measure.real, Measure.real, Measure.real, anew p w hA, ENNReal.toReal_mul]
    ring

/-! ### Different coins -/

/-- The rows in which the share of the ones among the first `n` tosses tends to `p`. -/
def E (p : ℝ) : Set Row :=
  {x | Tendsto (fun n : ℕ => (((Finset.range n).filter fun i => x i = 1).card : ℝ) / n) atTop (𝓝 p)}

lemma first_one (p : Ioo (0 : ℝ) 1) : (μ p).real {x | x 0 = 1} = p := by
  have e : ({x | x 0 = 1} : Set Row) = piece (fun _ : Fin 1 => 1) := by
    ext x
    simp [piece]
  rw [e, word]
  simp

lemma E_eq (p : ℝ) : E p = shareSet shift {x | x 0 = 1} p := by
  ext x
  simp only [E, shareSet, mem_ofPred_eq, share_eq, shift_iterate, zero_add]

lemma measurableSet_first : MeasurableSet ({x | x 0 = 1} : Set Row) :=
  measurable_pi_apply 0 (measurableSet_singleton 1)

lemma measurableSet_E (p : ℝ) : MeasurableSet (E p) := by
  rw [E_eq]
  exact measurableSet_shareSet shift_measurable measurableSet_first p

lemma sure (p : Ioo (0 : ℝ) 1) : μ p (E p) = 1 := by
  refine (mem_ae_iff_prob_eq_one (measurableSet_E p)).1 ?_
  have h := share_tendsto (shift_preserves (coin p)) (ergodic p) measurableSet_first
  rw [first_one, ← E_eq] at h
  exact h

lemma apart {p q : ℝ} (h : p ≠ q) : Disjoint (E p) (E q) :=
  disjoint_left.2 fun _ h1 h2 => h (tendsto_nhds_unique h1 h2)

/-! ### On the circle -/

/-- The number with the binary digits `x₀, x₁, …`. -/
noncomputable def value (x : Row) : ℝ := Real.ofDigits x

lemma measurable_value : Measurable value := Real.continuous_ofDigits.measurable

lemma value_mem (x : Row) : value x ∈ Icc (0 : ℝ) 1 := ⟨Real.ofDigits_nonneg x, Real.ofDigits_le_one x⟩

lemma value_shift (x : Row) : value x = ((x 0 : ℕ) + value (shift x)) / 2 := by
  have h := Real.ofDigits_eq_sum_add_ofDigits x 1
  rw [Finset.sum_range_one, Real.ofDigitsTerm] at h
  change value x = _ + _ * value (shift x) at h
  rw [h]
  push_cast
  ring

/-- The point of the circle with these digits. -/
noncomputable def point (x : Row) : UnitAddCircle := (value x : UnitAddCircle)

lemma measurable_point : Measurable point := AddCircle.measurable_mk'.comp measurable_value

/-- The shift becomes doubling. -/
lemma point_shift (x : Row) : point (shift x) = 2 • point x := by
  have h : value (shift x) = 2 * value x - ((x 0 : ℕ) : ℤ) := by
    rw [value_shift x]
    push_cast
    ring
  have z : ((((x 0 : ℕ) : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨((x 0 : ℕ) : ℤ), by simp⟩
  rw [point, h, AddCircle.coe_sub, z, sub_zero, two_mul, AddCircle.coe_add, two_nsmul, point]

/-- The law of the number. -/
noncomputable def L (p : Ioo (0 : ℝ) 1) : Measure ℝ := Measure.map value (μ p)

instance (p : Ioo (0 : ℝ) 1) : IsProbabilityMeasure (L p) := ⟨by
  rw [L, Measure.map_apply measurable_value MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Look at the first toss: the number is `y/2` or `(1+y)/2`, where `y` has the same law. -/
lemma split (p : Ioo (0 : ℝ) 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (L p).real A = p * (L p).real ((fun y => (1 + y) / 2) ⁻¹' A) +
      (1 - p) * (L p).real ((fun y => y / 2) ⁻¹' A) := by
  have m1 : Measurable fun y : ℝ => (1 + y) / 2 := by fun_prop
  have m0 : Measurable fun y : ℝ => y / 2 := by fun_prop
  have w (a : Fin 2) : (μ p).real (piece fun _ : Fin 1 => a) = if a = 1 then (p : ℝ) else 1 - p := by
    rw [word]
    fin_cases a <;> simp
  have e : value ⁻¹' A =
      (shift^[1] ⁻¹' (value ⁻¹' ((fun y => (1 + y) / 2) ⁻¹' A)) ∩ piece fun _ : Fin 1 => 1) ∪
      (shift^[1] ⁻¹' (value ⁻¹' ((fun y => y / 2) ⁻¹' A)) ∩ piece fun _ : Fin 1 => 0) := by
    ext x
    have v := value_shift x
    simp only [mem_preimage, mem_union, mem_inter_iff, piece, mem_ofPred_eq, iterate_one,
      Fin.forall_fin_one, Fin.val_zero]
    rcases (show x 0 = 0 ∨ x 0 = 1 by omega) with h | h
    · rw [v, h]; simp
    · rw [v, h]; simp
  have d : Disjoint (shift^[1] ⁻¹' (value ⁻¹' ((fun y => (1 + y) / 2) ⁻¹' A)) ∩ piece fun _ : Fin 1 => 1)
      (shift^[1] ⁻¹' (value ⁻¹' ((fun y => y / 2) ⁻¹' A)) ∩ piece fun _ : Fin 1 => (0 : Fin 2)) :=
    disjoint_left.2 fun x h1 h2 => by simpa using (h1.2 0).symm.trans (h2.2 0)
  have r {B : Set ℝ} (hB : MeasurableSet B) : (L p).real B = (μ p).real (value ⁻¹' B) :=
    map_measureReal_apply measurable_value hB
  have an (a : Fin 2) {B : Set Row} (hB : MeasurableSet B) :
      (μ p).real (shift^[1] ⁻¹' B ∩ piece fun _ : Fin 1 => a) =
        (μ p).real (piece fun _ : Fin 1 => a) * (μ p).real B := by
    rw [Measure.real, Measure.real, Measure.real, anew p _ hB, ENNReal.toReal_mul]
  rw [r hA, r (m1 hA), r (m0 hA), e, measureReal_union d
    ((shift_measurable.iterate 1 (measurable_value (m0 hA))).inter (measurableSet_piece _)),
    an _ (measurable_value (m1 hA)), an _ (measurable_value (m0 hA)), w, w]
  simp

lemma outside (p : Ioo (0 : ℝ) 1) {A : Set ℝ} (hA : MeasurableSet A) (h : Disjoint A (Icc 0 1)) :
    (L p).real A = 0 := by
  rw [L, map_measureReal_apply measurable_value hA,
    show value ⁻¹' A = ∅ from eq_empty_of_forall_notMem fun x hx => disjoint_left.1 h hx (value_mem x)]
  simp

lemma point_split (p : Ioo (0 : ℝ) 1) (r : ℝ) :
    (L p).real {r} = p * (L p).real {2 * r - 1} + (1 - p) * (L p).real {2 * r} := by
  rw [split p (measurableSet_singleton r)]
  congr 3 <;> ext y <;> simp only [mem_preimage, mem_singleton_iff] <;>
    constructor <;> intro h <;> linarith

lemma single_outside (p : Ioo (0 : ℝ) 1) {r : ℝ} (h : r < 0 ∨ 1 < r) : (L p).real {r} = 0 :=
  outside p (measurableSet_singleton r) (disjoint_singleton_left.2 fun q => by
    rcases h with h | h <;> linarith [q.1, q.2])

/-- A single number has the weight `0`. -/
lemma no_atom (p : Ioo (0 : ℝ) 1) (r : ℝ) : (L p).real {r} = 0 := by
  have h1 := p.2.1
  have h2 := p.2.2
  have z0 : (L p).real {0} = 0 := by
    have := point_split p 0
    rw [single_outside p (r := 2 * 0 - 1) (Or.inl (by norm_num)), mul_zero 2] at this
    have : (p : ℝ) * (L p).real {0} = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h1.ne'
  have z1 : (L p).real {1} = 0 := by
    have := point_split p 1
    rw [single_outside p (r := 2 * 1) (Or.inr (by norm_num)), show (2 : ℝ) * 1 - 1 = 1 by norm_num] at this
    have : (1 - p : ℝ) * (L p).real {1} = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  set q : ℝ := max p (1 - p)
  have q1 : q < 1 := max_lt h2 (by linarith)
  have q0 : 0 < q := lt_max_of_lt_left h1
  have key (n : ℕ) : ∀ r, (L p).real {r} ≤ q ^ n := by
    induction n with
    | zero => intro r; rw [pow_zero]; exact measureReal_le_one
    | succ n ih =>
      intro r
      rw [point_split p r, pow_succ']
      rcases lt_trichotomy r (1 / 2) with h | h | h
      · rw [single_outside p (r := 2 * r - 1) (Or.inl (by linarith)), mul_zero, zero_add]
        exact mul_le_mul (le_max_right _ _) (ih _) measureReal_nonneg q0.le
      · rw [h, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num, z0, z1]
        simp only [mul_zero, add_zero]
        positivity
      · rw [single_outside p (r := 2 * r) (Or.inr (by linarith)), mul_zero, add_zero]
        exact mul_le_mul (le_max_left _ _) (ih _) measureReal_nonneg q0.le
  exact le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1) fun n => key n r)
    measureReal_nonneg

/-- The law of the point of the circle. -/
noncomputable def ν (p : Ioo (0 : ℝ) 1) : Measure UnitAddCircle := Measure.map point (μ p)

instance (p : Ioo (0 : ℝ) 1) : IsProbabilityMeasure (ν p) := ⟨by
  rw [ν, Measure.map_apply measurable_point MeasurableSet.univ, preimage_univ, measure_univ]⟩

lemma ν_eq (p : Ioo (0 : ℝ) 1) : ν p = Measure.map ((↑) : ℝ → UnitAddCircle) (L p) :=
  (Measure.map_map AddCircle.measurable_mk' measurable_value).symm

/-- Every single point of the circle has the weight `0`. -/
lemma ν_atom (p : Ioo (0 : ℝ) 1) (θ : UnitAddCircle) : ν p {θ} = 0 := by
  have z (r : ℝ) : μ p (value ⁻¹' {r}) = 0 := by
    have := no_atom p r
    rw [L, map_measureReal_apply measurable_value (measurableSet_singleton r)] at this
    exact (measureReal_eq_zero_iff).1 this
  rw [ν, Measure.map_apply measurable_point (measurableSet_singleton θ)]
  refine measure_mono_null (t := value ⁻¹' {Arcs.rep θ} ∪ value ⁻¹' {Arcs.rep θ + 1}) ?_
    (measure_union_null (z _) (z _))
  intro x hx
  have e : ((value x - Arcs.rep θ : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, Arcs.coe_rep]
    exact sub_eq_zero.2 hx
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 e
  rw [zsmul_eq_mul, mul_one] at hn
  have v := value_mem x
  have r := Arcs.rep_mem θ
  have n0 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith [v.1, r.2])
  have n1 : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith [v.2, r.1])
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · left
    change value x = _
    push_cast at hn; linarith
  · right
    change value x = _
    push_cast at hn; linarith

/-- The fair coin. -/
noncomputable def fair : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- For the fair coin the number is at most `t` with the chance `t`: both sides satisfy the same
relation under the first toss, and the difference is halved each time. -/
lemma fair_Iic (t : ℝ) : (L fair).real (Iic t) = max 0 (min t 1) := by
  have rel (t : ℝ) : (L fair).real (Iic t) =
      1 / 2 * (L fair).real (Iic (2 * t - 1)) + 1 / 2 * (L fair).real (Iic (2 * t)) := by
    have h := split fair (measurableSet_Iic (a := t))
    rw [show (fun y : ℝ => (1 + y) / 2) ⁻¹' Iic t = Iic (2 * t - 1) by
        ext y; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith,
      show (fun y : ℝ => y / 2) ⁻¹' Iic t = Iic (2 * t) by
        ext y; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith] at h
    rw [h]
    norm_num [fair]
  have low {t : ℝ} (h : t < 0) : (L fair).real (Iic t) = 0 :=
    outside _ measurableSet_Iic (disjoint_left.2 fun x hx hy => by linarith [mem_Iic.1 hx, hy.1])
  have high {t : ℝ} (h : 1 ≤ t) : (L fair).real (Iic t) = 1 := by
    have := outside fair (measurableSet_Ioi (a := t))
      (disjoint_left.2 fun x hx hy => by linarith [mem_Ioi.1 hx, hy.2])
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic] at this
    linarith
  have key (n : ℕ) : ∀ t, |(L fair).real (Iic t) - max 0 (min t 1)| ≤ (1 / 2) ^ n := by
    induction n with
    | zero =>
      intro t
      have a0 : 0 ≤ (L fair).real (Iic t) := measureReal_nonneg
      have a1 : (L fair).real (Iic t) ≤ 1 := measureReal_le_one
      have b0 : 0 ≤ max 0 (min t 1) := le_max_left _ _
      have b1 : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      rw [pow_zero, abs_le]
      constructor <;> linarith
    | succ n ih =>
      intro t
      rw [rel t, pow_succ']
      rcases lt_or_ge t (1 / 2) with h | h
      · have := ih (2 * t)
        rw [low (show 2 * t - 1 < 0 by linarith)]
        rw [min_eq_left (by linarith)] at this ⊢
        have e : max 0 t = 1 / 2 * max 0 (2 * t) := by
          rw [mul_max_of_nonneg _ _ (by norm_num)]
          congr 1 <;> ring
        rw [e, mul_zero, zero_add, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        gcongr
      · have := ih (2 * t - 1)
        rw [high (show 1 ≤ 2 * t by linarith)]
        rw [max_eq_right (by rw [le_min_iff]; constructor <;> linarith)] at this ⊢
        have e : min t 1 = 1 / 2 * min (2 * t - 1) 1 + 1 / 2 := by
          rcases le_total t 1 with q | q
          · rw [min_eq_left q, min_eq_left (by linarith)]; ring
          · rw [min_eq_right q, min_eq_right (by linarith)]; ring
        rw [e, mul_one, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        gcongr
  have := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)) fun n => key n t
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- The law of the fair coin becomes length. -/
lemma ν_fair : ν fair = volume := by
  have e : L fair = volume.restrict (Ioc (0 : ℝ) (0 + 1)) := by
    refine Measure.ext_of_Iic _ _ fun t => ?_
    rw [Measure.restrict_apply measurableSet_Iic, ← ofReal_measureReal, fair_Iic,
      show Iic t ∩ Ioc (0 : ℝ) (0 + 1) = Ioc 0 (min t 1) by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff, zero_add]; tauto,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_right zero_le]
  rw [ν_eq, e]
  exact (UnitAddCircle.measurePreserving_mk 0).map_eq

/-- Doubling preserves the law of each coin and is ergodic for it, as the shadow of the shift. -/
lemma ν_doubling (p : Ioo (0 : ℝ) 1) :
    MeasurePreserving (fun θ : UnitAddCircle => 2 • θ) (ν p) (ν p) ∧
      ZeroOne (fun θ : UnitAddCircle => 2 • θ) (ν p) := by
  have m : Measurable fun θ : UnitAddCircle => 2 • θ := by fun_prop
  have c : (fun θ : UnitAddCircle => 2 • θ) ∘ point = point ∘ shift := funext fun x => (point_shift x).symm
  constructor
  · refine ⟨m, ?_⟩
    rw [ν, Measure.map_map m measurable_point, c, ← Measure.map_map measurable_point shift_measurable,
      (shift_preserves (coin p)).map_eq]
  · intro A hA inv
    rw [ν, Measure.map_apply measurable_point hA]
    refine ergodic p _ (measurable_point hA) ?_
    rw [← preimage_comp, ← c, preimage_comp, inv]

/-- The arc `[0, 1/2)` has the weight `1 - p`. -/
lemma ν_half (p : Ioo (0 : ℝ) 1) : (ν p).real (Arcs.arc 2 0) = 1 - p := by
  have h : (L p).real (Iio (1 / 2)) = 1 - p := by
    rw [split p measurableSet_Iio,
      show (fun y : ℝ => (1 + y) / 2) ⁻¹' Iio (1 / 2) = Iio 0 by
        ext y; simp only [mem_preimage, mem_Iio]; constructor <;> intro h <;> linarith,
      show (fun y : ℝ => y / 2) ⁻¹' Iio (1 / 2) = Iio 1 by
        ext y; simp only [mem_preimage, mem_Iio]; constructor <;> intro h <;> linarith,
      outside p measurableSet_Iio (disjoint_left.2 fun x hx hy => by linarith [mem_Iio.1 hx, hy.1])]
    have a := outside p (measurableSet_Ioi (a := 1))
      (disjoint_left.2 fun x hx hy => by linarith [mem_Ioi.1 hx, hy.2])
    have b := no_atom p 1
    have u : (Iio 1)ᶜ = ({1} ∪ Ioi 1 : Set ℝ) := by
      rw [compl_Iio, ← Ioi_union_left, union_comm]
    have s : (L p).real (Iio 1)ᶜ = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      rw [u]
      exact (measureReal_union_le _ _).trans (by rw [a, b, add_zero])
    rw [probReal_compl_eq_one_sub measurableSet_Iio] at s
    rw [show (L p).real (Iio 1) = 1 by linarith]
    ring
  rw [← h, ν_eq, map_measureReal_apply AddCircle.measurable_mk' (Arcs.measurableSet_arc 2 0)]
  refine measureReal_congr ?_
  have z : L p {1} = 0 := (measureReal_eq_zero_iff).1 (no_atom p 1)
  have i : ∀ᵐ y ∂(L p), y ∈ Icc (0 : ℝ) 1 := ae_iff.2
    ((measureReal_eq_zero_iff).1 (outside p measurableSet_Icc.compl disjoint_compl_left))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z, i] with y hy hi
  have : y ∈ Ico (0 : ℝ) 1 := ⟨hi.1, lt_of_le_of_ne hi.2 hy⟩
  change ((y : UnitAddCircle) ∈ Arcs.arc 2 0) ↔ y < 1 / 2
  rw [Arcs.arc, mem_preimage, Arcs.rep_coe this]
  simp [hi.1]

/-- For an unfair coin a set of length `0` has the weight `1`. -/
lemma ν_unfair (p : Ioo (0 : ℝ) 1) (hp : (p : ℝ) ≠ 1 / 2) :
    ∃ N, MeasurableSet N ∧ ν p N = 1 ∧ volume N = 0 := by
  have hne : ν p ≠ ν fair := fun h => hp (by
    have := ν_half p
    rw [h, ν_half fair] at this
    simp only [fair] at this
    linarith)
  obtain ⟨N, hN, -, h1, h2⟩ := strangers hne (by fun_prop) (ν_doubling p).1 (ν_doubling fair).1
    (ν_doubling p).2 (ν_doubling fair).2
  exact ⟨N, hN, h1, ν_fair ▸ h2⟩

/-- `ana.orbit-means.eg-coins`. For `0 < p < 1` let `μ p` be the law of independent tosses that show
`1` with the chance `p`. The rows that begin with a word of the length `m` with `k` ones have the weight
`p^k (1-p)^(m-k)`; the shift preserves `μ p` and is ergodic. The set `E p` of the rows with the share `p`
of ones has the weight `1`, and these sets are disjoint. If the row is read as the binary digits of a
point of the circle, the shift becomes doubling and `μ_{1/2}` becomes length; for `p ≠ 1/2` a set of
length `0` has the weight `1`, although each point has the weight `0`. -/
theorem coins :
    (∀ p : Ioo (0 : ℝ) 1, (∀ (m : ℕ) (w : Fin m → Fin 2),
        (μ p).real (piece w) = (p : ℝ) ^ (Finset.univ.filter fun i => w i = 1).card *
          (1 - p : ℝ) ^ (m - (Finset.univ.filter fun i => w i = 1).card)) ∧
      MeasurePreserving shift (μ p) (μ p) ∧ ZeroOne shift (μ p) ∧
      MeasurableSet (E p) ∧ μ p (E p) = 1) ∧
    (∀ p q : ℝ, p ≠ q → Disjoint (E p) (E q)) ∧
    (∀ x : Row, point x = ((∑' i, ((x i : ℕ) : ℝ) * (2 ^ (i + 1))⁻¹ : ℝ) : UnitAddCircle)) ∧
    (∀ x, point (shift x) = 2 • point x) ∧
    Measure.map point (μ ⟨1 / 2, by norm_num, by norm_num⟩) = volume ∧
    ∀ p : Ioo (0 : ℝ) 1, (∀ θ, Measure.map point (μ p) {θ} = 0) ∧ ((p : ℝ) ≠ 1 / 2 →
      ∃ N, MeasurableSet N ∧ Measure.map point (μ p) N = 1 ∧ volume N = 0) :=
  ⟨fun p => ⟨fun _ w => word p w, shift_preserves _, ergodic p, measurableSet_E p, sure p⟩,
    fun _ _ h => apart h, fun x => by simp [point, value, Real.ofDigits, Real.ofDigitsTerm],
    point_shift, ν_fair, fun p => ⟨ν_atom p, ν_unfair p⟩⟩

end Arche.Lessons.Next.N14Ergodic.Coins

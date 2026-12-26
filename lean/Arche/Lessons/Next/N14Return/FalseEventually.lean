import Arche.Lessons.Approximation.Kronecker
import Arche.Lessons.Next.N14Return.Rate

/-! Half a turn away, again and again (`ana.recurrence.false-eventually.witness`).

The rotation `x ↦` fractional part of `x + α` of `[0,1)`. That it preserves length is proved here
by the exchange of two intervals; `Golden.lean` uses this too. -/

namespace Arche.Lessons.Next.N14Return.FalseEventually

open MeasureTheory Set
open scoped ENNReal

/-- The length on a part of the line: `volume` of a set of points of `s` is its length. -/
noncomputable local instance (s : Set ℝ) : MeasureSpace s := Measure.Subtype.measureSpace

/-! ### The rotation exchanges two intervals -/

/-- On `[0,1)` the map `x ↦ fract (x + α)` preserves length: with `β = fract α` it moves `[0,1-β)`
by `β` and `[1-β,1)` by `β - 1`. -/
theorem volume_rotation (α : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    volume {x | x ∈ Ico (0 : ℝ) 1 ∧ Int.fract (x + α) ∈ B} = volume (B ∩ Ico 0 1) := by
  set β := Int.fract α with hβ
  have h0 : 0 ≤ β := Int.fract_nonneg α
  have h1 : β < 1 := Int.fract_lt_one α
  have hfr (x : ℝ) : Int.fract (x + α) = Int.fract (x + β) := by
    rw [hβ, Int.fract_eq_fract]
    exact ⟨⌊α⌋, by rw [Int.fract]; ring⟩
  have hleft {x : ℝ} (hx : x ∈ Ico 0 (1 - β)) : Int.fract (x + α) = x + β := by
    rw [hfr, Int.fract_eq_self]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hright {x : ℝ} (hx : x ∈ Ico (1 - β) 1) : Int.fract (x + α) = x + (β - 1) := by
    rw [hfr, Int.fract_eq_iff]
    exact ⟨by linarith [hx.1], by linarith [hx.2], 1, by push_cast; ring⟩
  have hsplit : {x | x ∈ Ico (0 : ℝ) 1 ∧ Int.fract (x + α) ∈ B} =
      ((fun x => x + β) ⁻¹' (B ∩ Ico β 1)) ∪ ((fun x => x + (β - 1)) ⁻¹' (B ∩ Ico 0 β)) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_inter_iff, mem_Ico]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hx⟩
      rcases lt_or_ge x (1 - β) with h | h
      · rw [hleft ⟨hx0, h⟩] at hx
        exact Or.inl ⟨hx, by linarith, by linarith⟩
      · rw [hright ⟨h, hx1⟩] at hx
        exact Or.inr ⟨hx, by linarith, by linarith⟩
    · rintro (⟨hx, ha, hb⟩ | ⟨hx, ha, hb⟩)
      · exact ⟨⟨by linarith, by linarith⟩,
          by rw [hleft ⟨by linarith, by linarith⟩]; exact hx⟩
      · exact ⟨⟨by linarith, by linarith⟩,
          by rw [hright ⟨by linarith, by linarith⟩]; exact hx⟩
  have hdis : Disjoint ((fun x => x + β) ⁻¹' (B ∩ Ico β 1))
      ((fun x => x + (β - 1)) ⁻¹' (B ∩ Ico 0 β)) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, ha, hb⟩ ⟨-, hc, hd⟩
    simp only at hb hc
    linarith
  have hunion : B ∩ Ico 0 1 = (B ∩ Ico β 1) ∪ (B ∩ Ico 0 β) := by
    rw [← inter_union_distrib_left, union_comm, Ico_union_Ico_eq_Ico h0 h1.le]
  have hdis' : Disjoint (B ∩ Ico β 1) (B ∩ Ico 0 β) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, ha, -⟩ ⟨-, -, hb⟩
    linarith
  rw [hsplit, measure_union hdis (measurable_id.add_const _ (hB.inter measurableSet_Ico)),
    measure_preimage_add_right, measure_preimage_add_right, hunion,
    measure_union hdis' (hB.inter measurableSet_Ico)]

/-- The rotation `T(x) = ` fractional part of `x + α`, as a map of `[0,1)`. -/
noncomputable def rot (α : ℝ) (x : Ico (0 : ℝ) 1) : Ico (0 : ℝ) 1 :=
  ⟨Int.fract (x + α), Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem rot_preserves (α : ℝ) :
    MeasurePreserving (rot α) (volume : Measure (Ico (0 : ℝ) 1)) volume := by
  have hm : Measurable (rot α) :=
    (measurable_fract.comp (measurable_subtypeVal.add_const α)).subtype_mk
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  obtain ⟨B, hB, rfl⟩ := hs
  rw [Measure.map_apply hm (measurable_subtypeVal hB),
    Measure.Subtype.volume_def, comap_subtypeVal_apply measurableSet_Ico,
    comap_subtypeVal_apply measurableSet_Ico, Subtype.image_preimage_coe, inter_comm,
    ← volume_rotation α hB]
  congr 1
  ext x
  simp [rot, and_comm]

/-- `T^n(x)` is the fractional part of `x + nα`. -/
theorem rot_iterate (α : ℝ) (n : ℕ) (x : Ico (0 : ℝ) 1) :
    ((rot α)^[n] x : ℝ) = Int.fract (x + (n : ℝ) * α) := by
  induction n with
  | zero => simpa using (Int.fract_eq_self.2 x.2).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change Int.fract (((rot α)^[n] x : ℝ) + α) = _
    rw [ih, Int.fract_eq_fract]
    refine ⟨-⌊(x : ℝ) + n * α⌋, ?_⟩
    rw [Int.fract]; push_cast; ring

/-! ### Half a turn away -/

/-- By Kronecker's theorem each interval inside `[0,1)` contains the fractional part of a multiple. -/
theorem visit {α : ℝ} (ha : Irrational α) {u v : ℝ} (h0 : 0 ≤ u) (h1 : v ≤ 1) (huv : u < v) :
    ∃ n : ℕ, 1 ≤ n ∧ u < Int.fract ((n : ℝ) * α) ∧ Int.fract ((n : ℝ) * α) < v := by
  obtain ⟨n, m, hn, hl, hr⟩ := Approximation.Kronecker.smallSteps ha huv
  have hf : Int.fract ((n : ℝ) * α) = n * α - m :=
    Int.fract_eq_iff.2 ⟨by linarith, by linarith, m, by ring⟩
  refine ⟨n.toNat, by omega, ?_⟩
  have : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [this, hf]
  exact ⟨hl, hr⟩

/-- Infinitely many multiples have a fractional part between `0.4` and `0.6`: each of the disjoint
intervals from `0.4 + 0.2/(k+2)` to `0.4 + 0.2/(k+1)` contains one. -/
theorem infinitely_many {α : ℝ} (ha : Irrational α) :
    {n : ℕ | 1 ≤ n ∧ 0.4 < Int.fract ((n : ℝ) * α) ∧ Int.fract ((n : ℝ) * α) < 0.6}.Infinite := by
  let e (k : ℕ) : ℝ := 0.4 + 0.2 / ((k : ℝ) + 1)
  have he : StrictAnti e := strictAnti_nat_of_succ_lt fun k => by
    have : (0.2 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) < 0.2 / ((k : ℝ) + 1) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by push_cast; linarith)
    simp only [e]; linarith
  have hlow (k) : 0.4 < e k := by
    have : (0 : ℝ) < 0.2 / ((k : ℝ) + 1) := by positivity
    simp only [e]; linarith
  have hhigh (k) : e k ≤ 0.6 := by
    have := he.antitone (Nat.zero_le k)
    refine this.trans ?_
    norm_num [e]
  have hex (k : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ e (k + 1) < Int.fract ((n : ℝ) * α) ∧ Int.fract ((n : ℝ) * α) < e k :=
    visit ha (by linarith [hlow (k + 1)]) (by linarith [hhigh k]) (he k.lt_succ_self)
  choose t ht hl hr using hex
  refine infinite_of_injective_forall_mem (f := t) ?_ fun k =>
    ⟨ht k, (hlow _).trans (hl k), (hr k).trans_le (hhigh k)⟩
  have key : ∀ i j, i < j → t i ≠ t j := by
    intro i j hij h
    have h1 := hl i
    rw [h] at h1
    exact absurd (h1.trans (hr j)) (not_lt.2 (he.antitone hij))
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact key i j h' h
  · exact key j i h' h.symm

/-- `|T^n(x) - x|` is the fractional part `s` of `nα`, or `1 - s`. -/
theorem moved (α : ℝ) (n : ℕ) (x : Ico (0 : ℝ) 1) :
    |((rot α)^[n] x : ℝ) - x| = Int.fract ((n : ℝ) * α) ∨
      |((rot α)^[n] x : ℝ) - x| = 1 - Int.fract ((n : ℝ) * α) := by
  have h0 := Int.fract_nonneg ((n : ℝ) * α)
  have h1 := Int.fract_lt_one ((n : ℝ) * α)
  have hfr : Int.fract ((x : ℝ) + n * α) = Int.fract (x + Int.fract ((n : ℝ) * α)) := by
    rw [Int.fract_eq_fract]
    exact ⟨⌊(n : ℝ) * α⌋, by rw [Int.fract]; ring⟩
  rw [rot_iterate, hfr]
  rcases lt_or_ge ((x : ℝ) + Int.fract ((n : ℝ) * α)) 1 with h | h
  · left
    rw [Int.fract_eq_self.2 ⟨add_nonneg x.2.1 h0, h⟩, add_sub_cancel_left, abs_of_nonneg h0]
  · right
    have : Int.fract ((x : ℝ) + Int.fract ((n : ℝ) * α)) = x + Int.fract ((n : ℝ) * α) - 1 :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith [x.2.2], 1, by push_cast; ring⟩
    rw [this, show (x : ℝ) + Int.fract ((n : ℝ) * α) - 1 - x = -(1 - Int.fract ((n : ℝ) * α)) by ring, abs_neg,
      abs_of_pos (by linarith)]

/-- The claim of `ana.recurrence.false-eventually`. -/
def Claim : Prop :=
  ∀ T : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1, MeasurePreserving T volume volume →
    ∀ᵐ x : Ico (0 : ℝ) 1, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |(T^[n] x : ℝ) - x| ≤ C / n

instance : IsProbabilityMeasure (volume : Measure (Ico (0 : ℝ) 1)) :=
  ⟨by rw [Measure.Subtype.volume_univ measurableSet_Ico.nullMeasurableSet]; simp⟩

/-- `What is true`: for almost every `x` the inequality holds for infinitely many `n`. This is the
theorem on the rate of return for `d = 1`. -/
theorem what_is_true {T : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1} (hT : MeasurePreserving T volume volume) :
    ∀ᵐ x : Ico (0 : ℝ) 1, ∃ C : ℝ, {n : ℕ | 1 ≤ n ∧ |(T^[n] x : ℝ) - x| ≤ C / n}.Infinite := by
  let φ (x : Ico (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 1) := !₂[(x : ℝ)]
  have hφ : Measurable φ :=
    (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp
      (Measurable.of_eval fun i => by fin_cases i; exact measurable_subtypeVal)
  have hd (x y) : dist (φ x) (φ y) = |(x : ℝ) - y| := by
    simp [φ, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have h := Rate.step5 (d := 1) le_rfl hT hφ
    (fun x i => by fin_cases i; exact (⟨x.2.1, x.2.2.le⟩ : (x : ℝ) ∈ Icc (0 : ℝ) 1))
    (fun x y hxy => Subtype.ext (by simpa [φ] using hxy))
  filter_upwards [h] with x ⟨C, hC⟩
  refine ⟨C, hC.mono ?_⟩
  rintro n ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [hd] at h2
  simpa [Real.rpow_neg_one, div_eq_mul_inv] using h2

/-- `ana.recurrence.false-eventually.witness`. For irrational `α` the rotation preserves length, for
infinitely many `n` all points are farther than `0.4` from their start, and no point `x` at all has a
number `C` as claimed. So the claim is false. For almost every `x` the inequality holds for
infinitely many `n`, for each map that preserves length. -/
theorem witness {α : ℝ} (ha : Irrational α) :
    MeasurePreserving (rot α) (volume : Measure (Ico (0 : ℝ) 1)) volume ∧
    {n : ℕ | 1 ≤ n ∧ ∀ x, 0.4 < |((rot α)^[n] x : ℝ) - x|}.Infinite ∧
    (∀ x, ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |((rot α)^[n] x : ℝ) - x| ≤ C / n) ∧
    ¬ Claim ∧
    ∀ T : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1, MeasurePreserving T volume volume →
      ∀ᵐ x : Ico (0 : ℝ) 1, ∃ C : ℝ, {n : ℕ | 1 ≤ n ∧ |(T^[n] x : ℝ) - x| ≤ C / n}.Infinite := by
  have hinf : {n : ℕ | 1 ≤ n ∧ ∀ x, 0.4 < |((rot α)^[n] x : ℝ) - x|}.Infinite := by
    refine (infinitely_many ha).mono ?_
    rintro n ⟨h1, h2, h3⟩
    refine ⟨h1, fun x => ?_⟩
    rcases moved α n x with h | h <;> rw [h] <;> linarith
  have hno : ∀ x, ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |((rot α)^[n] x : ℝ) - x| ≤ C / n := by
    rintro x ⟨C, hC⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (C / 0.4)
    obtain ⟨n, ⟨h1, h2⟩, hn⟩ := hinf.exists_gt N
    have h3 := (h2 x).trans_le (hC n h1)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
    rw [lt_div_iff₀ hn0] at h3
    rw [div_lt_iff₀ (by norm_num)] at hN
    have : (N : ℝ) < n := by exact_mod_cast hn
    linarith
  refine ⟨rot_preserves α, hinf, hno, fun hcl => ?_, fun T hT => what_is_true hT⟩
  obtain ⟨x, hx⟩ := (hcl (rot α) (rot_preserves α)).exists
  exact hno x hx

end Arche.Lessons.Next.N14Return.FalseEventually

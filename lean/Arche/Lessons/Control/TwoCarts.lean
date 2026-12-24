import Arche.Lessons.Control.BangBang
/-! # Two carts, one of which has time to spare (`x.ana.control.two-carts.solution`)

The system is `x' = Ax + Bu` with `A = 0` and `B = 1` in dimension two; the components `u₁, u₂` have
the indices `0, 1`. -/
open Matrix NormedSpace MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Control.TwoCarts
open Shared Reachable BangBang
variable {T : ℝ} {u : ℝ → V 2}

abbrev A : Matrix (Fin 2) (Fin 2) ℝ := 0
abbrev B : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- The starting point `(1,1/2)`. -/
def start : V 2 := ![1, 1/2]

lemma start_ne : start ≠ 0 := fun h => by simpa [start] using congrFun h 0

/-! ### Step 1 -/

lemma component (hT : 0 ≤ T) (hu : Admissible T u) (i : Fin 2) :
    reach A B T u i = ∫ t in (0:ℝ)..T, u t i := by
  rw [reach, integral_apply (hu.int A B hT)]
  simp

/-- A control steers to `0` exactly if the integrals of its components are `-1` and `-1/2`. -/
lemma steers_iff (hT : 0 ≤ T) (hu : Admissible T u) : Steers A B T u start 0 ↔
    (∫ t in (0:ℝ)..T, u t 0) = -1 ∧ (∫ t in (0:ℝ)..T, u t 1) = -1/2 := by
  rw [((reachable A B).1 T hT start).1 u hu, funext_iff, Fin.forall_fin_two,
    component hT hu, component hT hu]
  norm_num [start]

lemma intComponent (hT : 0 ≤ T) (hu : Admissible T u) (i : Fin 2) :
    IntervalIntegrable (fun t => u t i) volume 0 T := integrable_pi.mp (hu.isControl.int hT) i

/-- As `u₁ ≥ -1`, the time is at least `1`. -/
lemma one_le (hT : 0 ≤ T) (hu : Admissible T u) (st : Steers A B T u start 0) : 1 ≤ T := by
  have h := intervalIntegral.integral_mono_on hT (intervalIntegrable_const (c := (-1:ℝ)))
    (intComponent hT hu 0) fun t ht => (abs_le.mp (hu.2 t ht 0)).1
  rw [((steers_iff hT hu).mp st).1] at h
  simp at h; exact h

/-- In the time `1` the function `u₁+1 ≥ 0` has the integral `0` exactly if `u₁ = -1`. -/
lemma first (hu : Admissible 1 u) :
    (∫ t in (0:ℝ)..1, u t 0) = -1 ↔ ∀ᵐ t ∂mu 1, u t 0 = -1 := by
  have i := intComponent zero_le_one hu 0
  have g0 : 0 ≤ᵐ[mu 1] fun t => u t 0 + 1 := (ae_restrict_iff' measurableSet_Icc).mpr
    (Eventually.of_forall fun t ht => by
      have := (abs_le.mp (hu.2 t ht 0)).1
      change 0 ≤ u t 0 + 1; linarith)
  have gi : Integrable (fun t => u t 0 + 1) (mu 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (i.add (intervalIntegrable_const (c := (1:ℝ))))
  have e : ∫ t, (u t 0 + 1) ∂mu 1 = (∫ t in (0:ℝ)..1, u t 0) + 1 := by
    rw [mu, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add i intervalIntegrable_const]
    simp
  rw [← add_eq_zero_iff_eq_neg, ← e, integral_eq_zero_iff_of_nonneg_ae g0 gi]
  exact eventually_congr (Eventually.of_forall fun t => add_eq_zero_iff_eq_neg)

lemma optimal_iff (hu : Admissible 1 u) : Steers A B 1 u start 0 ↔
    (∀ᵐ t ∂mu 1, u t 0 = -1) ∧ (∫ t in (0:ℝ)..1, u t 1) = -1/2 := by
  rw [steers_iff zero_le_one hu, first hu]

lemma least : IsLeast (Times A B start) 1 := by
  refine ⟨⟨zero_le_one, fun _ => ![-1, -1/2], ?_⟩, fun T h => ?_⟩
  · have ad : Admissible 1 fun _ : ℝ => (![-1, -1/2] : V 2) := by
      refine ⟨aestronglyMeasurable_const, fun t _ i => ?_⟩
      fin_cases i <;> norm_num [abs_le]
    exact ⟨ad, (optimal_iff ad).mpr ⟨by simp, by simp⟩⟩
  · obtain ⟨h0, u, hu, st⟩ := h
    exact one_le h0 hu st

/-! ### Step 2 -/

/-- `f` has the value `p` before `τ` and the value `q` after `τ`. The values at `0`, `τ` and `1` are
left open. -/
def Jump (τ p q : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 τ, f t = p) ∧ ∀ t ∈ Ioo τ 1, f t = q

lemma constantOn {f : ℝ → ℝ} {a b c : ℝ} (ab : a ≤ b) (h : ∀ t ∈ Ioo a b, f t = c) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = (b - a) * c := by
  have e : ∀ᵐ t, t ∈ uIoc a b → c = f t := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) b)]
      with t tb ht
    rw [uIoc_of_le ab] at ht
    exact (h t ⟨ht.1, lt_of_le_of_ne ht.2 tb⟩).symm
  refine ⟨(intervalIntegrable_const (c := c)).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr e), ?_⟩
  rw [← intervalIntegral.integral_congr_ae e]; simp

lemma jumpIntegral {f : ℝ → ℝ} {τ p q : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (h : Jump τ p q f) :
    ∫ t in (0:ℝ)..1, f t = τ * p + (1 - τ) * q := by
  obtain ⟨i, e⟩ := constantOn hτ.1 h.1
  obtain ⟨i', e'⟩ := constantOn hτ.2 h.2
  rw [← intervalIntegral.integral_add_adjacent_intervals i i', e, e', sub_zero]

/-- With at most one jump, the integral is `-1/2` in exactly two cases. -/
lemma jumps {f : ℝ → ℝ} {τ p q : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1) (hp : p = 1 ∨ p = -1)
    (hq : q = 1 ∨ q = -1) (h : Jump τ p q f) : (∫ t in (0:ℝ)..1, f t) = -1/2 ↔
      (p = -1 ∧ q = 1 ∧ τ = 3/4) ∨ (p = 1 ∧ q = -1 ∧ τ = 1/4) := by
  rw [jumpIntegral hτ h]
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> norm_num
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · intro h; linarith

/-- Without a jump the integral is `1` or `-1`. -/
lemma noJump {f : ℝ → ℝ} {c : ℝ} (hc : c = 1 ∨ c = -1) (h : ∀ t ∈ Ioo (0:ℝ) 1, f t = c) :
    (∫ t in (0:ℝ)..1, f t) ≠ -1/2 := by
  rw [(constantOn zero_le_one h).2]
  rcases hc with rfl | rfl <;> norm_num

/-- The control with `u₁ = -1` whose second component jumps from `p` to `q` at the time `τ`. -/
def once (τ p q : ℝ) : ℝ → V 2 := fun t => ![-1, if t < τ then p else q]

lemma once_values {τ p q : ℝ} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) (t : ℝ) (i : Fin 2) :
    once τ p q t i = 1 ∨ once τ p q t i = -1 := by
  fin_cases i
  · right; rfl
  · change (if t < τ then p else q) = 1 ∨ (if t < τ then p else q) = -1
    split_ifs <;> assumption

lemma once_admissible {τ p q : ℝ} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) :
    Admissible 1 (once τ p q) := by
  refine ⟨(Measurable.of_eval fun i => ?_).aestronglyMeasurable, fun t _ i => ?_⟩
  · fin_cases i
    · exact measurable_const
    · exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  · rcases once_values (τ := τ) hp hq t i with h | h <;> rw [h] <;> norm_num

lemma once_jump (τ p q : ℝ) : Jump τ p q fun t => once τ p q t 1 :=
  ⟨fun _ ht => ite_eq_left ht.2, fun _ ht => ite_eq_right ht.1.le.not_gt⟩

lemma once_optimal {τ p q : ℝ} (h : (p = -1 ∧ q = 1 ∧ τ = 3/4) ∨ (p = 1 ∧ q = -1 ∧ τ = 1/4)) :
    Admissible 1 (once τ p q) ∧ Steers A B 1 (once τ p q) start 0 := by
  have hp : p = 1 ∨ p = -1 := by tauto
  have hq : q = 1 ∨ q = -1 := by tauto
  have hτ : τ ∈ Icc (0:ℝ) 1 := by rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num
  have ad := once_admissible (τ := τ) hp hq
  exact ⟨ad, (optimal_iff ad).mpr
    ⟨Eventually.of_forall fun _ => rfl, (jumps hτ hp hq (once_jump τ p q)).mpr h⟩⟩

/-! ### Step 3 -/

lemma switch_eq (η : V 2) (i : Fin 2) (t : ℝ) : switch A B η i t = η i := by
  fin_cases i <;> simp [switch, dotProduct, Matrix.one_apply]

lemma vectors (hu : Admissible 1 u) (st : Steers A B 1 u start 0) (η : V 2) :
    (η ≠ 0 ∧ Law A B 1 η u) ↔ η 0 < 0 ∧ η 1 = 0 := by
  obtain ⟨h1, h2⟩ := (optimal_iff hu).mp st
  have almost {c : ℝ} (hc : c = 1 ∨ c = -1) : ¬ ∀ᵐ t ∂mu 1, u t 1 = c := fun h => by
    refine noJump (f := fun _ => c) hc (fun _ _ => rfl) ?_
    rw [← h2, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae (h.mono fun t e => e.symm)
  simp only [Law, switch_eq]
  constructor
  · rintro ⟨ne, law⟩
    have e1 : η 1 = 0 := by
      rcases lt_trichotomy (η 1) 0 with h | h | h
      · exact absurd ((law 1).mono fun t k => k.2 h) (almost (Or.inr rfl))
      · exact h
      · exact absurd ((law 1).mono fun t k => k.1 h) (almost (Or.inl rfl))
    have e0 : η 0 ≠ 0 := fun h => ne (by funext i; fin_cases i <;> assumption)
    refine ⟨lt_of_le_of_ne (not_lt.mp fun h => ?_) e0, e1⟩
    have bad : ∀ᵐ _t ∂mu 1, False := by
      filter_upwards [law 0, h1] with t k k'
      linarith [k.1 h]
    have z := ae_iff.mp bad
    simp [mu] at z
  · rintro ⟨h, e⟩
    refine ⟨fun z => by simp [z] at h, fun i => ?_⟩
    fin_cases i
    · exact h1.mono fun t k => ⟨fun h' => absurd h' h.not_gt, fun _ => k⟩
    · exact Eventually.of_forall fun t => ⟨fun h' => absurd h' (by simp [e]),
        fun h' => absurd h' (by simp [e])⟩

/-- x.ana.control.two-carts.solution. (a) The least time is `1`, and the optimal controls. (b) No
optimal control with only the values `1` and `-1` has a constant second component; those with one
jump of the second component are exactly the two of the solution, and both exist. (c) The possible
vectors `η` in part (b) of `ana.control.bang-bang`. -/
theorem twoCarts :
    (IsLeast (Times A B start) 1 ∧
      ∀ u, Admissible 1 u → (Steers A B 1 u start 0 ↔
        (∀ᵐ t ∂volume.restrict (Icc 0 1), u t 0 = -1) ∧ (∫ t in (0:ℝ)..1, u t 1) = -1/2)) ∧
    ((∀ u, Admissible 1 u → Steers A B 1 u start 0 → (∀ t i, u t i = 1 ∨ u t i = -1) →
        ¬ ∃ c, ∀ t ∈ Ioo (0:ℝ) 1, u t 1 = c) ∧
      (∀ u, Admissible 1 u → (∀ t i, u t i = 1 ∨ u t i = -1) → ∀ τ ∈ Icc (0:ℝ) 1, ∀ p q : ℝ,
        (p = 1 ∨ p = -1) → (q = 1 ∨ q = -1) → Jump τ p q (fun t => u t 1) →
        (Steers A B 1 u start 0 ↔ (∀ᵐ t ∂volume.restrict (Icc 0 1), u t 0 = -1) ∧
          ((p = -1 ∧ q = 1 ∧ τ = 3/4) ∨ (p = 1 ∧ q = -1 ∧ τ = 1/4)))) ∧
      ∀ τ p q : ℝ, (p = -1 ∧ q = 1 ∧ τ = 3/4) ∨ (p = 1 ∧ q = -1 ∧ τ = 1/4) →
        Admissible 1 (once τ p q) ∧ (∀ t i, once τ p q t i = 1 ∨ once τ p q t i = -1) ∧
        Jump τ p q (fun t => once τ p q t 1) ∧ Steers A B 1 (once τ p q) start 0) ∧
    (∀ u, Admissible 1 u → Steers A B 1 u start 0 → ∀ η : V 2,
      (η ≠ 0 ∧ Law A B 1 η u) ↔ η 0 < 0 ∧ η 1 = 0) := by
  refine ⟨⟨least, fun u hu => optimal_iff hu⟩, ⟨fun u hu st val => ?_, ?_, ?_⟩,
    fun u hu st η => vectors hu st η⟩
  · rintro ⟨c, hc⟩
    have hv : c = 1 ∨ c = -1 := by
      have := val (1/2) 1
      rwa [hc (1/2) (by norm_num)] at this
    exact noJump hv hc ((optimal_iff hu).mp st).2
  · intro u hu _ τ hτ p q hp hq j
    rw [optimal_iff hu, jumps hτ hp hq j]
  · intro τ p q h
    obtain ⟨ad, st⟩ := once_optimal h
    exact ⟨ad, once_values (by tauto) (by tauto), once_jump τ p q, st⟩

end Arche.Lessons.Control.TwoCarts

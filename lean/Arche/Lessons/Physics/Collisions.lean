import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Energy, momentum and collisions

Certificates of `phys.observers.energy-momentum.proof`, `phys.observers.elastic.proof`,
`phys.observers.false-amount.witness` and `x.phys.observers.stacked.solution`.
-/

namespace Arche.Lessons.Physics.Collisions

open scoped InnerProductSpace

/-! ## Energy for everyone gives momentum -/

section Energy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The kinetic energy of the bodies with the masses `m i` and the velocities `v i`, for an observer
who adds `u` to all velocities. -/
noncomputable def energy {n : ℕ} (m : Fin n → ℝ) (v : Fin n → V) (u : V) : ℝ :=
  ∑ i, 1 / 2 * m i * ‖v i + u‖ ^ 2

/-- Step 1: `E(u) = E(0) + P · u + ½ M |u|²`. -/
theorem energy_expand {n : ℕ} (m : Fin n → ℝ) (v : Fin n → V) (u : V) :
    energy m v u = energy m v 0 + ⟪∑ i, m i • v i, u⟫_ℝ + 1 / 2 * (∑ i, m i) * ‖u‖ ^ 2 := by
  simp only [energy, add_zero, sum_inner, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_add_sq_real, real_inner_smul_left]
  ring

/-- Step 1: the loss as a function of `u`. -/
theorem loss_expand {n k : ℕ} (m : Fin n → ℝ) (v : Fin n → V) (m' : Fin k → ℝ) (v' : Fin k → V)
    (u : V) :
    energy m v u - energy m' v' u = (energy m v 0 - energy m' v' 0) +
      ⟪∑ i, m i • v i - ∑ j, m' j • v' j, u⟫_ℝ +
      1 / 2 * (∑ i, m i - ∑ j, m' j) * ‖u‖ ^ 2 := by
  rw [energy_expand m v u, energy_expand m' v' u, inner_sub_left]
  ring

/-- **phys.observers.energy-momentum.proof**. The loss of kinetic energy is the same number for all
`u` if and only if mass and momentum are conserved. (The masses need not be positive.) -/
theorem energy_momentum [Nontrivial V] {n k : ℕ} (m : Fin n → ℝ) (v : Fin n → V)
    (m' : Fin k → ℝ) (v' : Fin k → V) :
    (∃ L : ℝ, ∀ u : V, energy m v u - energy m' v' u = L) ↔
      ∑ i, m i = ∑ j, m' j ∧ ∑ i, m i • v i = ∑ j, m' j • v' j := by
  constructor
  · -- Step 3
    rintro ⟨L, hL⟩
    have h : ∀ u : V, ⟪∑ i, m i • v i - ∑ j, m' j • v' j, u⟫_ℝ +
        1 / 2 * (∑ i, m i - ∑ j, m' j) * ‖u‖ ^ 2 = 0 := by
      intro u
      have h1 := loss_expand m v m' v' u
      rw [hL u, hL 0] at h1
      linarith
    have mass : ∑ i, m i - ∑ j, m' j = 0 := by
      obtain ⟨u, hu⟩ := exists_ne (0 : V)
      have h1 := h u
      have h2 := h (-u)
      rw [inner_neg_right, norm_neg] at h2
      have h3 : (∑ i, m i - ∑ j, m' j) * ‖u‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hu))
    have momentum := h (∑ i, m i • v i - ∑ j, m' j • v' j)
    rw [mass, mul_zero, zero_mul, add_zero, inner_self_eq_zero] at momentum
    exact ⟨sub_eq_zero.1 mass, sub_eq_zero.1 momentum⟩
  · -- Step 2
    rintro ⟨hM, hP⟩
    refine ⟨energy m v 0 - energy m' v' 0, fun u => ?_⟩
    rw [loss_expand, hM, hP]
    simp

end Energy

/-! ## A collision without loss is a reflection -/

/-- The common velocity `c = (m₁ v₁ + m₂ v₂) / (m₁ + m₂)`. -/
noncomputable def common (m₁ m₂ v₁ v₂ : ℝ) : ℝ := (m₁ * v₁ + m₂ * v₂) / (m₁ + m₂)

/-- The second case: both velocities are reflected in the common one. -/
noncomputable def reflect (m₁ m₂ v₁ v₂ : ℝ) : ℝ × ℝ :=
  (2 * common m₁ m₂ v₁ v₂ - v₁, 2 * common m₁ m₂ v₁ v₂ - v₂)

/-- Momentum and kinetic energy are the same before and after. -/
def Lossless (m₁ m₂ v₁ v₂ v₁' v₂' : ℝ) : Prop :=
  m₁ * v₁' + m₂ * v₂' = m₁ * v₁ + m₂ * v₂ ∧
    m₁ * v₁' ^ 2 + m₂ * v₂' ^ 2 = m₁ * v₁ ^ 2 + m₂ * v₂ ^ 2

section Elastic

variable {m₁ m₂ : ℝ}

theorem common_mul (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v₁ v₂ : ℝ) :
    (m₁ + m₂) * common m₁ m₂ v₁ v₂ = m₁ * v₁ + m₂ * v₂ :=
  mul_div_cancel₀ _ (by positivity)

/-- Step 1: the two equations, measured from the common velocity. -/
theorem step1 (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v₁ v₂ v₁' v₂' : ℝ) :
    let c := common m₁ m₂ v₁ v₂
    m₁ * (v₁ - c) + m₂ * (v₂ - c) = 0 ∧
      (Lossless m₁ m₂ v₁ v₂ v₁' v₂' ↔
        m₁ * (v₁' - c) + m₂ * (v₂' - c) = 0 ∧
          m₁ * (v₁' - c) ^ 2 + m₂ * (v₂' - c) ^ 2 = m₁ * (v₁ - c) ^ 2 + m₂ * (v₂ - c) ^ 2) := by
  intro c
  have hc : (m₁ + m₂) * c = m₁ * v₁ + m₂ * v₂ := common_mul h₁ h₂ v₁ v₂
  -- the square of the common velocity splits off
  have split : ∀ x₁ x₂ : ℝ, m₁ * (x₁ - c) + m₂ * (x₂ - c) = 0 →
      m₁ * x₁ ^ 2 + m₂ * x₂ ^ 2 =
        m₁ * (x₁ - c) ^ 2 + m₂ * (x₂ - c) ^ 2 + (m₁ + m₂) * c ^ 2 := by
    intro x₁ x₂ h
    linear_combination 2 * c * h
  have h0 : m₁ * (v₁ - c) + m₂ * (v₂ - c) = 0 := by linear_combination -hc
  refine ⟨h0, ?_, ?_⟩
  · rintro ⟨hp, he⟩
    have h0' : m₁ * (v₁' - c) + m₂ * (v₂' - c) = 0 := by linear_combination hp - hc
    exact ⟨h0', by linarith [split _ _ h0, split _ _ h0']⟩
  · rintro ⟨h0', he⟩
    exact ⟨by linear_combination h0' + hc, by linarith [split _ _ h0, split _ _ h0']⟩

/-- Step 2: only the sign is free. -/
theorem step2 (h₁ : 0 < m₁) (h₂ : 0 < m₂) {w₁ w₂ w₁' w₂' : ℝ} (h : m₁ * w₁ + m₂ * w₂ = 0) :
    (m₁ * w₁' + m₂ * w₂' = 0 ∧ m₁ * w₁' ^ 2 + m₂ * w₂' ^ 2 = m₁ * w₁ ^ 2 + m₂ * w₂ ^ 2) ↔
      (w₁' = w₁ ∧ w₂' = w₂) ∨ (w₁' = -w₁ ∧ w₂' = -w₂) := by
  have solve : ∀ x₁ x₂ : ℝ, m₁ * x₁ + m₂ * x₂ = 0 → x₂ = -(m₁ / m₂) * x₁ := by
    intro x₁ x₂ hx
    field_simp
    linarith
  have e := solve _ _ h
  constructor
  · rintro ⟨h', he⟩
    have e' := solve _ _ h'
    have K : 0 < m₁ + m₁ ^ 2 / m₂ := by positivity
    have hK : (m₁ + m₁ ^ 2 / m₂) * w₁' ^ 2 = (m₁ + m₁ ^ 2 / m₂) * w₁ ^ 2 := by
      have sq : ∀ x : ℝ, m₁ * x ^ 2 + m₂ * (-(m₁ / m₂) * x) ^ 2 = (m₁ + m₁ ^ 2 / m₂) * x ^ 2 := by
        intro x
        field_simp
      rw [← sq, ← sq, ← e, ← e']
      exact he
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ K.ne' hK) with hw | hw
    · exact Or.inl ⟨hw, by rw [e', e, hw]⟩
    · exact Or.inr ⟨hw, by rw [e', e, hw]; ring⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h, rfl⟩
    · exact ⟨by linear_combination -h, by ring⟩

/-- **phys.observers.elastic.proof**. The parts (a), (b), (c) in this order. -/
theorem elastic (h₁ : 0 < m₁) (h₂ : 0 < m₂) (v₁ v₂ : ℝ) :
    -- (a)
    (∀ v₁' v₂' : ℝ, Lossless m₁ m₂ v₁ v₂ v₁' v₂' ↔
      (v₁', v₂') = (v₁, v₂) ∨ (v₁', v₂') = reflect m₁ m₂ v₁ v₂) ∧
    -- (b)
    (∀ v₁' v₂' : ℝ, (v₁', v₂') = reflect m₁ m₂ v₁ v₂ →
      v₂' - v₁' = -(v₂ - v₁) ∧ reflect m₁ m₂ (-v₁') (-v₂') = (-v₁, -v₂)) ∧
    -- (c)
    (m₁ = m₂ → reflect m₁ m₂ v₁ v₂ = (v₂, v₁)) := by
  refine ⟨fun v₁' v₂' => ?_, fun v₁' v₂' h => ?_, ?_⟩
  · obtain ⟨h0, h⟩ := step1 h₁ h₂ v₁ v₂ v₁' v₂'
    rw [h, step2 h₁ h₂ h0, reflect, Prod.mk.injEq, Prod.mk.injEq]
    refine or_congr (and_congr ?_ ?_) (and_congr ?_ ?_) <;>
      constructor <;> intro h <;> linarith
  · -- Step 3
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj h
    have hc := common_mul h₁ h₂ v₁ v₂
    have back : common m₁ m₂ (-v₁') (-v₂') = -common m₁ m₂ v₁ v₂ := by
      rw [common, div_eq_iff (by positivity), e₁, e₂]
      linear_combination -hc
    refine ⟨by rw [e₁, e₂]; ring, ?_⟩
    rw [reflect, back, e₁, e₂]
    exact Prod.ext (by ring) (by ring)
  · -- Step 4
    rintro rfl
    have hc : 2 * common m₁ m₁ v₁ v₂ = v₁ + v₂ := by
      rw [common]
      field_simp
      ring
    rw [reflect, hc]
    exact Prod.ext (by ring) (by ring)

end Elastic

/-! ## Is the amount of motion kept? -/

/-- The numbers of the witness: `m₁ = 3`, `m₂ = 1`, `v₁ = 1`, `v₂ = -1`. -/
theorem three_against_one :
    common 3 1 1 (-1) = 1 / 2 ∧ reflect 3 1 1 (-1) = (0, 2) ∧ Lossless 3 1 1 (-1) 0 2 ∧
      (1 / 2 * (3 * 1 ^ 2 + 1 * (-1) ^ 2) : ℝ) = 2 ∧ (1 / 2 * (3 * 0 ^ 2 + 1 * 2 ^ 2) : ℝ) = 2 ∧
      (3 * |1| + 1 * |-1| : ℝ) = 4 ∧ (3 * |0| + 1 * |2| : ℝ) = 2 := by
  have hc : common 3 1 1 (-1) = 1 / 2 := by norm_num [common]
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reflect, hc]; norm_num
  · constructor <;> norm_num
  all_goals norm_num

/-- **phys.observers.false-amount.witness**. The sum of mass times speed is not always kept. -/
theorem false_amount :
    ¬ ∀ m₁ m₂ v₁ v₂ : ℝ, 0 < m₁ → 0 < m₂ →
      m₁ * |(reflect m₁ m₂ v₁ v₂).1| + m₂ * |(reflect m₁ m₂ v₁ v₂).2| =
        m₁ * |v₁| + m₂ * |v₂| := by
  intro h
  obtain ⟨-, hr, -, -, -, before, after⟩ := three_against_one
  have := h 3 1 1 (-1) (by norm_num) (by norm_num)
  rw [hr, before, after] at this
  norm_num at this

/-! ## A small ball on a big one -/

/-- **x.phys.observers.stacked.solution**. Upward velocities are positive. After the big ball has met
the ground it has the velocity `v`, and the small one has `-v`. `U` and `u` are the velocities of the
big and the small ball after they have met. The small ball is above, so `U ≤ u`: the balls do not
pass through each other. A ball that starts with the speed `w` rises to `k w²`. -/
theorem stacked {m M v : ℝ} (hm : 0 < m) (hM : m ≤ M) (hv : 0 < v) :
    -- (a)
    (∀ U u : ℝ, (Lossless M m v (-v) U u ∧ U ≤ u) ↔
      u = (3 * M - m) / (M + m) * v ∧ U = (M - 3 * m) / (M + m) * v) ∧
    -- (b)
    (1 ≤ (3 * M - m) / (M + m) ∧ (3 * M - m) / (M + m) < 3 ∧
      ∀ k h : ℝ, 0 < k → h = k * v ^ 2 →
        k * ((3 * M - m) / (M + m) * v) ^ 2 = ((3 * M - m) / (M + m)) ^ 2 * h ∧
          ((3 * M - m) / (M + m)) ^ 2 * h < 9 * h) ∧
    -- (c)
    (((M - 3 * m) / (M + m) * v = 0 ↔ M = 3 * m) ∧
      (M = 3 * m → (3 * M - m) / (M + m) * v = 2 * v ∧
        ∀ k h : ℝ, h = k * v ^ 2 → k * ((3 * M - m) / (M + m) * v) ^ 2 = 4 * h)) := by
  have hM0 : 0 < M := hm.trans_le hM
  have hs : 0 < M + m := by positivity
  have hc : common M m v (-v) = (M - m) / (M + m) * v := by
    rw [common]; ring
  have small : 2 * common M m v (-v) - -v = (3 * M - m) / (M + m) * v := by
    rw [hc]; field_simp; ring
  have big : 2 * common M m v (-v) - v = (M - 3 * m) / (M + m) * v := by
    rw [hc]; field_simp; ring
  have form : (3 * M - m) / (M + m) = 3 - 4 * m / (M + m) := by field_simp; ring
  have low : 1 ≤ (3 * M - m) / (M + m) := by rw [le_div_iff₀ hs]; linarith
  have high : (3 * M - m) / (M + m) < 3 := by
    rw [form]
    have : 0 < 4 * m / (M + m) := by positivity
    linarith
  refine ⟨fun U u => ?_, ⟨low, high, fun k h hk hh => ⟨by rw [hh]; ring, ?_⟩⟩, ?_, ?_⟩
  · -- Step 1
    rw [(elastic hM0 hm v (-v)).1 U u, reflect, small, big, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | ⟨hU, hu⟩, hle⟩
      · linarith
      · exact ⟨hu, hU⟩
    · rintro ⟨hu, hU⟩
      refine ⟨Or.inr ⟨hU, hu⟩, ?_⟩
      have : u - U = 2 * v := by rw [hu, hU]; field_simp; ring
      linarith
  · -- Step 2
    have hpos : 0 < h := by rw [hh]; positivity
    exact mul_lt_mul_of_pos_right (by nlinarith) hpos
  · -- Step 3
    rw [mul_eq_zero, or_iff_left hv.ne', div_eq_zero_iff, or_iff_left hs.ne', sub_eq_zero]
  · rintro rfl
    have two : (3 * (3 * m) - m) / (3 * m + m) = 2 := by field_simp; ring
    exact ⟨by rw [two], fun k h hh => by rw [two, hh]; ring⟩

/-- The number `9` in part (b) is the best one: for every `r < 9` there are masses `0 < m ≤ M` for which
the small ball rises to more than `r` times the height. -/
theorem stacked_best {r : ℝ} (hr : r < 9) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ r < ((3 * M - m) / (M + m)) ^ 2 := by
  -- With `m = 1` the factor is `3 - 4 / (M + 1)`, and its square is more than `9 - 24 / (M + 1)`.
  have hd : 0 < 9 - r := by linarith
  refine ⟨1, 24 / (9 - r) + 1, one_pos, by linarith [div_pos (by norm_num : (0 : ℝ) < 24) hd], ?_⟩
  set q := 24 / (9 - r) with hq
  have hq0 : 0 < q := div_pos (by norm_num) hd
  have h24 : q * (9 - r) = 24 := by rw [hq]; field_simp
  have form : (3 * (q + 1) - 1) / (q + 1 + 1) = 3 - 4 / (q + 2) := by field_simp; ring
  have small : 24 / (q + 2) < 9 - r := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  have e : 24 / (q + 2) = 6 * (4 / (q + 2)) := by ring
  have pos : 0 < 4 / (q + 2) := by positivity
  rw [form]
  nlinarith [sq_nonneg (4 / (q + 2))]

end Arche.Lessons.Physics.Collisions

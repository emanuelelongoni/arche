import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.KilometreNobodyRan.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.cont.universal-chord.kilometre-nobody-ran`, stated in
"Two and a half kilometres" and in the family under "Any race".

A race of the length `L` is given by the time `T x` at each point `x` of `[0, L]`. A pace is a time
for one kilometre.
-/

open Set

/-- `T` is the time in a race of the length `L` in which the first part, of length `r`, of each
kilometre is run at the steady pace `a`, and the rest of it at the steady pace `q`. The kilometres begin at
`j = 0, 1, 2, …`. Between two points of the same first part the time grows by `a` times the distance,
between two points of the same rest by `q` times the distance. The clock starts at `0`. -/
def Paced (r a q L : ℝ) (T : ℝ → ℝ) : Prop :=
  T 0 = 0 ∧ ∀ j : ℕ,
    (∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ r → j + v ≤ L → T (j + v) - T (j + u) = a * (v - u)) ∧
    (∀ u v : ℝ, r ≤ u → u ≤ v → v ≤ 1 → j + v ≤ L → T (j + v) - T (j + u) = q * (v - u))

/-- How much of the way from `0` to `x` lies in the first parts. -/
noncomputable def slow (r x : ℝ) : ℝ := r * ⌊x⌋ + min (Int.fract x) r

/-- The closed form of the time. -/
noncomputable def timeAt (r a q x : ℝ) : ℝ := q * x + (a - q) * slow r x

theorem slow_nat_add {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (j : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    slow r (j + u) = r * j + min u r := by
  unfold slow
  rcases hu1.lt_or_eq with h | rfl
  · rw [Int.floor_natCast_add, Int.fract_natCast_add, Int.floor_eq_zero_iff.2 ⟨hu, h⟩,
      Int.fract_eq_self.2 ⟨hu, h⟩]
    simp
  · rw [Int.floor_natCast_add, Int.fract_natCast_add, Int.floor_one, Int.fract_one, min_eq_left h0,
      min_eq_right h1]
    push_cast
    ring

theorem slow_add_one (r x : ℝ) : slow r (x + 1) = slow r x + r := by
  unfold slow
  rw [Int.floor_add_one, Int.fract_add_one]
  push_cast
  ring

/-- Between `x` and `y` the slow part of the way is at least `0` and at most the whole. -/
theorem slow_between {r x y : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hxy : x ≤ y) :
    0 ≤ slow r y - slow r x ∧ slow r y - slow r x ≤ y - x := by
  have ex := Int.floor_add_fract x
  have ey := Int.floor_add_fract y
  have x0 := Int.fract_nonneg x
  have x1 := (Int.fract_lt_one x).le
  have y0 := Int.fract_nonneg y
  have y1 := (Int.fract_lt_one y).le
  have fl := Int.floor_mono hxy
  unfold slow
  rcases fl.eq_or_lt with e | lt
  · rw [e] at ex ⊢
    rcases min_cases (Int.fract x) r with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases min_cases (Int.fract y) r with ⟨k, _⟩ | ⟨k, _⟩ <;> rw [h, k] <;>
    constructor <;> linarith
  · have s : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast lt
    have p1 : 0 ≤ r * (⌊y⌋ - ⌊x⌋ - 1) := mul_nonneg h0 (by linarith)
    have p2 : 0 ≤ (1 - r) * (⌊y⌋ - ⌊x⌋ - 1) := mul_nonneg (by linarith) (by linarith)
    rcases min_cases (Int.fract x) r with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases min_cases (Int.fract y) r with ⟨k, _⟩ | ⟨k, _⟩ <;> rw [h, k] <;>
    constructor <;> nlinarith

theorem timeAt_strictMono {r a q : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (ha : 0 < a) (hq : 0 < q) :
    StrictMono (timeAt r a q) := by
  intro x y hxy
  obtain ⟨s0, s1⟩ := slow_between h0 h1 hxy.le
  have e : timeAt r a q y - timeAt r a q x =
      q * ((y - x) - (slow r y - slow r x)) + a * (slow r y - slow r x) := by
    unfold timeAt; ring
  have p := mul_nonneg hq.le (sub_nonneg.2 s1)
  have p' := mul_nonneg ha.le s0
  rcases s0.eq_or_lt with z | z
  · have : 0 < q * ((y - x) - (slow r y - slow r x)) := mul_pos hq (by linarith)
    linarith
  · have := mul_pos ha z
    linarith

theorem slow_continuous {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : Continuous (slow r) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq, abs_lt] at *
  rcases le_total x y with h | h
  · obtain ⟨_, _⟩ := slow_between h0 h1 h
    constructor <;> linarith
  · obtain ⟨_, _⟩ := slow_between h0 h1 h
    constructor <;> linarith

theorem timeAt_continuous {r a q : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : Continuous (timeAt r a q) :=
  (continuous_const.mul continuous_id).add (continuous_const.mul (slow_continuous h0 h1))

/-- The closed form is such a race. -/
theorem timeAt_paced {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a q L : ℝ) :
    Paced r a q L (timeAt r a q) := by
  refine ⟨?_, fun j => ⟨fun u v hu huv hv _ => ?_, fun u v hu huv hv _ => ?_⟩⟩
  · simp [timeAt, slow, h0]
  · unfold timeAt
    rw [slow_nat_add h0 h1 j hu (by linarith), slow_nat_add h0 h1 j (by linarith) (by linarith),
      min_eq_left hv, min_eq_left (huv.trans hv)]
    ring
  · unfold timeAt
    rw [slow_nat_add h0 h1 j (by linarith) (by linarith),
      slow_nat_add h0 h1 j (by linarith) (by linarith), min_eq_right hu,
      min_eq_right (hu.trans huv)]
    ring

/-- And it is the only one: the two paces determine the time on `[0, L]`. -/
theorem Paced.eq {r a q L : ℝ} {T : ℝ → ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (h : Paced r a q L T) :
    EqOn T (timeAt r a q) (Icc 0 L) := by
  obtain ⟨z, h⟩ := h
  obtain ⟨z', h'⟩ := timeAt_paced h0 h1 a q L
  -- both sides grow by the same amount from the marker `j` on
  have grow (j : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hL : j + u ≤ L) :
      T (j + u) - T j = timeAt r a q (j + u) - timeAt r a q j := by
    rcases le_total u r with c | c
    · have e := (h j).1 0 u le_rfl hu c hL
      have e' := (h' j).1 0 u le_rfl hu c hL
      rw [add_zero] at e e'
      rw [e, e']
    · have e := (h j).1 0 r le_rfl h0 le_rfl (by linarith)
      have e' := (h' j).1 0 r le_rfl h0 le_rfl (by linarith)
      have g := (h j).2 r u le_rfl c hu1 hL
      have g' := (h' j).2 r u le_rfl c hu1 hL
      rw [add_zero] at e e'
      linarith
  have marker (j : ℕ) : (j : ℝ) ≤ L → T j = timeAt r a q j := by
    induction j with
    | zero => intro _; rw [Nat.cast_zero, z, z']
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      have e := grow j 1 zero_le_one le_rfl hj
      have := ih (by linarith)
      linarith
  intro x hx
  have f0 := Nat.floor_le hx.1
  have f1 := (Nat.lt_floor_add_one x).le
  have e := grow ⌊x⌋₊ (x - ⌊x⌋₊) (by linarith) (by linarith) (by linarith [hx.2])
  have g := marker ⌊x⌋₊ (f0.trans hx.2)
  rw [add_sub_cancel] at e
  linarith

/-- With positive paces the time is continuous and strictly increasing, and every kilometre takes the
same time `r a + (1 - r) q`. The race of `k + r` kilometres has one more first part than rests. -/
theorem Paced.facts {r a q L : ℝ} {T : ℝ → ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (ha : 0 < a) (hq : 0 < q)
    (h : Paced r a q L T) :
    ContinuousOn T (Icc 0 L) ∧ StrictMonoOn T (Icc 0 L) ∧
    (∀ x ∈ Icc 0 (L - 1), T (x + 1) - T x = r * a + (1 - r) * q) ∧
    (∀ k : ℕ, L = k + r → T L = (k + 1) * (r * a) + k * ((1 - r) * q)) := by
  have e := h.eq h0 h1
  refine ⟨(timeAt_continuous h0 h1).continuousOn.congr e,
    ((timeAt_strictMono h0 h1 ha hq).strictMonoOn _).congr e.symm, fun x hx => ?_, fun k hk => ?_⟩
  · rw [e ⟨by linarith [hx.1], by linarith [hx.2]⟩, e ⟨hx.1, by linarith [hx.2]⟩]
    unfold timeAt
    rw [slow_add_one]
    ring
  · have : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [e ⟨by linarith, le_rfl⟩, hk]
    unfold timeAt
    rw [slow_nat_add h0 h1 k h0 h1, min_self]
    ring

/-- The claim `m1`. -/
theorem certificate :
    -- the family: `L = k + r`, the paces `m + d` and `q`
    (∀ (k : ℕ) (r m d q : ℝ), 1 ≤ k → 0 < r → r < 1 → 0 < m → 0 < d →
      q = m - r * d * (1 + 1 / k) / (1 - r) → 0 < q →
      -- there is such a race
      (∃ T, Paced r (m + d) q (k + r) T) ∧
      -- and each such race has the properties
      ∀ T, Paced r (m + d) q (k + r) T →
        ContinuousOn T (Icc 0 (k + r)) ∧ StrictMonoOn T (Icc 0 (k + r)) ∧
        T 0 = 0 ∧ T (k + r) = m * (k + r) ∧
        (∀ x ∈ Icc (0 : ℝ) (k + r - 1), T (x + 1) - T x = m - r * d / k) ∧
        m - r * d / k < m) ∧
    -- all small `d > 0` are allowed
    (∀ (k : ℕ) (r m : ℝ), 1 ≤ k → 0 < r → r < 1 → 0 < m →
      ∃ d₀ > 0, ∀ d, 0 < d → d < d₀ → 0 < m - r * d * (1 + 1 / k) / (1 - r)) ∧
    -- the race of two and a half kilometres, in seconds
    ((300 : ℝ) - 1 / 2 * 48 * (1 + 1 / 2) / (1 - 1 / 2) = 228 ∧
      ∀ T, Paced (1 / 2) (300 + 48) 228 (5 / 2) T →
        (T (1 / 2) - T 0 = 174 ∧ T 1 - T (1 / 2) = 114 ∧ T (3 / 2) - T 1 = 174 ∧
          T 2 - T (3 / 2) = 114 ∧ T (5 / 2) - T 2 = 174) ∧
        T (5 / 2) = 750 ∧ ∀ x ∈ Icc (0 : ℝ) (3 / 2), T (x + 1) - T x = 288) := by
  refine ⟨fun k r m d q hk r0 r1 m0 d0 hq q0 => ⟨⟨_, timeAt_paced r0.le r1.le _ _ _⟩, fun T h => ?_⟩,
    fun k r m hk r0 r1 m0 => ?_, by norm_num, fun T h => ?_⟩
  · have k0 : (0 : ℝ) < k := by exact_mod_cast hk
    have s0 : 1 - r ≠ 0 := by linarith
    have hq' : (1 - r) * q = (1 - r) * m - r * d * (1 + 1 / k) := by
      rw [hq]; field_simp
    obtain ⟨c, s, w, t⟩ := h.facts r0.le r1.le (by linarith) q0
    refine ⟨c, s, h.1, ?_, fun x hx => ?_, ?_⟩
    · rw [t k rfl, hq']
      field_simp
      ring
    · rw [w x hx, hq']
      ring
    · have : 0 < r * d / k := by positivity
      linarith
  · have k0 : (0 : ℝ) < k := by exact_mod_cast hk
    have s0 : 0 < 1 - r := by linarith
    refine ⟨m * (1 - r) / (r * (1 + 1 / k)), by positivity, fun d d0 hd => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hd
    rw [sub_pos, div_lt_iff₀ s0]
    linarith
  · obtain ⟨-, -, w, t⟩ := h.facts (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have a0 := (h.2 0).1 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have a1 := (h.2 1).1 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have a2 := (h.2 2).1 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have b0 := (h.2 0).2 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have b1 := (h.2 1).2 (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have t2 := t 2 (by norm_num)
    norm_num at a0 a1 a2 b0 b1 t2
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, t2, fun x hx => ?_⟩
    rw [w x ⟨hx.1, by linarith [hx.2]⟩]
    norm_num

end Arche.Developments.KilometreNobodyRan.Claim1

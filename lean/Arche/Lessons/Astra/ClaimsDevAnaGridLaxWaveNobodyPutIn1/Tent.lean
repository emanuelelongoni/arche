import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Tent

def start (N i : ℕ) := 2*i-N + (N-2*i)

-- Force the cyclic index to a numeral before the next recursive calls, so
-- identical entries can be shared by kernel reduction.
def force (i : ℕ) (f : ℕ → ℕ) : ℕ :=
  match i with
  | 0 => f 0
  | j+1 => f (j+1)

-- The encoded entry is N * 6^t + N * 4^t * v(t,i). The offset keeps
-- the arithmetic in ℕ, as shown by row_bound and row_real below.
def row (N : ℕ) : ℕ → ℕ → ℕ
  | 0, i => N + start N i
  | t+1, i => force i fun j =>
      4 * row N t j + row N t ((j + (N-1)) % N) +
        (2 * N * 6^t - row N t ((j+1) % N))

def error (N i : ℕ) :=
  let v := row N N i
  let w := N * 6^N + 4^N * start N ((i+N/2)%N)
  v-w + (w-v)

def peak (N : ℕ) := ((List.range N).map (error N)).foldr max 0

noncomputable def tent (N i : ℕ) : ℝ := |2 * (i : ℝ) / N - 1|

noncomputable def v (N : ℕ) : ℕ → ℕ → ℝ
  | 0, i => tent N i
  | t+1, i => v N t i - (1/4) * (v N t ((i+1)%N) - v N t ((i+(N-1))%N))

noncomputable def deviation (N i : ℕ) : ℝ :=
  |v N N i - tent N ((i + N/2) % N)|

def Rounded (N : ℕ) (lo hi : ℝ) : Prop :=
  ∃ x, IsGreatest {y | ∃ i < N, deviation N i = y} x ∧ lo < x ∧ x < hi

private lemma force_eq (i : ℕ) (f : ℕ → ℕ) : force i f = f i := by cases i <;> rfl

private lemma row_bound {N : ℕ} (h : 0 < N) (t i : ℕ) (hi : i < N) :
    row N t i ≤ 2 * N * 6^t := by
  induction t generalizing i with
  | zero => simp only [row, start, pow_zero, mul_one]; omega
  | succ t ih =>
    rw [row, force_eq, pow_succ, ← mul_assoc]
    have := ih i hi
    have := ih ((i+(N-1))%N) (Nat.mod_lt _ h)
    omega

private lemma cast_diff (a b : ℕ) :
    ((a-b + (b-a) : ℕ) : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private lemma pos_mul_abs {x : ℝ} (hx : 0 < x) (y : ℝ) : x * |y| = |x*y| := by
  rw [abs_mul, abs_of_pos hx]

private lemma start_real {N : ℕ} (h : 0 < N) (i : ℕ) :
    (start N i : ℝ) = N * tent N i := by
  rw [start, cast_diff, tent, pos_mul_abs (show (0 : ℝ) < N by positivity)]
  push_cast
  congr 1
  field_simp

private lemma row_real {N : ℕ} (h : 0 < N) (t i : ℕ) (hi : i < N) :
    (row N t i : ℝ) = N * (6 : ℝ)^t + N * (4 : ℝ)^t * v N t i := by
  induction t generalizing i with
  | zero => simp [row, start_real h, v]
  | succ t ih =>
    rw [row, force_eq, v, Nat.cast_add, Nat.cast_sub (row_bound h t _ (Nat.mod_lt _ h))]
    push_cast
    rw [ih _ hi, ih _ (Nat.mod_lt _ h), ih _ (Nat.mod_lt _ h)]
    ring

private lemma error_real {N : ℕ} (h : 0 < N) (i : ℕ) (hi : i < N) :
    (error N i : ℝ) = N * (4 : ℝ)^N * deviation N i := by
  rw [error, cast_diff, row_real h _ _ hi, deviation]
  push_cast
  rw [start_real h, pos_mul_abs (show (0 : ℝ) < N * (4 : ℝ)^N by positivity)]
  congr 1
  ring

private lemma peak_iff (N b : ℕ) : peak N ≤ b ↔ ∀ i < N, error N i ≤ b := by
  have aux (l : List ℕ) : l.foldr max 0 ≤ b ↔ ∀ i ∈ l, i ≤ b := by
    induction l with
    | nil => simp
    | cons a l ih => simp [max_le_iff, ih]
  simp [peak, aux]

private lemma bounds {N p : ℕ} (h : 0 < N) (hp : peak N = p) {lo hi : ℝ}
    (hl : lo < (p : ℝ) / (N * (4 : ℝ)^N)) (hu : (p : ℝ) / (N * (4 : ℝ)^N) < hi) :
    Rounded N lo hi := by
  have hpos : (0 : ℝ) < N * (4 : ℝ)^N := by positivity
  have le (i : ℕ) (hi : i < N) : error N i ≤ p := (peak_iff N p).mp hp.le i hi
  obtain ⟨i, hi, he⟩ : ∃ i < N, error N i = p := by
    by_cases hz : p = 0
    · exact ⟨0, h, le_antisymm (le _ h) (by omega)⟩
    by_contra! hne
    have : peak N ≤ p-1 := (peak_iff _ _).mpr fun j hj => by
      have := le j hj
      have := hne j hj
      omega
    omega
  refine ⟨_, ⟨⟨i, hi, ?_⟩, ?_⟩, hl, hu⟩
  · rw [eq_div_iff hpos.ne', mul_comm, ← error_real h i hi, he]
  · rintro y ⟨j, hj, rfl⟩
    rw [le_div_iff₀ hpos, mul_comm, ← error_real h j hj]
    exact_mod_cast le j hj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- Each open interval is the rounding interval for the two significant figures
in the table. The last entry, 170, is rounded to the nearest ten. -/
theorem certificate :
    Rounded 20 0.335 0.345 ∧ Rounded 40 0.805 0.815 ∧
    Rounded 80 23.5 24.5 ∧ Rounded 100 165 175 := by
  refine ⟨bounds (by decide) (p := 7548956470600) ?_ ?_ ?_,
    bounds (by decide) (p := 38972061457523793199086656) ?_ ?_ ?_,
    bounds (by decide) (p := 2772567856105995638630019047271997338063038469262892) ?_ ?_ ?_,
    bounds (by decide) (p := 26591588121994283978493474906912793649613020279236133787236025580)
      ?_ ?_ ?_⟩
  all_goals first | decide +kernel | norm_num

end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Tent

import Mathlib
import Arche.Lessons.Positive.Stationary

open Matrix Filter Topology Finset Arche.Lessons.Positive.Stationary
noncomputable section
namespace Arche.Lessons.Positive.Convergence
variable {S : Type*} [Fintype S] [DecidableEq S] {P Q : Matrix S S ℝ} {m : ℕ}

lemma powers (h : Chain P) (k : ℕ) : Chain (P^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    constructor
    · intro i j
      rw [Matrix.one_apply]; split <;> norm_num
    · intro i; simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    exact ⟨fun i j => sum_nonneg fun l _ => mul_nonneg (ih.1 i l) (h.1 l j),
        fun i => (total h ((P^k) i)).trans (ih.2 i)⟩

omit [DecidableEq S] in
lemma estimate (hn : ∀ i j, 0 ≤ Q i j) {t : ℝ} (hr : ∀ i, ∑ j, Q i j = t)
    (z : S → ℝ) : mass (z ᵥ* Q) ≤ t * mass z := by
  calc
    _ ≤ ∑ j, ∑ i, |z i| * Q i j := sum_le_sum fun j _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
        simp [abs_mul, abs_of_nonneg (hn i j)])
    _ = _ := by rw [sum_comm, mul_comm]; simp [mass, ← mul_sum, hr, sum_mul]

lemma invariant {π : S → ℝ} (hp : π ᵥ* P = π) (k : ℕ) : π ᵥ* P^k = π := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, hp]

def Mix (P : Matrix S S ℝ) (m : ℕ) (t : ℝ) :=
  0 ≤ t ∧ t < 1 ∧ ∃ π ∈ simplex S, π ᵥ* P = π ∧
    (∀ μ ∈ simplex S, μ ᵥ* P = μ → μ = π) ∧
    ∀ μ ∈ simplex S, (∀ k : ℕ, mass (μ ᵥ* P^(m*k) - π) ≤ 2*t^k) ∧
      Tendsto (fun k : ℕ => μ ᵥ* P^k) atTop (𝓝 π)

lemma finish (h : Chain P) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) (lt : t < 1)
    {π : S → ℝ} (hp : π ∈ simplex S) (fixp : π ᵥ* P = π)
    (bound : ∀ μ ∈ simplex S, ∀ k : ℕ, mass (μ ᵥ* P^(m*k) - π) ≤ 2*t^k) :
    Mix P m t := by
  have lim : Tendsto (fun k : ℕ => 2*t^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht lt).const_mul 2
  refine ⟨ht, lt, π, hp, fixp, ?_, ?_⟩
  · intro μ hμ stat
    ext i
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    exact le_antisymm (ge_of_tendsto lim (Eventually.of_forall fun k => by
      have b := bound μ hμ k
      rw [invariant stat] at b
      exact (component (μ-π) i).trans b)) (abs_nonneg _)
  intro μ hμ
  refine ⟨bound μ hμ, tendsto_pi_nhds.mpr fun i => ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun k => norm_nonneg _) _ (lim.comp (Nat.tendsto_div_const_atTop hm.ne'))
  intro k
  let l := m*(k/m)
  have he : μ ᵥ* P^k - π = (μ ᵥ* P^l - π) ᵥ* P^(k%m) := by
    rw [sub_vecMul, invariant fixp, vecMul_vecMul, ← pow_add,
      show l + k%m = k by rw [add_comm]; exact Nat.mod_add_div k m]
  rw [Real.norm_eq_abs]
  apply (component (μ ᵥ* P^k - π) i).trans
  rw [he]
  have q := powers h (k%m)
  exact (estimate q.1 q.2 _).trans (by rw [one_mul]; exact bound μ hμ (k/m))

variable [Nonempty S]

omit [DecidableEq S] in
lemma least (pos : ∀ i j, 0 < Q i j) :
    ∃ d : ℝ, IsLeast (Set.range fun p : S × S => Q p.1 p.2) d ∧ 0 < d := by
  obtain ⟨p, _, hp⟩ := exists_min_image univ (fun p : S × S => Q p.1 p.2) univ_nonempty
  exact ⟨_, ⟨⟨p, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hp x (mem_univ _)⟩, pos _ _⟩

/-- lin.positive.convergence.proof-by-contraction -/
theorem contraction (h : Chain P) (hm : 0 < m) (pos : ∀ i j, 0 < (P^m) i j) :
    ∃ d, IsLeast (Set.range fun p : S × S => (P^m) p.1 p.2) d ∧
      Mix P m (1 - Fintype.card S * d) := by
  obtain ⟨d, hd, dp⟩ := least pos
  let R := P^m - Matrix.of (fun _ _ : S => d)
  let t := 1 - Fintype.card S * d
  have hn : ∀ i j, 0 ≤ R i j := fun i j => sub_nonneg.mpr (hd.2 ⟨(i,j), rfl⟩)
  have hr (i) : ∑ j, R i j = t := by
    simp [R, sum_sub_distrib, (powers h m).2, t]
  have ht : 0 ≤ t := (sum_nonneg fun j _ => hn (Classical.arbitrary S) j).trans_eq (hr _)
  have lt : t < 1 := sub_lt_self _ (by positivity)
  have shrink (z : S → ℝ) (hz : ∑ i, z i = 0) : mass (z ᵥ* P^m) ≤ t * mass z := by
    have eq : z ᵥ* R = z ᵥ* P^m := by
      unfold R
      rw [vecMul_sub]
      ext j
      simp [vecMul, dotProduct, ← sum_mul, hz]
    rw [← eq]
    exact estimate hn hr z
  obtain ⟨π, hp, stat⟩ := absolute h
  refine ⟨d, hd, finish h hm ht lt hp stat ?_⟩
  intro μ hμ k
  induction k with
  | zero => simpa using distance hμ hp
  | succ k ih =>
    let z := μ ᵥ* P^(m*k) - π
    have hz : ∑ i, z i = 0 := by
      simp only [z, Pi.sub_apply, sum_sub_distrib, total (powers h _), hμ.2, hp.2, sub_self]
    have eq : μ ᵥ* P^(m*(k+1)) - π = z ᵥ* P^m := by
      unfold z
      rw [sub_vecMul, invariant stat, vecMul_vecMul, Nat.mul_succ, pow_add]
    rw [eq]
    exact (shrink z hz).trans ((mul_le_mul_of_nonneg_left ih ht).trans_eq (by rw [pow_succ]; ring))


section Joint
variable {w : S → S → ℝ} {a b : S → ℝ}
def Joint (w : S → S → ℝ) (a b : S → ℝ) :=
  (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = a i) ∧ (∀ j, ∑ i, w i j = b j)

-- For unit mass this is exactly the mass outside the diagonal.
def off (w : S → S → ℝ) := 1 - ∑ i, w i i

omit [Nonempty S] [DecidableEq S] in
lemma disagreement (hw : Joint w a b) (ha : a ∈ simplex S) (hb : b ∈ simplex S) :
    mass (a-b) ≤ 2 * off w := by
  have row (i) : w i i ≤ a i :=
    (single_le_sum (f := w i) (fun j _ => hw.1 i j) (mem_univ i)).trans_eq (hw.2.1 i)
  have col (i) : w i i ≤ b i :=
    (single_le_sum (f := fun j => w j i) (fun j _ => hw.1 j i) (mem_univ i)).trans_eq (hw.2.2 i)
  calc
    _ ≤ ∑ i, (a i + b i - 2*w i i) := by
      apply sum_le_sum
      intro i _
      simp only [Pi.sub_apply]
      exact abs_le.mpr ⟨by linarith [row i], by linarith [col i]⟩
    _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ha.2, hb.2, ← mul_sum, off]; ring

omit [Nonempty S] in
lemma advance (q : Chain Q) {d : ℝ} (hd : ∀ i j, d ≤ Q i j)
    (hw : Joint w a b) (ha : a ∈ simplex S) :
    ∃ v, Joint v (a ᵥ* Q) (b ᵥ* Q) ∧ off v ≤ (1-d)*off w := by
  let T (i j y z : S) := if i = j then (if y = z then Q i y else 0) else Q i y * Q j z
  have row (i j y) : ∑ z, T i j y z = Q i y := by
    by_cases e : i = j <;> simp [T, e, ← mul_sum, q.2]
  have col (i j z) : ∑ y, T i j y z = Q j z := by
    by_cases e : i = j <;> simp [T, e, ← sum_mul, q.2]
  let v (y z : S) := ∑ i, ∑ j, w i j * T i j y z
  have joint : Joint v (a ᵥ* Q) (b ᵥ* Q) := by
    refine ⟨fun y z => sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hw.1 i j) ?_, ?_, ?_⟩
    · unfold T
      split
      · split
        · exact q.1 _ _
        · exact le_rfl
      · exact mul_nonneg (q.1 _ _) (q.1 _ _)
    · intro y
      unfold v
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp only [← mul_sum, row, ← sum_mul, hw.2.1]
    · intro z
      unfold v
      rw [sum_comm]
      simp_rw [show ∀ i, ∑ y, ∑ j, w i j * T i j y z = ∑ j, w i j * Q j z from
        fun i => by rw [sum_comm]; simp only [← mul_sum, col]]
      rw [sum_comm]
      simp [← sum_mul, hw.2.2, vecMul, dotProduct]
  have meet (i j) : d + (if i = j then 1-d else 0) ≤ ∑ y, T i j y y := by
    by_cases e : i = j
    · simp [T, e, q.2]
    · simp only [T, ite_eq_right e, add_zero]
      calc
        _ = ∑ y, Q i y * d := by rw [← sum_mul, q.2, one_mul]
        _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hd j y) (q.1 i y)
  have diag : d + (∑ i, w i i)*(1-d) ≤ ∑ y, v y y := by
    unfold v
    rw [sum_comm]
    calc
      _ = ∑ i, ∑ j, w i j * (d + (if i = j then 1-d else 0)) := by
        simp [mul_add, sum_add_distrib, mul_ite, ← sum_mul, hw.2.1, ha.2]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        rw [sum_comm]
        exact sum_le_sum fun j _ => by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (meet i j) (hw.1 i j)
  exact ⟨v, joint, by unfold off; linarith⟩
end Joint

/-- lin.positive.convergence.proof-by-coupling -/
theorem coupling (h : Chain P) (hm : 0 < m) (pos : ∀ i j, 0 < (P^m) i j) :
    ∃ d, IsLeast (Set.range fun p : S × S => (P^m) p.1 p.2) d ∧ Mix P m (1-d) := by
  obtain ⟨d, hd, dp⟩ := least pos
  have q := powers h m
  have low (i j) : d ≤ (P^m) i j := hd.2 ⟨(i,j), rfl⟩
  let i := Classical.arbitrary S
  have ht : 0 ≤ 1-d := sub_nonneg.mpr ((low i i).trans
    ((single_le_sum (f := (P^m) i) (fun j _ => q.1 i j) (mem_univ i)).trans_eq (q.2 i)))
  obtain ⟨π, hp, stat⟩ := absolute h
  refine ⟨d, hd, finish h hm ht (sub_lt_self _ dp) hp stat ?_⟩
  intro μ hμ k
  have rounds (n : ℕ) : ∃ w, Joint w (μ ᵥ* P^(m*n)) π ∧ off w ≤ (1-d)^n := by
    induction n with
    | zero =>
      rw [Nat.mul_zero, pow_zero, vecMul_one, pow_zero]
      refine ⟨fun x y => μ x * π y, ⟨fun x y => mul_nonneg (hμ.1 x) (hp.1 y),
        fun x => by simp [← mul_sum, hp.2], fun y => by simp [← sum_mul, hμ.2]⟩,
        sub_le_self _ (sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (hp.1 x))⟩
    | succ n ih =>
      obtain ⟨w, hw, hw'⟩ := ih
      obtain ⟨v, hv, hv'⟩ := advance q low hw (move (powers h _) hμ)
      rw [invariant stat, vecMul_vecMul, ← pow_add, ← Nat.mul_succ] at hv
      exact ⟨v, hv, hv'.trans ((mul_le_mul_of_nonneg_left hw' ht).trans_eq (pow_succ' _ _).symm)⟩
  obtain ⟨w, hw, hw'⟩ := rounds k
  exact (disagreement hw (move (powers h _) hμ) hp).trans
    (mul_le_mul_of_nonneg_left hw' (by norm_num))

end Arche.Lessons.Positive.Convergence

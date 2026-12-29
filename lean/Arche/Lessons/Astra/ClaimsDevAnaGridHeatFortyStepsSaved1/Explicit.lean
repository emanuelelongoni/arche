import Mathlib
set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Explicit

/-- Encode positions 0 through M−1 as the coefficients of a polynomial at B. -/
def pack (B : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + B * pack B n (fun j => f (j+1))

def init (M j : ℕ) : ℤ := M - |2*(j : ℤ) - M|

/-- Evaluate all steps by one integer power. Choose p so that n+p is a multiple
of 2M, reversing the shifts modulo B^M+1. Adding H to each digit before
reduction makes every digit nonnegative and less than B, even for s > 1/2. -/
def result (M n p : ℕ) (a b : ℤ) : ℤ :=
  let H := M * (2*a+b)^n
  let B := 2*H+1
  let raw := (a*(1+B^2)-b*B)^n * B^p * pack B M (init M)
  ((raw + pack B M (fun _ => H)) % (B^M+1) / B^(M/2)) % B - H

/-- Exact numerators, with denominator M times (2a-b) to the step number. -/
def state (M : ℕ) (a b : ℤ) : ℕ → ℕ → ℤ
  | 0 => init M
  | t+1 => fun j => if 0 < j ∧ j < M then
      a*(state M a b t (j+1) + state M a b t (j-1)) - b*state M a b t j
    else 0

variable {M n p j : ℕ} {a b B : ℤ}

lemma ends (t : ℕ) : state M a b t 0 = 0 ∧ state M a b t M = 0 := by
  cases t with
  | zero =>
    simp [state, init, show 2*(M:ℤ)-M = M by ring]
  | succ t => simp [state]

lemma mirror (t : ℕ) (hj : j ≤ M) :
    state M a b t (M-j) = state M a b t j := by
  induction t generalizing j with
  | zero =>
    rw [state, init, init, Nat.cast_sub hj, show 2*((M:ℤ)-j)-M = -(2*j-M) by ring, abs_neg]
  | succ t ih =>
    by_cases h : 0 < j ∧ j < M
    · have h' : 0 < M-j ∧ M-j < M := by omega
      simp only [state, ite_eq_left h, ite_eq_left h',
        show M-j+1 = M-(j-1) by omega, show M-j-1 = M-(j+1) by omega,
        ih (show j-1 ≤ M by omega), ih (show j+1 ≤ M by omega), ih hj, add_comm]
    · have h' : ¬ (0 < M-j ∧ M-j < M) := by omega
      simp only [state, ite_eq_right h', ite_eq_right h]

lemma bound (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℕ) (hj : j ≤ M) :
    |state M a b t j| ≤ M * (2*a+b)^t := by
  induction t generalizing j with
  | zero =>
    simp only [state, init, pow_zero, mul_one]
    rw [abs_le]
    have h : (j:ℤ) ≤ M := by exact_mod_cast hj
    have : |2*(j:ℤ)-M| ≤ M := abs_le.mpr (by omega)
    have := abs_nonneg (2*(j:ℤ)-M)
    omega
  | succ t ih =>
    simp only [state, pow_succ]
    split_ifs with h
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have hsum := (abs_add_le (state M a b t (j+1)) (state M a b t (j-1))).trans
        (add_le_add (ih (show j+1 ≤ M by omega)) (ih (show j-1 ≤ M by omega)))
      exact (add_le_add (mul_le_mul_of_nonneg_left hsum ha)
        (mul_le_mul_of_nonneg_left (ih hj) hb)).trans_eq (by ring)
    · rw [abs_zero]; positivity

lemma pack_top (B : ℤ) (m : ℕ) (f : ℕ → ℤ) :
    pack B (m+1) f = pack B m f + B^m * f m := by
  induction m generalizing f with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack, ih, pack, pow_succ]
    ring

lemma pack_linear (B a b : ℤ) (m : ℕ) (f g h k : ℕ → ℤ)
    (e : ∀ j < m, k j = a*(f j + g j) - b*h j) :
    pack B m k = a*(pack B m f + pack B m g) - b*pack B m h := by
  induction m generalizing f g h k with
  | zero => simp [pack]
  | succ m ih =>
    simp only [pack, e 0 (Nat.zero_lt_succ _)]
    rw [ih (fun j => f (j+1)) (fun j => g (j+1)) (fun j => h (j+1))
      (fun j => k (j+1)) (fun j hj => e _ (Nat.succ_lt_succ hj))]
    ring

lemma pack_add (B : ℤ) (M : ℕ) (f g : ℕ → ℤ) :
    pack B M (fun j => f j + g j) = pack B M f + pack B M g := by
  simpa using pack_linear B 1 0 M f g f (fun j => f j + g j) (by simp)

lemma pack_lt (hB : 0 < B) (f : ℕ → ℤ) (h : ∀ j < M, 0 ≤ f j ∧ f j < B) :
    0 ≤ pack B M f ∧ pack B M f < B^M := by
  induction M generalizing f with
  | zero => simp [pack]
  | succ M ih =>
    have ht := ih (fun j => f (j+1)) (fun j hj => h _ (Nat.succ_lt_succ hj))
    have hj := h 0 (Nat.zero_lt_succ M)
    rw [pack, pow_succ]
    constructor
    · exact add_nonneg hj.1 (mul_nonneg hB.le ht.1)
    · nlinarith [mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt ht.2) hB.le]

lemma digit (hB : 0 < B) (f : ℕ → ℤ) (h : ∀ i < M, 0 ≤ f i ∧ f i < B) (hj : j < M) :
    pack B M f / B^j % B = f j := by
  induction j generalizing M f with
  | zero =>
    cases M with
    | zero => omega
    | succ M =>
      rw [pow_zero, Int.ediv_one, pack, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (h 0 hj).1 (h 0 hj).2]
  | succ j ih =>
    cases M with
    | zero => omega
    | succ M =>
      have hz := h 0 (Nat.zero_lt_succ M)
      rw [pack, pow_succ', ← Int.ediv_ediv_of_nonneg hB.le,
        Int.add_mul_ediv_left _ _ hB.ne', Int.ediv_eq_zero_of_lt hz.1 hz.2, zero_add]
      exact ih (fun i => f (i+1)) (fun i hi => h _ (Nat.succ_lt_succ hi)) (by omega)


/-- Multiplication by the three stencil coefficients shifts the packed word
left by one place. The two boundary terms cancel modulo B^M+1 by symmetry. -/
lemma pack_step (B a b : ℤ) (M t : ℕ) (hM : 0 < M) :
    B * pack B M (state M a b (t+1)) ≡
      (a*(1+B^2)-b*B) * pack B M (state M a b t) [ZMOD B^M+1] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  let u := state (m+1) a b t
  let v := state (m+1) a b (t+1)
  have he : u 0 = 0 ∧ u (m+1) = 0 := ends _
  have hv : v 0 = 0 := (ends _).1
  have hm : u m = u 1 := mirror t (Nat.succ_pos m)
  have h1 : pack B (m+1) u = B * pack B m (fun j => u (j+1)) := by
    rw [pack, he.1, zero_add]
  have h2 : pack B (m+1) u = B * (u 1 + B * pack B m (fun j => u (j+1+1))) := by
    rw [h1, ← show pack B (m+1) (fun j => u (j+1)) = pack B m (fun j => u (j+1)) by
      rw [pack_top, he.2, mul_zero, add_zero]]
    rw [pack]
  have h3 := pack_top B m u
  rw [hm] at h3
  have h4 : pack B (m+1) v = B * (a*(pack B m (fun j => u (j+1+1)) + pack B m u)
      - b * pack B m (fun j => u (j+1))) := by
    rw [pack, hv, zero_add]
    apply congrArg (B * ·)
    apply pack_linear
    intro j hj
    simp only [v, u, state, ite_eq_left (show 0 < j+1 ∧ j+1 < m+1 by omega),
      Nat.add_sub_cancel]
  apply Int.modEq_iff_add_fac.mpr
  refine ⟨a * B * u 1, ?_⟩
  change (a*(1+B^2)-b*B) * pack B (m+1) u =
    B * pack B (m+1) v + (B^(m+1)+1) * (a*B*u 1)
  rw [h4, pow_succ B m]
  linear_combination a*h2 - b*B*h1 + a*B^2*h3

lemma pack_pow (B a b : ℤ) (M n : ℕ) (hM : 0 < M) :
    B^n * pack B M (state M a b n) ≡
      (a*(1+B^2)-b*B)^n * pack B M (init M) [ZMOD B^M+1] := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    refine ((pack_step B a b M n hM).mul_left (B^n)).trans ?_
    rw [mul_left_comm, pow_succ' _ n, mul_assoc]
    exact ih.mul_left _

lemma result_eq (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 < M) (h : ∃ k : ℕ, n+p = M*(2*k)) :
    result M n p a b = state M a b n (M/2) := by
  let H := M * (2*a+b)^n
  let B := 2*H+1
  have hB : 0 < B := by unfold B H; positivity
  have inv : B^p * B^n ≡ 1 [ZMOD B^M+1] := by
    obtain ⟨k, hk⟩ := h
    have e : B^M ≡ -1 [ZMOD B^M+1] := Int.modEq_iff_add_fac.mpr ⟨-1, by ring⟩
    rw [← pow_add, add_comm p, hk, pow_mul]
    simpa [pow_mul] using e.pow (2*k)
  let u := state M a b n
  let digits (j : ℕ) := u j + H
  let raw := (a*(1+B^2)-b*B)^n * B^p * pack B M (init M)
  have hm : raw ≡ pack B M u [ZMOD B^M+1] := by
    unfold raw
    rw [mul_comm _ (B^p), mul_assoc]
    refine ((pack_pow B a b M n hM).symm.mul_left (B^p)).trans ?_
    rw [← mul_assoc]
    exact (inv.mul_right _).trans (by rw [one_mul])
  have hd : ∀ j < M, 0 ≤ digits j ∧ digits j < B := by
    intro j hj
    have hj' : |u j| ≤ H := bound ha hb n hj.le
    unfold digits B
    rw [abs_le] at hj'
    omega
  have he : (raw + pack B M (fun _ => H)) % (B^M+1) = pack B M digits := by
    have hg := hm.add_right (pack B M (fun _ => H))
    rw [← pack_add] at hg
    have hlt := pack_lt hB digits hd
    exact Eq.trans hg (Int.emod_eq_of_lt hlt.1 (hlt.2.trans (lt_add_one _)))
  change (raw + pack B M (fun _ => H)) % (B^M+1) / B^(M/2) % B - H = _
  rw [he, digit hB digits hd (by omega)]
  exact add_sub_cancel_right _ _


/-- The rod calculation over the reals, including both fixed endpoints. -/
noncomputable def grid (M : ℕ) (s : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun j => 1 - |2*(j:ℝ)/M - 1|
  | t+1 => fun j => if 0 < j ∧ j < M then
      grid M s t j + s * (grid M s t (j+1) - 2*grid M s t j + grid M s t (j-1))
    else 0

noncomputable def middle (M n : ℕ) :=
  grid M ((M:ℝ)^2 / (10*n)) n (M/2)

lemma grid_eq (hM : 0 < M) (hd : 0 < 2*a-b) (t j : ℕ) :
    grid M ((a:ℝ)/(2*a-b)) t j =
      (state M a b t j : ℝ) / (M * (2*(a:ℝ)-b)^t) := by
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  have h : (0:ℝ) < 2*(a:ℝ)-b := by exact_mod_cast hd
  induction t generalizing j with
  | zero =>
    simp only [grid, state, init, Int.cast_sub, Int.cast_natCast, Int.cast_abs,
      Int.cast_mul, Int.cast_ofNat, pow_zero, mul_one]
    rw [show 2*(j:ℝ)/M - 1 = (2*j-M)/M by field_simp, abs_div, abs_of_pos hp]
    field_simp
  | succ t ih =>
    simp only [grid, state]
    split_ifs
    · simp only [ih, Int.cast_sub, Int.cast_mul, Int.cast_add, pow_succ]
      field_simp
      ring
    · simp

lemma interval {lo hi scale : ℤ} (hM : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < 2*a-b) (hp : ∃ k : ℕ, n+p = M*(2*k))
    (hs : (M:ℝ)^2 / (10*n) = (a:ℝ)/(2*a-b))
    (hc : 0 < scale)
    (test : lo * (M * (2*a-b)^n) < scale * result M n p a b ∧
      scale * result M n p a b < hi * (M * (2*a-b)^n)) :
    (lo:ℝ) / scale < middle M n ∧ middle M n < (hi:ℝ) / scale := by
  have h : (0:ℝ) < 2*(a:ℝ)-b := by exact_mod_cast hd
  have hscale : (0:ℝ) < scale := by exact_mod_cast hc
  have hden : 0 < (M:ℝ) * (2*(a:ℝ)-b)^n := by positivity
  rw [middle, hs, grid_eq hM hd, ← result_eq ha hb hM hp,
    div_lt_div_iff₀ hscale hden, div_lt_div_iff₀ hden hscale,
    mul_comm (result M n p a b : ℝ)]
  exact_mod_cast test


set_option maxRecDepth 8192 in
/-- Each computed value lies strictly inside the rounding interval in the table. -/
theorem certificate :
    (0.3065 < middle 10 20 ∧ middle 10 20 < 0.3075) ∧
    (0.30335 < middle 20 80 ∧ middle 20 80 < 0.30345) ∧
    (0.30215 < middle 100 2000 ∧ middle 100 2000 < 0.30225) ∧
    (85 * 10^28 < middle 100 1960 ∧ middle 100 1960 < 95 * 10^28) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := interval (M := 10) (n := 20) (p := 0) (a := 1) (b := 0)
      (lo := 3065) (hi := 3075) (scale := 10000)
      (by decide) (by decide) (by decide) (by decide) ⟨1, by decide⟩ (by norm_num)
      (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have h := interval (M := 20) (n := 80) (p := 0) (a := 1) (b := 0)
      (lo := 30335) (hi := 30345) (scale := 100000)
      (by decide) (by decide) (by decide) (by decide) ⟨2, by decide⟩ (by norm_num)
      (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have h := interval (M := 100) (n := 2000) (p := 0) (a := 1) (b := 0)
      (lo := 30215) (hi := 30225) (scale := 100000)
      (by decide) (by decide) (by decide) (by decide) ⟨10, by decide⟩ (by norm_num)
      (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h
  · have h := interval (M := 100) (n := 1960) (p := 40) (a := 25) (b := 1)
      (lo := 85 * 10^28) (hi := 95 * 10^28) (scale := 1)
      (by decide) (by decide) (by decide) (by decide) ⟨10, by decide⟩ (by norm_num)
      (by decide) (by decide +kernel)
    norm_num at h ⊢
    exact h

end Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Explicit

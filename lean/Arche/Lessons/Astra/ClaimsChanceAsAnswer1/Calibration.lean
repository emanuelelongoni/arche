import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Calibration

open Finset
noncomputable section

variable {N : ℕ}

abbrev Grid (N : ℕ) := Fin (N + 1)
abbrev History (N : ℕ) := List (Grid N × Bool)

def q (i : Grid N) : ℝ := (i.val : ℝ) / N
def rain (x : Bool) : ℝ := if x then 1 else 0

/-- Most recent day first. -/
def account : History N → Grid N → ℝ
  | [], _ => 0
  | (j,x)::h, i => account h i + if j = i then rain x - q i else 0

theorem neighbours (hN : 0 < N) (h : History N) :
    (∃ i, account h i = 0) ∨ ∃ k : Fin N,
      0 < account h k.castSucc ∧ account h k.succ < 0 := by
  have ends : 0 ≤ account h 0 ∧ account h (Fin.last N) ≤ 0 := by
    induction h with
    | nil => simp [account]
    | cons hd h ih =>
      obtain ⟨j,x⟩ := hd
      have nz : (N : ℝ) ≠ 0 := by positivity
      have lo : 0 ≤ rain x := by cases x <;> simp [rain]
      have hi : rain x ≤ 1 := by cases x <;> simp [rain]
      simp only [account, q, Fin.val_zero, Nat.cast_zero, zero_div, sub_zero,
        Fin.val_last, div_self nz]
      constructor
      · exact add_nonneg ih.1 (by split <;> first | exact lo | exact le_rfl)
      · exact add_nonpos ih.2 (by split <;> linarith)
  by_cases z : ∃ i, account h i = 0
  · exact Or.inl z
  right
  push Not at z
  by_contra! no
  have pos : ∀ i, 0 < account h i := by
    intro i
    induction i using Fin.induction with
    | zero => exact lt_of_le_of_ne ends.1 (z 0).symm
    | succ k ih => exact lt_of_le_of_ne (no k ih) (z _).symm
  exact (pos _).not_ge ends.2

/-- The rule can break ties arbitrarily. -/
inductive Move (h : History N) where
  | hit (i : Grid N) (zero : account h i = 0)
  | coin (k : Fin N) (pos : 0 < account h k.castSucc) (neg : account h k.succ < 0)
      (noZero : ∀ i, account h i ≠ 0)

def strategy (hN : 0 < N) (h : History N) : Move h :=
  Classical.choice (show Nonempty (Move h) from by
    by_cases hz : ∃ i, account h i = 0
    · obtain ⟨i, hi⟩ := hz
      exact ⟨.hit i hi⟩
    · obtain ⟨k,a,b⟩ := (neighbours hN h).resolve_left hz
      exact ⟨.coin k a b (fun i hi => hz ⟨i,hi⟩)⟩)

/-- The weighted average for two opposite accounts a and -b. -/
def mix (a b u v : ℝ) : ℝ := (b*u + a*v)/(a+b)

def step {h : History N} (m : Move h) (f : Grid N → ℝ) : ℝ :=
  match m with
  | .hit i _ => f i
  | .coin k _ _ _ => mix (account h k.castSucc) (-account h k.succ) (f k.castSucc) (f k.succ)

variable (s : (h : History N) → Move h) (w : History N → Bool)

/-- Expected value after t days. The weather w sees only the past,
and so has the same value in both branches of today's coin. -/
def mean : ℕ → (History N → ℝ) → ℝ
  | 0, f => f []
  | t+1, f => mean t (fun h => step (s h) (fun i => f ((i,w h)::h)))

private theorem mono (t : ℕ) {f g : History N → ℝ} (le : ∀ h, f h ≤ g h) :
    mean s w t f ≤ mean s w t g := by
  induction t generalizing f g with
  | zero => exact le []
  | succ t ih =>
    rw [mean, mean]
    apply ih
    intro h
    cases s h with
    | hit i _ => exact le _
    | coin k ha hb _ =>
      apply div_le_div_of_nonneg_right
      · exact add_le_add (mul_le_mul_of_nonneg_left (le _) (neg_nonneg.mpr hb.le))
          (mul_le_mul_of_nonneg_left (le _) ha.le)
      · linarith

private theorem affine (t : ℕ) (f g : History N → ℝ) (a b c : ℝ) :
    mean s w t (fun h => a * f h + b * g h + c) =
      a * mean s w t f + b * mean s w t g + c := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    simp only [mean]
    rw [← ih]
    congr 1
    funext h
    cases s h with
    | hit i _ => rfl
    | coin k ha hb _ =>
      have nz : account h k.castSucc + -account h k.succ ≠ 0 := by linarith
      simp only [step, mix]
      field_simp
      ring

def D (h : History N) : ℝ := ∑ i, account h i ^ 2

private theorem grow (hN : 0 < N) (h : History N) (i : Grid N) (x : Bool) :
    D ((i,x)::h) ≤ D h + 1 + 2 * account h i * (rain x - q i) := by
  have qi : 0 ≤ q i := by unfold q; positivity
  have qj : q i ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (N : ℝ))).mpr
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hr : -1 ≤ rain x - q i ∧ rain x - q i ≤ 1 := by
    cases x <;> simp [rain] <;> constructor <;> linarith
  have sq : (rain x - q i)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hr.1)]
  unfold D
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => account h j ^ 2) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, account ((i,x)::h) j ^ 2 =
      ∑ j ∈ univ.erase i, account h j ^ 2 := by
    apply sum_congr rfl
    intro j hj
    simp [account, (mem_erase.mp hj).1.symm]
  rw [he]
  simp only [account, ite_true]
  linarith

private theorem day (hN : 0 < N) (h : History N) (m : Move h) (x : Bool) :
    step m (fun i => D ((i,x)::h)) ≤ D h + 1 + (2/N)*√(D h) := by
  cases m with
  | hit i hi =>
    have g := grow hN h i x
    rw [hi, mul_zero, zero_mul, add_zero] at g
    exact g.trans (le_add_of_nonneg_right (by positivity))
  | coin k ha hb _ =>
    let a := account h k.castSucc
    let b := -account h k.succ
    have ap : 0 < a := ha
    have bp : 0 < b := neg_pos.mpr hb
    have ar : a ≤ √(D h) := Real.le_sqrt_of_sq_le
      (single_le_sum (f := fun j => account h j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k.castSucc))
    have gap : q k.succ = q k.castSucc + 1/N := by
      simp [q, add_div]
    have left := grow hN h k.castSucc x
    have right := grow hN h k.succ x
    rw [gap] at right
    change D _ ≤ D h + 1 + 2 * a * _ at left
    rw [show account h k.succ = -b by simp [b]] at right
    refine (div_le_iff₀ (add_pos ap bp)).mpr ?_
    have fac : b*a ≤ √(D h)*(a+b) :=
      (mul_comm b a).le.trans (mul_le_mul ar (by linarith) bp.le (Real.sqrt_nonneg _))
    have bound := mul_le_mul_of_nonneg_left fac (by positivity : 0 ≤ (2:ℝ)/N)
    change b * D _ + a * D _ ≤ _
    linear_combination b * left + a * right + bound

private theorem jensen (t : ℕ) (u : ℝ) (hu : 0 ≤ u) (h : mean s w t D ≤ u^2) :
    mean s w t (fun h => √(D h)) ≤ u := by
  let f := fun h : History N => √(D h)
  let a := mean s w t f
  have cmp : mean s w t (fun h => 2*a*f h + 0*f h + -(a^2)) ≤ mean s w t D := by
    apply mono
    intro l
    have nd : 0 ≤ D l := sum_nonneg (fun _ _ => sq_nonneg _)
    have hf : (f l)^2 = D l := Real.sq_sqrt nd
    nlinarith [sq_nonneg (f l - a)]
  rw [affine] at cmp
  change a ≤ u
  change 2*a*a + 0*a + -(a^2) ≤ _ at cmp
  nlinarith

theorem energy (hN : 0 < N) (t : ℕ) :
    mean s w t D ≤ (√(t:ℝ) + t/N)^2 := by
  induction t with
  | zero => simp [mean, D, account]
  | succ t ih =>
    let u : ℝ := √(t:ℝ) + t/N
    have hu : 0 ≤ u := by unfold u; positivity
    have j := jensen s w t u hu ih
    rw [mean]
    push_cast
    calc
      _ ≤ mean s w t (fun h => 1 * D h + (2/N)*√(D h) + 1) := by
        apply mono
        intro h
        linarith only [day hN h (s h) (w h)]
      _ ≤ u^2 + 2/N*u + 1 := by
        rw [affine s w t D (fun h => √(D h))]
        change mean s w t D ≤ u^2 at ih
        linarith only [ih, mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ (2:ℝ)/N)]
      _ ≤ _ := by
        have gap := Real.sqrt_le_sqrt (by linarith : (t:ℝ) ≤ t + 1)
        have prod := mul_le_mul_of_nonneg_right gap
          (by positivity : 0 ≤ ((t:ℝ)+1)/N)
        unfold u
        have nn := sq_nonneg ((1:ℝ)/N)
        simp only [div_eq_mul_inv] at prod nn ⊢
        linarith only [prod, Real.sq_sqrt (by positivity : 0 ≤ (t:ℝ)),
          Real.sq_sqrt (by positivity : 0 ≤ (t:ℝ)+1), nn]


def days (i : Grid N) (h : History N) := h.filter (fun y => y.1 == i)

def share (i : Grid N) (h : History N) : ℝ :=
  ((days i h).map (fun y => rain y.2)).sum / (days i h).length

theorem account_loss (i : Grid N) (h : History N) :
    (days i h).length * |q i - share i h| = |account h i| := by
  have bal : account h i = ((days i h).map (fun y => rain y.2)).sum -
      (days i h).length * q i := by
    induction h with
    | nil => simp [account, days]
    | cons hd h ih =>
      obtain ⟨j,x⟩ := hd
      by_cases ji : j = i
      · subst j
        simp [account, ih, days]
        ring
      · simp [account, ih, days, ji]
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (days i h).length), ← abs_mul, bal]
  unfold share
  cases days i h with
  | nil => simp
  | cons y ys =>
    rw [abs_sub_comm]
    congr 1
    have ne : ((y :: ys).length : ℝ) ≠ 0 := by simp; positivity
    field_simp

/-- The calibration loss, using the identity n |q-r| = |d|, including
an unused forecast's zero contribution. -/
def loss (T : ℕ) (h : History N) : ℝ := (∑ i : Grid N, (days i h).length * |q i - share i h|) / T

theorem calibrated (hN : 0 < N) (T : ℕ) (hT : 0 < T) :
    mean s w T (loss T) ≤ √((N:ℝ)+1) * (1/√(T:ℝ) + 1/N) := by
  let c : ℝ := √((N:ℝ)+1) / T
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ mean s w T (fun h => c * √(D h) + 0*D h + 0) := by
      apply mono
      intro h
      have cs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : Grid N => (1:ℝ))
        (fun i => |account h i|)
      simp [Grid] at cs
      simp only [zero_mul, add_zero, c, div_mul_eq_mul_div, loss, account_loss, D]
      exact div_le_div_of_nonneg_right cs (by positivity)
    _ ≤ c * (√(T:ℝ) + T/N) := by
      rw [affine s w T (fun h => √(D h)) D, zero_mul, add_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (jensen s w T _ (by positivity) (energy s w hN T)) hc
    _ = _ := by
      unfold c
      field_simp
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (T:ℝ))]

end

end Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Calibration


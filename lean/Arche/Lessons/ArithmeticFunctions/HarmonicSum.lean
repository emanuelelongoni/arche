import Mathlib

namespace Arche.Lessons.ArithmeticFunctions.HarmonicSum
open Finset Real
noncomputable section

def h (n : ℕ) := ∑ i ∈ Icc 1 n, 1 / (i : ℝ)
def H (x : ℝ) := h ⌊x⌋₊
def a (n : ℕ) := h n - log n
def b (n : ℕ) := h n - log (n + 1)
def gamma := sSup (b '' Set.Ici 1)

lemma growth {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ log (x+1) - log x ∧ log (x+1) - log x ≤ 1/x := by
  have up : (x+1)/x ≤ exp (1/x) := by
    convert add_one_le_exp (1/x) using 1
    field_simp
    ring
  have lo : x/(x+1) ≤ exp (-(1/(x+1))) := by
    convert add_one_le_exp (-(1/(x+1))) using 1
    field_simp
    ring
  rw [← log_le_iff_le_exp (by positivity), log_div (by positivity) hx.ne'] at up
  rw [← log_le_iff_le_exp (by positivity), log_div hx.ne' (by positivity)] at lo
  exact ⟨by linarith, up⟩

lemma nested {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) : a m ≤ a n ∧ b n ≤ b m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ k hk ih =>
    have e : h (k+1) = h k + 1/((k:ℝ)+1) := by
      unfold h
      rw [sum_Icc_succ_top (by omega)]
      push_cast
      rfl
    have u := (growth (x := k) (by exact_mod_cast (show 0 < k by omega))).1
    have v := (growth (x := (k:ℝ)+1) (by positivity)).2
    unfold a b at *
    rw [e, Nat.cast_succ]
    constructor <;> linarith

lemma cross {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : b m ≤ a n := by
  refine (nested hm (le_max_left m n)).2.trans (le_trans ?_ (nested hn (le_max_right m n)).1)
  exact sub_le_sub_left (log_le_log (by positivity) (by linarith)) _

lemma floorOne {x : ℝ} (hx : 1 ≤ x) : 1 ≤ ⌊x⌋₊ :=
  Nat.le_floor (by simpa using hx)

lemma bracket {x : ℝ} (hx : 1 ≤ x) :
    b ⌊x⌋₊ ≤ H x - log x ∧ H x - log x ≤ a ⌊x⌋₊ := by
  have hn : 1 ≤ ⌊x⌋₊ := floorOne hx
  exact ⟨sub_le_sub_left (log_le_log (by linarith) (Nat.lt_floor_add_one x).le) _,
    sub_le_sub_left (log_le_log (by positivity) (Nat.floor_le (by linarith))) _⟩

lemma simple {x : ℝ} (hx : 1 ≤ x) : log x ≤ H x ∧ H x ≤ 1 + log x := by
  have base : h 1 = 1 := by simp [h]
  obtain ⟨u,v⟩ := nested le_rfl (floorOne hx)
  obtain ⟨s,t⟩ := bracket hx
  unfold a b at *
  rw [base, Nat.cast_one, log_one] at u
  rw [base, Nat.cast_one] at v
  have g := (growth (x := 1) one_pos).2
  rw [log_one, div_one] at g
  constructor <;> linarith

lemma estimate {x : ℝ} (hx : 1 ≤ x) : |H x - log x - gamma| ≤ 2/x := by
  have hn := floorOne hx
  have p : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hn
  have ub : a ⌊x⌋₊ ∈ upperBounds (b '' Set.Ici 1) := by
    rintro _ ⟨m,hm,rfl⟩
    exact cross hn hm
  have mem : b ⌊x⌋₊ ∈ b '' Set.Ici 1 := ⟨_,hn,rfl⟩
  have lo : b ⌊x⌋₊ ≤ gamma := le_csSup ⟨_,ub⟩ mem
  have hi : gamma ≤ a ⌊x⌋₊ := csSup_le ⟨_,mem⟩ ub
  obtain ⟨s,t⟩ := bracket hx
  calc
    _ ≤ a ⌊x⌋₊ - b ⌊x⌋₊ := abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ 1/(⌊x⌋₊:ℝ) := by
      unfold a b
      linarith [(growth (x := ⌊x⌋₊) (by linarith)).2]
    _ ≤ _ := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith [Nat.lt_floor_add_one x])

/-- nt.functions.harmonic-sum.proof, including uniqueness of the supremum constant. -/
theorem harmonicBounds :
    (∀ x : ℝ, 1 ≤ x → log x ≤ H x ∧ H x ≤ 1 + log x) ∧
    ∃! c : ℝ, ∀ x : ℝ, 1 ≤ x → |H x - log x - c| ≤ 2/x := by
  refine ⟨fun _ => simple, gamma, fun _ => estimate, ?_⟩
  intro c hc
  by_contra ne
  have p := abs_pos.mpr (sub_ne_zero.mpr ne)
  let x := 1 + 4/|c-gamma|
  have hx : 1 ≤ x := by unfold x; exact le_add_of_nonneg_right (by positivity)
  have bound : |c-gamma| ≤ 4/x := by
    obtain ⟨u,v⟩ := abs_le.mp (hc x hx)
    obtain ⟨s,t⟩ := abs_le.mp (estimate hx)
    rw [show (4:ℝ)/x = 2/x + 2/x by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have q := (le_div_iff₀ (by linarith : 0 < x)).mp bound
  unfold x at q
  rw [mul_add, mul_div_cancel₀ _ p.ne'] at q
  linarith

-- Common counting lemma for the three applications.
lemma multiples (N d : ℕ) (hd : 0 < d) :
    #((Icc 1 N).filter (d ∣ ·)) = N / d := by
  have e : (Icc 1 N).filter (d ∣ ·) = (Icc 1 (N/d)).image (d * ·) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hn,hN⟩,k,rfl⟩
      exact ⟨k, ⟨Nat.pos_of_mul_pos_left hn, (Nat.le_div_iff_mul_le hd).2
        (by rwa [mul_comm])⟩,rfl⟩
    · rintro ⟨k,⟨hk,hN⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hd hk, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).1 hN⟩,
        dvd_mul_right _ _⟩
  rw [e, card_image_of_injective _ (fun _ _ h' => Nat.eq_of_mul_eq_mul_left hd h'), Nat.card_Icc]
  simp

end
end Arche.Lessons.ArithmeticFunctions.HarmonicSum

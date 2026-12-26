import Arche.Lessons.Astra.AnaRates3.Arrows

open Filter Topology Set
namespace Arche.Lessons.Astra.AnaRates3.Taps

open Real
noncomputable section

lemma not_full {s : ℝ} (hs : 0 < s) (h : s < 2*π) : ¬ ∃ k : ℤ, s = k * (2*π) := by
  rintro ⟨k,rfl⟩
  have p : 0 < 2*π := by positivity
  rcases le_or_gt k 0 with hk|hk
  · exact hs.not_ge (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk) p.le)
  · exact h.not_ge (le_mul_of_one_le_left p.le (by exact_mod_cast (show 1 ≤ k by omega)))

lemma positions {s : ℝ} {n : ℕ} (hn : 2 ≤ n) (hs : 0 < s) (h : s < 2*π) :
    |sin (n*s/2)/sin (s/2)| = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ s = 2*π*k/n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have dn : 0 < sin (s/2) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  rw [abs_eq_zero, div_eq_zero_iff, or_iff_left dn.ne', sin_eq_zero_iff]
  constructor
  · rintro ⟨k,e⟩
    have kp : 0 < (k:ℝ) := pos_of_mul_pos_left (e.symm ▸ (by positivity : 0 < n*s/2)) pi_pos.le
    have kl : (k:ℝ) < n := by
      apply lt_of_mul_lt_mul_right _ pi_pos.le
      linarith [mul_lt_mul_of_pos_left h np]
    have ki : 0 < k := by exact_mod_cast kp
    have le : k < (n:ℤ) := by exact_mod_cast kl
    refine ⟨k.toNat,by omega,by omega,?_⟩
    rw [show (k.toNat : ℝ) = k by exact_mod_cast Int.toNat_of_nonneg ki.le,eq_div_iff np.ne']
    linarith
  · rintro ⟨k,_,_,e⟩
    refine ⟨k,?_⟩
    rw [e]
    push_cast
    field_simp

lemma two (s : ℝ) :
    (2 * |cos (s/2)| = 0 ↔ ∃ k : ℤ, s = (2*k+1)*π) ∧
    2 * |cos (s/2)| ≤ 2 ∧
    (2 * |cos (s/2)| = 2 ↔ ∃ k : ℤ, s = k*(2*π)) := by
  constructor
  · rw [mul_eq_zero, or_iff_right (by norm_num : (2:ℝ) ≠ 0), abs_eq_zero, cos_eq_zero_iff]
    exact exists_congr fun k => by constructor <;> intro e <;> linarith
  refine ⟨by linarith [abs_cos_le_one (s/2)], ?_⟩
  rw [show 2 * |cos (s/2)| = 2 ↔ |cos (s/2)| = 1 by constructor <;> intro e <;> linarith,
    abs_cos_eq_one_iff]
  exact exists_congr fun k => by constructor <;> intro e <;> linarith


def x (z : ℂ) (t : ℝ) := ‖z‖ * sin (t + z.arg)
def v (z : ℂ) (t : ℝ) := ‖z‖ * cos (t + z.arg)

lemma components (z : ℂ) (t : ℝ) :
    (Complex.exp (t * Complex.I) * z).im = x z t ∧
    (Complex.exp (t * Complex.I) * z).re = v z t := by
  have e : Complex.exp (t * Complex.I) * z =
      ↑‖z‖ * Complex.exp (↑(t + z.arg) * Complex.I) := by
    rw [Complex.ofReal_add,add_mul,Complex.exp_add,mul_left_comm,
      Complex.norm_mul_exp_arg_mul_I]
  rw [e]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, sub_zero, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re,x,v,and_self]

lemma peak (z : ℂ) (T : ℝ) : IsGreatest ((fun t => |x z t|) '' Ici T) ‖z‖ := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((T + z.arg - π/2)/(2*π))
  rw [div_lt_iff₀ (by positivity : 0 < 2*π)] at hk
  constructor
  · refine ⟨π/2 + k*(2*π) - z.arg,show T ≤ _ by linarith,?_⟩
    dsimp only
    rw [x,sub_add_cancel,sin_add_nat_mul_two_pi,sin_pi_div_two,mul_one,abs_norm]
  · rintro _ ⟨t,_,rfl⟩
    dsimp only
    rw [x,abs_mul,abs_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)

def Rest (z : ℂ) (T : ℝ) := ∀ t ≥ T, x z t = 0 ∧ v z t = 0

lemma rest_iff (z : ℂ) (T : ℝ) : Rest z T ↔ ‖z‖ = 0 := by
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := (peak z T).1
    dsimp only at he
    rw [← he,(h t ht).1,abs_zero]
  · intro e t _
    simp [x,v,e]


open Arrows

lemma jump (s : ℝ) (n : ℕ) :
    x (S (n+1) s) (n*s) = x (S n s) (n*s) ∧
    v (S (n+1) s) (n*s) = v (S n s) (n*s) + 1 := by
  rw [← (components _ _).1,← (components _ _).1,← (components _ _).2,← (components _ _).2]
  unfold S
  rw [Finset.sum_range_succ,mul_add,← Complex.exp_add,Complex.ofReal_neg,neg_mul,
    add_neg_cancel,Complex.exp_zero]
  simp

/-- After j taps use the free motion indexed by S j s up to the next tap.
Its maximum absolute displacement is attained even on an arbitrary future tail. -/
theorem certificate {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 2 ≤ n) :
    (∀ t, x (S 0 s) t = 0 ∧ v (S 0 s) t = 0) ∧
    (∀ j t, HasDerivAt (x (S j s)) (v (S j s) t) t ∧
      HasDerivAt (v (S j s)) (-x (S j s) t) t) ∧
    (∀ j : ℕ, x (S (j+1) s) (j*s) = x (S j s) (j*s) ∧
      v (S (j+1) s) (j*s) = v (S j s) (j*s) + 1) ∧
    (∀ j T, IsGreatest ((fun t => |x (S j s) t|) '' Ici T) ‖S j s‖) ∧
    (Rest (S 2 s) s ↔ ∃ k : ℤ, s = (2*k+1)*π) ∧
    ‖S 2 s‖ ≤ 2 ∧ (‖S 2 s‖ = 2 ↔ ∃ k : ℤ, s = k*(2*π)) ∧
    ((∃ k : ℤ, s = k*(2*π)) → ‖S n s‖ = n) ∧
    ((¬ ∃ k : ℤ, s = k*(2*π)) → ‖S n s‖ = |sin (n*s/2)/sin (s/2)|) ∧
    (s < 2*π → (Rest (S n s) ((n-1:ℕ)*s) ↔
      ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ s = 2*π*k/n)) := by
  refine ⟨by simp [S,x,v],?_,jump s,fun _ => peak _,?_,?_,?_,(width n s).1,(width n s).2,?_⟩
  · intro j t
    have d := (hasDerivAt_id' t).add_const (S j s).arg
    constructor
    · simpa [v] using! d.sin.const_mul ‖S j s‖
    · simpa [x] using! d.cos.const_mul ‖S j s‖
  · rw [rest_iff,pair]; exact (two s).1
  · rw [pair]; exact (two s).2.1
  · rw [pair]; exact (two s).2.2
  · intro h
    rw [rest_iff,(width n s).2 (not_full hs h)]
    exact positions hn hs h

end

end Arche.Lessons.Astra.AnaRates3.Taps

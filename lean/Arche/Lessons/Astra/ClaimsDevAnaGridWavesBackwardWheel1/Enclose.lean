import Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1.Shared
namespace Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1
open Real
namespace Ball
def nat (k : ℕ) : Ball := int k
def sum (f : ℕ → Ball) : ℕ → Ball
| 0 => int 0
| n+1 => (sum f n).add (f n)
def angle (N k : ℕ) : Ball := (((int 2).mul piB).mul (nat k)).shrink N
lemma nat_ok (k : ℕ) : (nat k).Holds k := by
  simpa only [nat,Int.cast_natCast] using int_ok (k:ℤ)

lemma sum_ok {f : ℕ → Ball} {g : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, (f i).Holds (g i)) : (sum f n).Holds (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simpa [sum] using int_ok 0
  | succ n ih =>
    rw [sum,Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

lemma Holds.divNat {a : Ball} {x : ℝ} (ha : a.Holds x) {n : ℕ} (hn : 0 < n) : (a.shrink n).Holds (x/n) := by
  simpa using ha.div (k := (n : ℤ)) (by omega)

lemma angle_ok {N : ℕ} (hn : 0 < N) (k : ℕ) : (angle N k).Holds (2*π*k/N) := by
  simpa [angle] using (((int_ok 2).mul pi_ok).mul (nat_ok k)).divNat hn

lemma angle_le {N k : ℕ} (hk : k ≤ N) (hn : 0 < N) : |2*π*k/N| ≤ 7 := by
  have h : (0:ℝ) < N := by positivity
  rw [abs_of_nonneg (by positivity), div_le_iff₀ h]
  have he : (k:ℝ) ≤ N := by exact_mod_cast hk
  nlinarith [Real.pi_lt_d2,Real.pi_pos]

lemma Holds.lt {a : Ball} {x : ℝ} (ha : a.Holds x) {k : ℤ} (h : a.m+a.r < k) : x < (k:ℝ)/S := by
  apply (lt_div_iff₀ sp).mpr
  have e : (a.m:ℝ)+a.r < k := by exact_mod_cast h
  linarith [(abs_le.mp ha).2]

lemma Holds.gt {a : Ball} {x : ℝ} (ha : a.Holds x) {k : ℤ} (h : k < a.m-a.r) : (k:ℝ)/S < x := by
  apply (div_lt_iff₀ sp).mpr
  have e : (k:ℝ) < a.m-a.r := by exact_mod_cast h
  linarith [(abs_le.mp ha).1]

end Ball
end Arche.Lessons.Astra.ClaimsDevAnaGridWavesBackwardWheel1

import Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Tails
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Scaled

def harm : ℕ → ℤ
  | 0 => 0
  | n+1 => (n+1 : ℤ) * harm n + n.factorial

def denom (n : ℕ) : ℤ := (n.factorial : ℤ)^3 * 7000000^n

def num (w : ℕ → ℤ) (t : ℤ) : ℕ → ℤ
  | 0 => w 0
  | n+1 => ((n+1 : ℤ)^3 * 7000000) * num w t n + (-t)^(n+1) * w (n+1)

def fac (n : ℕ) : ℤ := n.factorial

def checked (w : ℕ → ℤ) (t k : ℤ) : Prop :=
  k * denom 61 ≤ num w t 61 * 10^11 ∧ num w t 60 * 10^11 ≤ (k+1) * denom 60

instance (w : ℕ → ℤ) (t k : ℤ) : Decidable (checked w t k) := by unfold checked; infer_instance

lemma harmonic_eq (n : ℕ) : (harm n : ℝ) = n.factorial * (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harm]
  | succ n ih =>
    rw [harm, harmonic_succ, Nat.factorial_succ]
    push_cast
    rw [ih]
    field_simp


lemma scaled (w : ℕ → ℤ) (t : ℤ) (n : ℕ) :
    (num w t n : ℝ) = (denom n : ℝ) *
      ∑ i ∈ Finset.range (n+1), (-(t:ℝ)/7000000)^i * (w i : ℝ) / (i.factorial : ℝ)^3 := by
  induction n with
  | zero => simp [num,denom]
  | succ n ih =>
    rw [num,Finset.sum_range_succ, mul_add,Int.cast_add,Int.cast_mul,ih]
    congr 1
    · unfold denom
      rw [Nat.factorial_succ,pow_succ (7000000:ℤ)]
      push_cast
      ring
    · unfold denom
      push_cast
      rw [div_pow]
      field_simp

open Tails

lemma positive (n : ℕ) : (0 : ℝ) < denom n := by
  unfold denom
  push_cast
  positivity

lemma enclose (w : ℕ → ℤ) (t k : ℤ) (u : ℕ → ℝ)
    (hu : bound u)
    (hw : ∀ i : ℕ, (-(t:ℝ)/7000000)^i * (w i : ℝ) / (i.factorial : ℝ)^3 = u i)
    (hc : checked w t k) :
    (k:ℝ)/10^11 ≤ ∑' i, u i ∧ (∑' i, u i) ≤ ((k:ℝ)+1)/10^11 := by
  have a : (k:ℝ) * denom 61 ≤ (num w t 61 : ℝ) * 10^11 := by exact_mod_cast hc.1
  have b : (num w t 60 : ℝ) * 10^11 ≤ ((k:ℝ)+1) * denom 60 := by exact_mod_cast hc.2
  rw [scaled] at a b
  simp_rw [hw] at a b
  refine ⟨le_trans ?_ hu.2.1, le_trans hu.2.2 ?_⟩
  · rw [div_le_iff₀ (by norm_num)]
    apply le_of_mul_le_mul_right _ (positive 61)
    convert a using 1
    ring
  · rw [le_div_iff₀ (by norm_num)]
    apply le_of_mul_le_mul_right _ (positive 60)
    convert b using 1
    ring

noncomputable def J (z : ℝ) := ∑' i, j z i
noncomputable def H (z : ℝ) := ∑' i, h z i

lemma data (t A B : ℤ) (ht : 0 < t ∧ t < 665000000)
    (ha : checked fac t A) (hb : checked harm t B) :
    ((A:ℝ)/10^11 ≤ J (t/7000000) ∧ J (t/7000000) ≤ ((A:ℝ)+1)/10^11) ∧
    ((B:ℝ)/10^11 ≤ H (t/7000000) ∧ H (t/7000000) ≤ ((B:ℝ)+1)/10^11) := by
  have pt : (0:ℝ) < t := by exact_mod_cast ht.1
  have qt : (t:ℝ) < 665000000 := by exact_mod_cast ht.2
  obtain ⟨u,v⟩ := tails (t/7000000) (by linarith) (by linarith)
  refine ⟨enclose fac t A _ u ?_ ha, enclose harm t B _ v ?_ hb⟩
  · intro i
    simp only [fac, Int.cast_natCast, j, neg_div]
    field_simp
  · intro i
    rw [harmonic_eq, h, j, neg_div]
    field_simp

end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns1.Scaled
